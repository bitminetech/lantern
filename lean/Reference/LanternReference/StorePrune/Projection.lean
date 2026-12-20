import LanternReference.StorePrune

/-! Pruning is a local retention policy. Its criterion is the finalized
root on the ETHLIB ancestor path, including disconnected components. -/
namespace Lantern.Reference.StorePrune

open Lantern.Models
open EthLib.Consensus (Store ForkChoiceNode Root)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {m : Memory} {a : Args} {i j f n k : Nat}

theorem found (h : find m a n = some f) : f < n ∧ root m a f = finalized m a := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [find] at h
    split at h
    · cases h; exact ⟨Nat.lt_succ_self _,by assumption⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩

theorem keepFuel (he : Entry m a) (hi : i < a.blocks) (hk : i < k) :
    reaches m a f k i = keep m a f i := by
  induction i using Nat.strongRecOn generalizing k with
  | ind i ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold keep
      rw [reaches,reaches]
      by_cases miss : parent m a i = missing
      · simp [miss]
      have prev := (he.order i hi).resolve_left miss
      have live := Nat.lt_trans prev hi
      rw [ih _ prev live (show parent m a i < k by omega),ih _ prev live prev]

theorem keep_step (he : Entry m a) (hi : i < a.blocks) :
    keep m a f i = if i = f then true else if parent m a i = missing then false
      else keep m a f (parent m a i) := by
  rw [keep,reaches]
  by_cases miss : parent m a i = missing
  · simp [miss]
  have prev := (he.order i hi).resolve_left miss
  rw [keepFuel he (i:=parent m a i) (by omega) prev]

theorem earlier (he : Entry m a) (hi : i < a.blocks) (lt : i < f) : keep m a f i = false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [keep_step he hi,ite_eq_right (Nat.ne_of_lt lt)]
    split
    · rfl
    · rename_i miss
      have prev := (he.order i hi).resolve_left miss
      exact ih _ prev (by omega) (by omega)

def view (a : Args) (fork : Fork) (f : Nat) : Ancestor.Args :=
  ⟨a.preset,fork,a.store,a.store+72,row a f+64,a.scratch,a.extent,a.blocks⟩

variable {fork : Fork}

private theorem row_eq : Ancestor.row (view a fork f) i = row a i := by
  exact (Nat.add_assoc a.store fixed (i * stride a.preset)).symm

private theorem par_eq : Ancestor.parent m (view a fork f) i = parent m a i := by
  rw [Ancestor.parent,row_eq];rfl

private theorem root_eq : Ancestor.root m (view a fork f) i = root m a i := by
  unfold Ancestor.root
  simp only [row_eq]
  rfl

private theorem target_eq :
    Ancestor.target m (view a fork f) = Ancestor.height m (view a fork f) f := by
  rw [Ancestor.height,row_eq];rfl

abbrev Chain (a : Args) (fork : Fork) (f : Nat) := Ancestor.View (view a fork f)

structure Directory (m : Memory) (a : Args) (fork : Fork) (f : Nat) (st : Chain a fork f) : Prop where
  blocks : Ancestor.Represents m (view a fork f) st
  unique : ∀ i j, i < a.blocks → j < a.blocks → root m a i = root m a j → i = j

variable {st : Chain a fork f}

private theorem lower (he : Entry m a) (d : Directory m a fork f st)
    (hi : i < a.blocks) (edge : parent m a i ≠ missing) :
    Ancestor.height m (view a fork f) (parent m a i) < Ancestor.height m (view a fork f) i := by
  obtain ⟨b,_,h,_,next⟩ := d.blocks i hi
  rw [par_eq] at next
  obtain ⟨link,c,hc,lt,_⟩ := next edge
  have prev := (he.order i hi).resolve_left edge
  obtain ⟨p,hp,slot,_⟩ := d.blocks (parent m a i) (Nat.lt_trans prev hi)
  rw [link,hp] at hc
  cases hc
  rw [← slot,← h]
  exact UInt64.lt_iff_toNat_lt.mp lt

private theorem height_ge (he : Entry m a) (d : Directory m a fork f st)
    (hi : i < a.blocks) (yes : keep m a f i) :
    Ancestor.height m (view a fork f) f ≤ Ancestor.height m (view a fork f) i ∧
    (Ancestor.height m (view a fork f) i ≤ Ancestor.height m (view a fork f) f → i = f) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [keep_step he hi] at yes
    split at yes
    · subst i; exact ⟨Nat.le_refl _,fun _ => rfl⟩
    split at yes
    · contradiction
    · rename_i edge
      have prev := (he.order i hi).resolve_left edge
      have above := (ih _ prev (Nat.lt_trans prev hi) yes).1
      have strict := lower he d hi edge
      omega

private theorem hit (he : Entry m a) (d : Directory m a fork f st)
    (hi : i < a.blocks) (enough : i < n) (p : Nat) :
    match Ancestor.walk m (view a fork f) n i p with
    | none => keep m a f i = false
    | some (r,_) => r < a.blocks ∧ (keep m a f i = true ↔ r = f) := by
  induction n generalizing i p with
  | zero => omega
  | succ n ih =>
    rw [Ancestor.walk,target_eq,par_eq]
    by_cases stop : Ancestor.height m (view a fork f) i ≤ Ancestor.height m (view a fork f) f
    · rw [ite_eq_left stop]
      exact ⟨hi,fun yes => (height_ge he d hi yes).2 stop,fun eq => by rw [keep_step he hi,ite_eq_left eq]⟩
    · rw [ite_eq_right stop]
      have ne : i ≠ f := by intro eq;subst i;exact stop (Nat.le_refl _)
      rw [keep_step he hi,ite_eq_right ne]
      by_cases edge : parent m a i = missing
      · simp [edge,missing]
      · simp only [edge,ite_false]
        have prev := (he.order i hi).resolve_left edge
        exact ih (Nat.lt_trans prev hi) (by omega) (Ancestor.inherited m (view a fork f) i)

theorem keeps_iff_ancestor (he : Entry m a) (d : Directory m a fork f st)
    (hf : find m a a.blocks = some f) (hi : i < a.blocks) :
    keep m a f i = true ↔ ∃ ancestor : ForkChoiceNode,
      st.getAncestor (Ancestor.asNode m (view a fork f) i 2)
        (UInt64.ofNat (Ancestor.target m (view a fork f))) = .ok ancestor ∧
      ancestor.root = finalized m a := by
  have order : ∀ j, j < (view a fork f).size →
      Ancestor.parent m (view a fork f) j = missing ∨ Ancestor.parent m (view a fork f) j < j := by
    intro j hj
    rw [par_eq]
    exact he.order j hj
  have agree := Ancestor.correspondsOrdered order st d.blocks a.blocks i 2 hi hi
  have matchRoot := hit he d hi hi 2
  unfold Ancestor.Agrees at agree
  dsimp only at agree
  cases path : Ancestor.walk m (view a fork f) a.blocks i 2 with
  | none =>
    rw [path] at agree matchRoot
    obtain ⟨r,err⟩ := agree
    rw [err,show keep m a f i = false from matchRoot]
    simp
  | some pair =>
    obtain ⟨r,y⟩ := pair
    rw [path] at agree matchRoot
    obtain ⟨hr,eq⟩ := matchRoot
    change st.getAncestor _ _ = .ok (Ancestor.asNode m (view a fork f) r y) at agree
    rw [agree,eq]
    have unique : root m a r = finalized m a ↔ r = f := by
      rw [← (found hf).2]
      exact ⟨d.unique r f hr (found hf).1,fun h => by rw [h]⟩
    simp [Ancestor.asNode,root_eq,unique]

end Lantern.Reference.StorePrune
