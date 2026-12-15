import LanternReference.SeenSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.NodeNewBlock

open Lantern.Models Lantern.Contract

set_option maxRecDepth 4096

structure Args where
  preset : Preset
  node : Nat
  out : Nat
  extent : Nat
  rows : Nat
  count : Nat
  stop : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.node,a.out]
abbrev table (a : Args) := a.node + a.rows
abbrev row (a : Args) (i : Nat) := table a + i*248
abbrev statusPtr (a : Args) (i : Nat) := row a i + 88
abbrev countPtr (a : Args) := a.node+72
abbrev vacant : Nat := 9

structure Entry (m : Memory) (a : Args) : Prop where
  nodeFit : Fits a.node a.extent
  aligned : a.node % 8 = 0
  outFit : Fits a.out 8
  outAligned : a.out % 8 = 0
  apart : Apart a.node a.extent a.out 8
  offsetEq : u64At m (a.node+64) = a.rows
  countEq : u64At m (countPtr a) = a.count
  stopEq : u64At m (a.node+80) = a.stop
  rowsAligned : a.rows % 8 = 0
  header : 88 ≤ a.rows
  valid : a.rows+a.count*248 ≤ a.stop
  limit : a.stop ≤ a.extent
  room : a.rows+(a.count+1)*248 ≤ a.stop ∨ ∃ i, i < a.count ∧ u64At m (statusPtr a i) = vacant

/-- ETHLIB decodes the status of each 248-byte block. The recycled
entry marker and the reservation policy belong to Lantern's node cache. -/
def search (m : Memory) (a : Args) : Nat → Nat → Nat
  | i, 0 => i
  | i, n+1 => if SeenSize.ethRead m (statusPtr a i) 8 = vacant then i else search m a (i+1) n

def index (m : Memory) (a : Args) := search m a 0 a.count
def dest (m : Memory) (a : Args) := row a (index m a)
def updated (m : Memory) (a : Args) := if index m a = a.count then a.count+1 else a.count

def Readable (a : Args) (q : Address) :=
  Within (a.node+64) 16 q ∨ Within (table a) (a.count*248) q

def Writable (m : Memory) (a : Args) (q : Address) :=
  Within (countPtr a) 8 q ∨ Within (dest m a) 248 q ∨ Within a.out 8 q

def ref (m : Memory) (a : Args) := (index m a,updated m a)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (countPtr a) (ref m a).2 ∧
    ∀ j, j < 31 → HoldsU64 m' (dest m a+j*8) 0

def spec : Spec Args where
  name := "lantern_node_new_block"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun m a x => Writable m a x
  state := fun _ a x => Within a.node a.extent x
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


variable {m : Memory} {a : Args}


theorem searchSpec (m : Memory) (a : Args) (i n : Nat) :
    let k := search m a i n
    i ≤ k ∧ k ≤ i+n ∧ (k < i+n → u64At m (statusPtr a k) = vacant) ∧
      ∀ j, i ≤ j → j < k → u64At m (statusPtr a j) ≠ vacant := by
  induction n generalizing i with
  | zero => simp [search];intro j h l;omega
  | succ n ih =>
    dsimp only
    rw [search,SeenSize.ethRead_eq]
    by_cases h : readLE m (statusPtr a i) 8 = vacant
    · rw [ite_eq_left h]
      exact ⟨by omega,by omega,fun _ => h,by intro j h l;omega⟩
    rw [ite_eq_right h]
    obtain ⟨lo,hi,last,prev⟩ := ih (i+1)
    refine ⟨by omega,by omega,fun l => last (by omega),?_⟩
    intro j hj lt
    by_cases eq : j = i
    · subst j; exact h
    · exact prev j (by omega) lt

theorem bound (m : Memory) (a : Args) : index m a ≤ a.count := by
  simpa only [index,Nat.zero_add] using (searchSpec m a 0 a.count).2.1

theorem found {i : Nat} (hi : i ≤ index m a) (lt : i < a.count) :
    u64At m (statusPtr a i) = vacant ↔ i = index m a := by
  obtain ⟨_,_,last,prev⟩ := searchSpec m a 0 a.count
  change i ≤ search m a 0 a.count at hi
  unfold index
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    exact prev i (by omega) (by omega) h
  · intro h
    rw [h]
    exact last (by omega)

theorem marker {i : Nat} (hi : i ≤ index m a) (lt : i < a.count) :
    addr (u64At m (statusPtr a i)) = 9 ↔ i = index m a := by
  rw [← found hi lt]
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)] at eq
    exact eq
  · intro h;rw [h];rfl

theorem statusMatch {i : Nat} (hi : i ≤ index m a) (lt : i < a.count) :
    addr (u64At m (statusPtr a i)) - 9 = 0 ↔ i = index m a := by
  rw [← marker hi lt]
  generalize addr (u64At m (statusPtr a i)) = v
  bv_omega

theorem Entry.space (he : Entry m a) : a.rows+(index m a+1)*248 ≤ a.stop := by
  have b := bound m a
  rcases he.room with room | ⟨i,lt,eq⟩
  · omega
  have := he.valid
  by_cases h : i ≤ index m a
  · have := (found h lt).mp eq;omega
  · omega

theorem Entry.countBound (he : Entry m a) : a.count+1 < 2^64 := by
  have := he.valid
  have := he.limit
  have := he.nodeFit
  unfold Fits at *
  omega

theorem Entry.headFit (he : Entry m a) : Fits (a.node+64) 16 := by
  have := he.valid
  have := he.limit
  have := he.header
  have := he.nodeFit
  unfold Fits at *
  omega

theorem Entry.countFit (he : Entry m a) : Fits (countPtr a) 8 := by
  have := he.headFit
  unfold countPtr Fits at *
  omega

theorem Entry.nextFit (he : Entry m a) {i : Nat} (lt : i < a.count) : Fits (statusPtr a i) 8 := by
  have := he.valid
  have := he.limit
  have := he.nodeFit
  unfold statusPtr row table Fits at *
  omega

theorem Entry.destFit (he : Entry m a) : Fits (dest m a) 248 := by
  have := he.space
  have := he.limit
  have := he.nodeFit
  unfold dest row table Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {d : Nat} (hd : d+8 ≤ 248) : Fits (dest m a+d) 8 := by
  have := he.destFit
  unfold Fits at *
  omega

theorem Entry.rowAligned (he : Entry m a) (i : Nat) : row a i % 8 = 0 := by
  have := he.rowsAligned
  have := he.aligned
  unfold row table
  omega

theorem Entry.statusAligned (he : Entry m a) (i : Nat) : statusPtr a i % 8 = 0 := by
  have := he.rowAligned i
  unfold statusPtr
  omega

theorem readRow {i : Nat} (lt : i < a.count) (q : Address) (h : Within (statusPtr a i) 8 q) :
    Readable a q := by
  right
  unfold Within statusPtr row at *
  omega

theorem writeRow {d : Nat} (hd : d+8 ≤ 248) (q : Address) (h : Within (dest m a+d) 8 q) :
    Writable m a q := by
  right;left
  unfold Within at *
  omega

theorem nextRow (a : Args) (i : Nat) : addr (row a i) + 248 = addr (row a (i+1)) := by
  rw [show row a (i+1) = row a i + 248 by unfold row;omega]
  exact (BitVec.ofNat_add ..).symm

theorem positionsAgree {m₁ m₂ : Memory} (he : Entry m₁ a)
    (eq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    index m₁ a = index m₂ a := by
  have aux (n i : Nat) (hi : i+n ≤ a.count) : search m₁ a i n = search m₂ a i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have lt : i < a.count := by omega
      have e : u64At m₁ (statusPtr a i) = u64At m₂ (statusPtr a i) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        refine eq _ (readRow lt _ ?_) (fun h => h)
        have := he.nextFit lt
        unfold Fits at this
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [search,search,SeenSize.ethRead_eq,SeenSize.ethRead_eq,show readLE m₁ (statusPtr a i) 8 = _ from e,ih _ (by omega)]
      rfl
  exact aux _ _ (by omega)

variable {m' m'' : Memory}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem Store.keeps {p v q w : Nat} (h : Store m' m'' p v) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 m' q w) : HoldsU64 m'' q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply h.outside
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Frame (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬Writable m a q → mem q = m q

theorem Store.frame {p v : Nat} (h : Store m' m'' p v) (f : Frame m a m')
    (w : ∀ q, Within p 8 q → Writable m a q) : Frame m a m'' :=
  fun q hq => (h.outside q (fun hw => hq (w q hw))).trans (f q hq)

structure Clearing (m : Memory) (a : Args) (n : Nat) (published : Bool) (mem : Memory) : Prop where
  frame : Frame m a mem
  count : HoldsU64 mem (countPtr a) (updated m a)
  out : published = true → HoldsU64 mem a.out (index m a)
  cleared : ∀ j, j < n → HoldsU64 mem (dest m a+j*8) 0

theorem reuse (he : Entry m a) (lt : index m a < a.count) (eq : ∀ q, m' q = m q) :
    Clearing m a 0 false m' := by
  have same : m' = m := funext eq
  subst m'
  refine ⟨fun _ _ => rfl,?_,by simp,by simp⟩
  rw [updated,ite_eq_right (Nat.ne_of_lt lt)]
  exact ⟨Nat.lt_of_succ_lt he.countBound,he.countEq⟩

theorem extend (last : index m a = a.count) (eq : ∀ q, m' q = m q)
    (h : Store m' m'' (countPtr a) (a.count+1)) : Clearing m a 0 false m'' := by
  refine ⟨h.frame (fun q _ => eq q) (fun _ hw => Or.inl hw),?_,by simp,by simp⟩
  rw [updated,ite_eq_left last];exact h.value

theorem Entry.outputApart (he : Entry m a) {p : Nat} (lo : a.node ≤ p)
    (hi : p+8 ≤ a.node+a.extent) : Apart a.out 8 p 8 := by
  have := he.apart
  unfold Apart at *
  omega

theorem Entry.destBounds (he : Entry m a) :
    countPtr a+8 ≤ dest m a ∧ dest m a+248 ≤ a.node+a.extent := by
  have := he.space
  have := he.header
  have := he.limit
  unfold countPtr dest row table
  omega

theorem Clearing.publish {n : Nat} (c : Clearing m a n false m') (he : Entry m a) (hn : n ≤ 31)
    (st : Store m' m'' a.out (index m a)) : Clearing m a n true m'' := by
  have h := he.destBounds
  unfold countPtr at h
  refine ⟨st.frame c.frame (fun _ hw => Or.inr (Or.inr hw)),st.keeps he.countFit
    (he.outputApart (by unfold countPtr;omega) (by unfold countPtr;omega)) c.count,fun _ => st.value,?_⟩
  intro j hj
  exact st.keeps (he.wordFit (by omega : j*8+8 ≤ 248)) (he.outputApart (by omega) (by omega)) (c.cleared j hj)

theorem Clearing.next {n : Nat} {b : Bool} (c : Clearing m a n b m') (he : Entry m a) (hn : n < 31)
    (st : Store m' m'' (dest m a+n*8) 0) : Clearing m a (n+1) b m'' := by
  have h := he.destBounds
  refine ⟨st.frame c.frame (writeRow (by omega)),st.keeps he.countFit (Or.inr (by omega)) c.count,?_,?_⟩
  · intro b
    have apart := he.outputApart (p := dest m a+n*8) (by unfold countPtr at h;omega) (by omega)
    exact st.keeps he.outFit (Or.symm apart) (c.out b)
  intro j hj
  by_cases last : j = n
  · subst j; exact st.value
  exact st.keeps (he.wordFit (by omega : j*8+8 ≤ 248)) (by unfold Apart;omega) (c.cleared j (by omega))

theorem Clearing.done (c : Clearing m a 31 true m') : result m a Status.OK m' :=
  ⟨rfl,c.out rfl,c.count,c.cleared⟩

end Lantern.Reference.NodeNewBlock
