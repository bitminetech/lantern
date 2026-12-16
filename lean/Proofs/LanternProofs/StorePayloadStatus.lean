import LanternReference.StorePayloadStatus

namespace Lantern.Reference.StorePayloadStatus
open Lantern.Models Lantern.Contract


theorem bounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (hi : i < a.size) :
    offset a i + 272 ≤ a.extent := by
  have h := Nat.mul_le_mul_right (stride a.preset) hi
  rw [Nat.succ_mul] at h
  have lo : 272 ≤ stride a.preset := by cases a.preset <;> decide
  have cap := he.room
  unfold offset start at cap ⊢
  omega

theorem sizeBound {m : Memory} {a : Args} (he : Entry m a) : a.size < 2^64 := by
  have lo : 1 ≤ stride a.preset := by cases a.preset <;> decide
  have h := Nat.mul_le_mul_left a.size lo
  have cap := he.room
  have fit := he.storeFit
  unfold Fits at fit
  unfold offset start at cap
  omega

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q



variable {m f g : Memory} {a : Args} {s : Flags} {i j : Nat}

theorem cellFit (he : Entry m a) (hi : i < a.size) : Fits (cell a i) 8 := by
  have := bounds he hi
  have h := he.storeFit
  unfold cell row Fits at *
  omega

theorem cellAligned (he : Entry m a) (i : Nat) : cell a i % 8 = 0 := by
  have := aligned a i
  have := he.storeAligned
  unfold cell row
  omega

theorem gap (a : Args) (lt : i < j) : row a i + 272 ≤ row a j := by
  have h := Nat.mul_le_mul_right (stride a.preset) lt
  rw [Nat.succ_mul] at h
  have lo : 272 ≤ stride a.preset := by cases a.preset <;> decide
  unfold row offset
  omega

theorem initial (m : Memory) (a : Args) : Realizes m a (flags m a) m := by
  refine ⟨fun i hi => ?_,fun _ _ => rfl⟩
  rw [flags,ite_eq_left hi]
  exact ⟨SeenSize.u64At_lt ..,rfl⟩

theorem Realizes.read (h : Realizes m a s f) (hi : i < a.size) :
    u64At f (row a i+208) = s i := (h.1 i hi).2

theorem Realizes.link (h : Realizes m a s f) (he : Entry m a) (hi : i < a.size) :
    u64At f (row a i+264) = parent m a i := by
  rw [parent,ite_eq_left hi]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.2
  rintro ⟨k,_,hk⟩
  have hfit := bounds he hi
  have hs := he.storeFit
  have lim : row a i + 272 ≤ 2^64 := by unfold row;unfold Fits at hs;omega
  unfold Within cell at hk
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hk
  rcases Nat.lt_trichotomy i k with lt | eq | gt
  · have := gap a lt; omega
  · subst k; omega
  · have := gap a gt; omega

theorem Realizes.put (h : Realizes m a s f) (he : Entry m a)
    (hi : i < a.size) {v : Nat} (w : Write f (cell a i) v g) :
    Realizes m a (set s i v) g := by
  constructor
  · intro k hk
    by_cases eq : k = i
    · rw [eq,set,ite_eq_left rfl];exact w.holds
    rw [set,ite_eq_right eq]
    refine ⟨(h.1 k hk).1,Eq.trans ?_ (h.1 k hk).2⟩
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply w.frame
    have hf := cellFit he hk
    unfold Within Fits at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold cell
    rcases Nat.lt_or_gt_of_ne eq with lt | gt
    · have := gap a lt; omega
    · have := gap a gt; omega
  · intro q hq
    exact (w.frame q (fun hw => hq ⟨i,hi,hw⟩)).trans (h.2 q hq)

theorem close (he : Entry m a) (h : Realizes m a (ref m a) f)
    (w : Write f a.out (verdict m a) g) : Post m a 0 g := by
  have frame (q : Address) (hq : ¬Writable a q) : g q = m q :=
    (w.frame q (fun ho => hq (Or.inl ho))).trans (h.2 q (fun hw => hq (Or.inr hw)))
  refine ⟨⟨rfl,w.holds,?_,frame,fun _ v => agrees he v⟩,frame⟩
  intro k hk
  refine ⟨(h.1 k hk).1,Eq.trans ?_ (h.1 k hk).2⟩
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply w.frame
  have hf := cellFit he hk
  have sep := he.apartStore
  have fit := bounds he hk
  unfold Within
  unfold Fits at hf
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold Apart at sep
  unfold cell row
  omega


theorem sameInputs {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q) :
    index m₁ a = index m₂ a ∧ target m₁ a = target m₂ a ∧
    flags m₁ a = flags m₂ a ∧ parent m₁ a = parent m₂ a := by
  have eq (p n d : Nat) (hf : Fits p n) (ok : d+8 ≤ n) (h : ∀ q, Within p n q → Readable a q) :
      u64At m₁ (p+d) = u64At m₂ (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ (h _ ?_) (fun h => h)
    unfold Fits at hf
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨eq a.node 8 0 he.nodeFit (by decide) (fun _ h => Or.inr (Or.inl h)),
    eq a.slot 8 0 he.slotFit (by decide) (fun _ h => Or.inr (Or.inr h)),?_,?_⟩
  · funext i
    unfold flags cell row
    split
    · next live =>
        rw [Nat.add_assoc]
        exact eq _ _ _ he.storeFit (by have := bounds he live;omega) (fun _ h => Or.inl h)
    · rfl
  · funext i
    unfold parent row
    split
    · next live =>
        rw [Nat.add_assoc]
        exact eq _ _ _ he.storeFit (by have := bounds he live;omega) (fun _ h => Or.inl h)
    · rfl

/-- A block contains the instructions through its final branch. Instantiations
    supply the actual instruction and memory traces of each ISA. -/
structure Schedule (α : Type) where
  done : α
  unknown : α
  beginLog : α → α
  checkRow : Nat → α → α
  question : α → α
  other : α → α
  valid : α → α
  invalid : Nat → α → α
  loop : α → α
  edge : Nat → α → α
  parentStatus : Nat → α → α
  ownStatus : Nat → α → α
  mark : Nat → α → α
  again : α → α
  ascend : Nat → α → α
  ancestor : Nat → α → α

namespace Schedule

variable {α : Type} (t : Schedule α) (p : Flags)

def up : Nat → Nat → Flags → α
  | 0, _, _ => t.done
  | n+1, i, s => t.ascend i
    (if p i = missing then t.done
     else t.ancestor (p i)
       (if set s i 0 (p i) = 2 then up n (p i) (set s i 0) else t.done))

def down : Nat → Nat → Flags → α
  | 0, _, _ => t.loop t.done
  | n+1, i, s =>
    let next := t.again (down n (i+1) (propagate p s i))
    t.loop (t.edge i
      (if p i = missing then next
       else t.parentStatus (p i)
         (if s (p i) = 1 then t.ownStatus i (if s i = 2 then t.mark i next else next)
          else next)))

def trace (size i answer : Nat) (s : Flags) : α :=
  t.beginLog
    (if i < size then t.checkRow i
      (if s i = 2 then t.question
        (if answer = 0 then t.valid (t.up p size i s)
         else t.other (if answer = 1 then
           t.invalid i (t.down p (size-(i+1)) (i+1) (set s i 1)) else t.done))
       else t.done)
     else t.unknown)

def path (m : Memory) (a : Args) := t.trace (parent m a) a.size (index m a) (target m a) (flags m a)

theorem same {t₁ t₂ : Schedule α} {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q)
    (ht : t₁ = t₂) : t₁.path m₁ a = t₂.path m₂ a := by
  obtain ⟨i,b,s,p⟩ := sameInputs he hm
  rw [path,path,ht,i,b,s,p]

structure Rules (a : Args) (P : α → Nat → Prop) : Prop where
  raise : ∀ {x n k}, P x n → n ≤ k → P x k
  done : P t.done 4
  unknown : P t.unknown 5
  beginLog : ∀ {x n}, P x n → P (t.beginLog x) (n+6)
  checkRow : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.checkRow i x) (n+9)
  question : ∀ {x n}, P x n → P (t.question x) (n+2)
  other : ∀ {x n}, P x n → P (t.other x) (n+3)
  valid : ∀ {x n}, P x n → P (t.valid x) (n+1)
  invalid : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.invalid i x) (n+3)
  loop : ∀ {x n}, P x n → P (t.loop x) (n+2)
  edge : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.edge i x) (n+5)
  parentStatus : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.parentStatus i x) (n+5)
  ownStatus : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.ownStatus i x) (n+3)
  mark : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.mark i x) (n+2)
  again : ∀ {x n}, P x n → P (t.again x) (n+2)
  ascend : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.ascend i x) (n+5)
  ancestor : ∀ {x n}, P x n → ∀ i, i < a.size → P (t.ancestor i x) (n+5)

variable {t : Schedule α} {P : α → Nat → Prop}

theorem Rules.safe (h : Rules t a P) (he : Entry m a) : P (t.path m a) (20*a.size+32) := by
  let q := parent m a
  have good (n i : Nat) (s : Flags) (live : i < a.size) :
      P (t.up q n i s) (10*n+4) := by
    induction n generalizing i s with
    | zero => rw [up]; exact h.done
    | succ n ih =>
      rw [up]
      split
      · exact h.raise (h.ascend h.done i live) (by omega)
      next edge =>
        have lo := Nat.lt_trans ((he.order i live).resolve_left edge) live
        split
        · exact h.raise (h.ascend (h.ancestor (ih _ _ lo) _ lo) i live) (by omega)
        · exact h.raise (h.ascend (h.ancestor h.done _ lo) i live) (by omega)
  have bad (n i : Nat) (s : Flags) (size : i+n = a.size) :
      P (t.down q n i s) (20*n+6) := by
    induction n generalizing i s with
    | zero => rw [down];exact h.loop h.done
    | succ n ih =>
      have live : i < a.size := by omega
      have next := h.again (ih (i+1) (propagate q s i) (by omega))
      rw [down]
      split
      · exact h.raise (h.loop (h.edge next i live)) (by omega)
      next edge =>
        have lo := Nat.lt_trans ((he.order i live).resolve_left edge) live
        split
        · split
          · exact h.raise (h.loop (h.edge (h.parentStatus (h.ownStatus (h.mark next i live) i live) _ lo) i live)) (by omega)
          · exact h.raise (h.loop (h.edge (h.parentStatus (h.ownStatus next i live) _ lo) i live)) (by omega)
        · exact h.raise (h.loop (h.edge (h.parentStatus next _ lo) i live)) (by omega)
  rw [path,trace]
  split
  next live =>
    split
    · split
      · exact h.raise (h.beginLog (h.checkRow (h.question (h.valid (good a.size _ _ live))) _ live)) (by omega)
      · split
        · have run := bad (a.size-(index m a+1)) (index m a+1) (set (flags m a) (index m a) 1) (by omega)
          exact h.raise (h.beginLog (h.checkRow (h.question (h.other (h.invalid run _ live))) _ live)) (by omega)
        · exact h.raise (h.beginLog (h.checkRow (h.question (h.other h.done)) _ live)) (by omega)
    · exact h.raise (h.beginLog (h.checkRow h.done _ live)) (by omega)
  · exact h.raise (h.beginLog h.unknown) (by omega)

end Schedule

end Lantern.Reference.StorePayloadStatus
