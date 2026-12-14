import LanternReference.ZeroDeltas
import LanternReference.SeenSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.AddDeltas

open Lantern.Models Lantern.Contract

/-- The validator count and both list extents are witnessed independently of
the headers. The two lists have already been initialized by the caller. -/
structure Args where
  dst : Nat
  src : Nat
  query : Nat
  extent : Nat
  sourceExtent : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.dst,a.src,a.query]

def Readable (a : Args) (p : Address) : Prop :=
  Within a.dst a.extent p ∨ Within a.src a.sourceExtent p ∨ Within a.query 8 p

def cell (base i : Nat) := base+24+i*8
abbrev left (m : Memory) (a : Args) (i : Nat) := u64At m (cell a.dst i)
abbrev right (m : Memory) (a : Args) (i : Nat) := u64At m (cell a.src i)
def total (m : Memory) (a : Args) (i : Nat) := left m a i + right m a i

structure Entry (m : Memory) (a : Args) : Prop where
  dstFits : Fits a.dst a.extent
  srcFits : Fits a.src a.sourceExtent
  queryFit : Fits a.query 8
  dstAligned : a.dst % 8 = 0
  srcAligned : a.src % 8 = 0
  queryAligned : a.query % 8 = 0
  apartSrc : Apart a.dst a.extent a.src a.sourceExtent
  apartQuery : Apart a.dst a.extent a.query 8
  dstRoom : 24 + a.count*8 ≤ a.extent
  srcRoom : 24 + a.count*8 ≤ a.sourceExtent
  dstHeader : listSize m a.dst = a.extent ∧ listOffset m a.dst = 24 ∧ listCount m a.dst = a.count
  srcHeader : listSize m a.src = a.sourceExtent ∧ listOffset m a.src = 24 ∧ listCount m a.src = a.count
  countEq : u64At m a.query = a.count
  limit : a.count ≤ ZeroDeltas.validatorLimit

/-- One pairwise addition in the pinned ETHLIB EpochRewards.sumDeltas fold. -/
def checked (m : Memory) (a : Args) (i : Nat) :=
  EthLib.Base.Uint64.addChecked (UInt64.ofNat (left m a i)) (UInt64.ofNat (right m a i))

def failed (m : Memory) (a : Args) (i : Nat) : Bool :=
  match checked m a i with
  | .error _ => true
  | .ok _ => false

def stop (m : Memory) (a : Args) :=
  ((List.range a.count).find? (failed m a)).getD a.count

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (status = Status.OK ∧
    (∀ j, j < a.count → ∃ v, checked m a j = .ok v ∧ HoldsU64 m' (cell a.dst j) v.toNat) ∧
    (∀ p, ¬Within (a.dst+24) (a.count*8) p → m' p = m p)) ∨
  (status = Status.INVALID_OVERFLOW ∧
    (∃ j, j < a.count ∧ checked m a j = .error .overflow) ∧ ∀ p, m' p = m p)

def spec : Spec Args where
  name := "lantern_add_deltas"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.dst a.extent x
  state := fun _ a x => Within a.dst a.extent x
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
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂



variable {m m' : Memory} {a : Args} {i j : Nat}

theorem rollback {status : Nat} (ok : result m a status m') (nz : status ≠ 0) :
    ∀ p, m' p = m p := by
  rcases ok with ⟨rfl,_⟩|⟨_,_,eq⟩
  · exact (nz rfl).elim
  exact eq

private theorem checkedAdd (a b : UInt64) :
    EthLib.Base.Uint64.addChecked a b =
      if a.toNat + b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat + b.toNat))
      else .error .overflow := by
  unfold EthLib.Base.Uint64.addChecked
  split <;> rfl

theorem checked_eq (m : Memory) (a : Args) (i : Nat) :
    checked m a i = if total m a i < 2^64 then
      .ok (UInt64.ofNat (total m a i)) else .error .overflow := by
  have l : left m a i < 2^64 := SeenSize.u64At_lt m _
  have r : right m a i < 2^64 := SeenSize.u64At_lt m _
  unfold checked total
  rw [checkedAdd, UInt64.toNat_ofNat',UInt64.toNat_ofNat',Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r]

theorem failed_eq (m : Memory) (a : Args) (i : Nat) :
    failed m a i = true ↔ 2^64 ≤ total m a i := by
  rw [failed,checked_eq]
  by_cases h : total m a i < 2^64
  · rw [ite_eq_left h];exact iff_of_false (by change ¬false = true;decide) (by omega)
  · rw [ite_eq_right h];exact iff_of_true rfl (by omega)

theorem stop_spec (m : Memory) (a : Args) :
    stop m a ≤ a.count ∧ (∀ j, j < stop m a → total m a j < 2^64) ∧
    (stop m a < a.count → 2^64 ≤ total m a (stop m a)) := by
  have aux (n i : Nat) (eq : i+n = a.count) :
      let k := ((List.range' i n).find? (failed m a)).getD a.count
      i ≤ k ∧ k ≤ a.count ∧ (∀ j, i ≤ j → j < k → total m a j < 2^64) ∧
      (k < a.count → 2^64 ≤ total m a k) := by
    induction n generalizing i with
    | zero =>
      simp only [List.range'_zero,List.find?_nil,Option.getD_none]
      exact ⟨by omega,Nat.le_refl _,by intros;omega,by intros;omega⟩
    | succ n ih =>
      simp only [List.range'_succ]
      by_cases h : failed m a i = true
      · simp only [List.find?_cons_of_pos h,Option.getD_some]
        exact ⟨Nat.le_refl _,by omega,by intros;omega,fun _ => (failed_eq m a i).mp h⟩
      · simp only [List.find?_cons_of_neg h]
        obtain ⟨lo,hi,before,after⟩ := ih (i+1) (by omega)
        refine ⟨by omega,hi,?_,after⟩
        intro j hj lt
        by_cases e : j = i
        · subst j;exact Nat.lt_of_not_ge (fun t => h ((failed_eq m a i).mpr t))
        · exact before j (by omega) lt
  unfold stop
  rw [List.range_eq_range']
  obtain ⟨_,hi,before,after⟩ := aux a.count 0 (by omega)
  exact ⟨hi,fun j => before j (Nat.zero_le _),after⟩

theorem bound (m : Memory) (a : Args) : stop m a ≤ a.count := (stop_spec m a).1

theorem success (m : Memory) (a : Args) (lt : i < stop m a) : total m a i < 2^64 :=
  (stop_spec m a).2.1 i lt

theorem overflow (m : Memory) (a : Args) (lt : stop m a < a.count) : 2^64 ≤ total m a (stop m a) :=
  (stop_spec m a).2.2 lt

theorem failResult (lt : stop m a < a.count) (eq : ∀ p, m' p = m p) :
    result m a Status.INVALID_OVERFLOW m' := by
  refine Or.inr ⟨rfl,⟨_,lt,?_⟩,eq⟩
  rw [checked_eq,ite_eq_right (Nat.not_lt.mpr (overflow m a lt))]

theorem Entry.countBound (h : Entry m a) : a.count < 2^64 := h.countEq ▸ SeenSize.u64At_lt m _

theorem Entry.dstFit (h : Entry m a) (lt : i < a.count) : Fits (cell a.dst i) 8 := by
  have := h.dstRoom;have := h.dstFits;unfold cell Fits at *;omega

theorem Entry.srcFit (h : Entry m a) (lt : i < a.count) : Fits (cell a.src i) 8 := by
  have := h.srcRoom;have := h.srcFits;unfold cell Fits at *;omega

theorem Entry.dst (h : Entry m a) (lt : i < a.count) (q : Address)
    (w : Within (cell a.dst i) 8 q) : Within a.dst a.extent q := by
  have := h.dstRoom;unfold cell Within at *;omega

theorem Entry.src (h : Entry m a) (lt : i < a.count) (q : Address)
    (w : Within (cell a.src i) 8 q) : Within a.src a.sourceExtent q := by
  have := h.srcRoom;unfold cell Within at *;omega
variable {m'' : Memory}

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



/-- The first pass never writes. During the second pass only completed sums
have been written, and all unvisited entries still have their entry values. -/
structure Prefix (m : Memory) (a : Args) (i : Nat) (mem : Memory) : Prop where
  frame : ∀ q, ¬Within (a.dst+24) (i*8) q → mem q = m q
  values : ∀ j, j < i → HoldsU64 mem (cell a.dst j) (total m a j)

theorem empty (eq : ∀ q, m' q = m q) : Prefix m a 0 m' :=
  ⟨fun q _ => eq q,by intro j hj;omega⟩

theorem Prefix.same (h : Prefix m a 0 m') : ∀ q, m' q = m q :=
  fun q => h.frame q (by unfold Within;omega)

theorem Prefix.next (h : Prefix m a i m') (he : Entry m a) (lt : i < a.count)
    (st : Store m' m'' (cell a.dst i) (total m a i)) : Prefix m a (i+1) m'' := by
  constructor
  · intro q hq
    refine (st.outside q ?_).trans (h.frame q ?_)
    all_goals unfold Within cell at *;omega
  intro j hj
  by_cases eq : j = i
  · subst j;exact st.value
  · exact st.keeps (he.dstFit (by omega)) (by unfold Apart cell;omega) (h.values j (by omega))

theorem Prefix.done (h : Prefix m a a.count m') (ok : stop m a = a.count) :
    result m a Status.OK m' := by
  refine Or.inl ⟨rfl,?_,h.frame⟩
  intro j hj
  have lt := success m a (ok.symm ▸ hj : j < stop m a)
  refine ⟨UInt64.ofNat (total m a j),?_,?_⟩
  · rw [checked_eq,ite_eq_left lt]
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt lt];exact h.values j hj

theorem Prefix.access (h : Prefix m a j m') (he : Entry m a) (lt : i < a.count) (le : j ≤ i) :
    left m' a i = left m a i ∧ right m' a i = right m a i := by
  have hw := he.apartSrc
  have hd := he.dstRoom
  have hs := he.srcRoom
  constructor
  · apply GetMaxPayloadGasLimit.u64At_congr
    intro k hk
    apply h.frame
    have := he.dstFit lt
    unfold Fits Within cell at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · apply GetMaxPayloadGasLimit.u64At_congr
    intro k hk
    apply h.frame
    have := he.srcFit lt
    unfold Fits Within Apart cell at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem Prefix.outside (h : Prefix m a j m') (he : Entry m a) (le : j ≤ a.count) :
    ∀ q, ¬Within a.dst a.extent q → m' q = m q := by
  intro q hq
  apply h.frame
  have := he.dstRoom
  unfold Within at *
  omega

theorem stopAgree (he : Entry m a) (hm : ∀ p, Readable a p → m p = m' p) :
    stop m a = stop m' a := by
  have eq (i : Nat) (lt : i < a.count) : total m a i = total m' a i := by
    unfold total left right
    congr 1
    · apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm
      left
      apply he.dst lt
      have := he.dstFit lt
      unfold Within Fits at *
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm
      right;left
      apply he.src lt
      have := he.srcFit lt
      unfold Within Fits at *
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  have := bound m a
  have := bound m' a
  rcases Nat.lt_trichotomy (stop m a) (stop m' a) with lt|done|lt
  · have := success m' a lt
    have := overflow m a (by omega)
    rw [eq _ (by omega)] at this
    omega
  · exact done
  · have := success m a lt
    have := overflow m' a (by omega)
    rw [← eq _ (by omega)] at this
    omega

theorem addrTotal (m : Memory) (a : Args) (i : Nat) :
    addr (left m a i) + addr (right m a i) = addr (total m a i) :=
  (BitVec.ofNat_add ..).symm

theorem carry (m : Memory) (a : Args) (i : Nat) :
    (addr (total m a i)).toNat < (addr (left m a i)).toNat ↔ 2^64 ≤ total m a i := by
  have l : left m a i < 2^64 := SeenSize.u64At_lt m _
  have r : right m a i < 2^64 := SeenSize.u64At_lt m _
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l]
  unfold total
  omega

theorem Entry.remaining (he : Entry m a) (le : i ≤ a.count) :
    addr (a.count-i) = 0 ↔ i = a.count := by
  have := he.countBound
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change a.count-i = 0 ↔ _
  omega

theorem pred (lt : i < a.count) : addr (a.count-i)-1 = addr (a.count-(i+1)) := by
  have eq : a.count-i = a.count-(i+1)+1 := by omega
  rw [eq,show addr (a.count-(i+1)+1) = addr (a.count-(i+1))+1 from BitVec.ofNat_add ..]
  bv_omega

theorem nextCell (p i : Nat) : addr (cell p i)+8 = addr (cell p (i+1)) := by
  rw [show cell p (i+1) = cell p i+8 by unfold cell;omega]
  exact (BitVec.ofNat_add ..).symm

end Lantern.Reference.AddDeltas
