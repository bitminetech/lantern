import LanternReference.CommitteeCacheSize

/-! Initialization of Lantern's private CommitteeCache layout, using the
pinned EthLib consensus bounds and checked u64 conversion. -/
namespace Lantern.Reference.CommitteeCacheInit

open Lantern.Reference Lantern.Contract Lantern.Models

structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  cache : Nat
  extent : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.validators, a.cache]

def entry (m : Memory) (a : Args) : Prop :=
  a.validators % 8 = 0 ∧ Fits a.validators 8 ∧
  a.cache % 8 = 0 ∧ 8 ≤ a.extent ∧ Fits a.cache a.extent ∧
  Apart a.cache a.extent a.validators 8 ∧ u64At m a.cache = a.extent

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validators 8 p ∨ Within a.cache 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.cache a.extent p

def count (m : Memory) (a : Args) : Nat := u64At m a.validators
def required (m : Memory) (a : Args) : Nat := CommitteeCacheSize.byteSize a.preset (count m a)

def stride (n : Nat) : Nat :=
  CommitteeCacheSize.entryFixed + CommitteeCacheSize.indexListHeader +
    CommitteeCacheSize.validatorIndexBytes * n

def validOffset (n i : Nat) : Nat := CommitteeCacheSize.cacheHeader + i * stride n

def writes (a : Args) (n : Nat) : List (Nat × Nat) :=
  [(a.cache + 8, n), (a.cache + 16, 0)] ++
    (List.range CommitteeCacheSize.cacheEntries).map (fun i => (a.cache + validOffset n i, 0))

def writeWord (m : Memory) (base value : Nat) : Memory := fun p =>
  if Within base 8 p then (addr value).extractLsb' (8 * (p.toNat - base)) 8 else m p

def applyWrites (m : Memory) (a : Args) (n : Nat) : Memory :=
  (writes a n).foldl (fun mem (base, value) => writeWord mem base value) m

def evaluate (p : Preset) (n extent : Nat) : Nat :=
  match CommitteeCacheSize.checkedSize p n with
  | .error _ => Status.INVALID_OVERFLOW
  | .ok bytes => if bytes.toNat ≤ extent then Status.OK else Status.BUFFER_TOO_SMALL

def result (m : Memory) (a : Args) (s : Nat) (m' : Memory) : Prop :=
  s = evaluate a.preset (count m a) a.extent ∧
    ∀ p, writable m a p →
      m' p = (if s = Status.OK then applyWrites m a (count m a) else m) p

def spec : Spec Args where
  name := "lantern_committee_cache_init"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun m a => required m a ≤ a.extent
  secret := fun m a p => ¬readable m a p
  callees := []
  stackBound := fun _ _ _ => 32

theorem evaluate_overflow (p : Preset) (n extent : Nat) (h : CommitteeCacheSize.maxValidators p < n) :
    evaluate p n extent = Status.INVALID_OVERFLOW := by
  unfold evaluate
  rw [CommitteeCacheSize.checkedSize_overflow]
  intro hf
  have := (CommitteeCacheSize.fits_iff p n).1 hf
  omega

theorem evaluate_fits (p : Preset) (n extent : Nat) (h : n ≤ CommitteeCacheSize.maxValidators p) :
    evaluate p n extent =
      if CommitteeCacheSize.byteSize p n ≤ extent then Status.OK else Status.BUFFER_TOO_SMALL := by
  have hf := (CommitteeCacheSize.fits_iff p n).2 h
  simp [evaluate, CommitteeCacheSize.checkedSize_ok p n hf, UInt64.toNat_ofNat_of_lt' hf]

theorem exactCallerCapacity (p : Preset) (n : Nat) (size : UInt64)
    (hsized : CommitteeCacheSize.checkedSize p n = .ok size) :
    evaluate p n size.toNat = Status.OK := by
  simp [evaluate, hsized]

theorem callerSucceeds (m : Memory) (a : Args) (s : Nat) (m' : Memory) (size : UInt64)
    (he : entry m a) (hsized : CommitteeCacheSize.checkedSize a.preset (count m a) = .ok size)
    (hheader : u64At m a.cache = size.toNat) (hr : result m a s m') :
    s = Status.OK := by
  rw [hr.1, ← he.2.2.2.2.2.2, hheader, exactCallerCapacity _ _ _ hsized]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ h hr
  change required m a ≤ a.extent at h
  change result m a s m' at hr
  rw [hr.1]
  by_cases hfit : count m a ≤ CommitteeCacheSize.maxValidators a.preset
  · rw [evaluate_fits _ _ _ hfit, ite_eq_left (show CommitteeCacheSize.byteSize a.preset (count m a) ≤ a.extent from h)]
    decide
  · rw [evaluate_overflow _ _ _ (by omega)]
    decide

theorem stride_eq (n : Nat) : stride n = 152 + 8 * n := rfl

theorem layoutSize (p : Preset) (n : Nat) :
    CommitteeCacheSize.byteSize p n = validOffset n 4 + 4 * CommitteeCacheSize.keySumBlock p := by
  simp only [CommitteeCacheSize.byteSize, CommitteeCacheSize.cacheHeader, CommitteeCacheSize.cacheEntries,
    CommitteeCacheSize.entryFixed, CommitteeCacheSize.indexListHeader, CommitteeCacheSize.validatorIndexBytes,
    stride_eq, validOffset]
  omega

theorem cursorFits (m : Memory) (a : Args) (h : required m a ≤ a.extent)
    (he : entry m a) {i : Nat} (hi : i ≤ 4) :
    Fits (a.cache + validOffset (count m a) i) 8 := by
  have hl := layoutSize a.preset (count m a)
  have hk : 8 ≤ 4 * CommitteeCacheSize.keySumBlock a.preset := by cases a.preset <;> decide
  have hm := Nat.mul_le_mul_right (stride (count m a)) hi
  change CommitteeCacheSize.byteSize a.preset (count m a) ≤ a.extent at h
  have hf := he.2.2.2.2.1
  unfold Fits at hf ⊢
  unfold validOffset at hl ⊢
  omega

theorem writes_eq (a : Args) (n : Nat) : writes a n =
    [(a.cache + 8, n), (a.cache + 16, 0), (a.cache + 24, 0),
     (a.cache + 24 + stride n, 0), (a.cache + 24 + 2 * stride n, 0),
     (a.cache + 24 + 3 * stride n, 0)] := by
  simp [writes, CommitteeCacheSize.cacheEntries, validOffset, CommitteeCacheSize.cacheHeader,
    show List.range 4 = [0, 1, 2, 3] by decide, Nat.add_assoc]

theorem writeRange (m : Memory) (a : Args) (h : required m a ≤ a.extent)
    (w : Nat × Nat) (hw : w ∈ writes a (count m a)) :
    a.cache + 8 ≤ w.1 ∧ w.1 + 8 ≤ a.cache + a.extent ∧
      (a.cache % 8 = 0 → w.1 % 8 = 0) := by
  rw [writes_eq] at hw
  have hbase : CommitteeCacheSize.baseBytes a.preset ≥ 20088 := by
    cases a.preset <;> decide
  dsimp only [required] at h
  rw [CommitteeCacheSize.byteSize_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stride_eq] <;> omega

theorem writeWord_outside (m : Memory) (base value : Nat) (p : Address)
    (h : ¬Within base 8 p) : writeWord m base value p = m p := by
  simp [writeWord, h]

theorem writeWord_inside {m : Memory} {base value i : Nat} (hfit : Fits base 8) (hi : i < 8) :
    writeWord m base value (addr (base + i)) = (addr value).extractLsb' (8 * i) 8 := by
  unfold Fits at hfit
  have ha : (addr (base + i)).toNat = base + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw : Within base 8 (addr (base + i)) := by
    unfold Within
    omega
  simp only [writeWord, ite_eq_left hw, ha, Nat.add_sub_cancel_left]

theorem readLE_eq_of_same (m₁ m₂ : Memory) (base n : Nat)
    (h : ∀ i < n, m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    have hfirst : m₁ (addr base) = m₂ (addr base) := by simpa using h 0 (by omega)
    rw [hfirst]
    congr 1
    rw [ih (base + 1)]
    intro i hi
    simpa only [Nat.add_assoc] using h (1 + i) (by omega)

theorem publicCount (m₁ m₂ : Memory) (a : Args) (he : entry m₁ a)
    (h : ∀ p, readable m₁ a p → m₁ p = m₂ p) : count m₁ a = count m₂ a := by
  apply readLE_eq_of_same
  intro i hi
  apply h
  left
  unfold Within
  have hf := he.2.1
  change a.validators + 8 ≤ 2 ^ 64 at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validators + i < 2 ^ 64)]
  omega

end Lantern.Reference.CommitteeCacheInit
