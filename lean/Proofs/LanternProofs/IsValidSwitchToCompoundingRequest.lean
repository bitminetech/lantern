import LanternReference.IsValidSwitchToCompoundingRequest

namespace Lantern.Reference.IsValidSwitchToCompoundingRequest

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Validator isValidSwitchToCompoundingRequest getCurrentEpoch
  findValidatorByPubkey isActiveValidator hasEth1WithdrawalCredential credentialAddress FAR_FUTURE_EPOCH)

set_option maxHeartbeats 900000

variable {a : Args} {m f : Memory} {i j n x y : Nat}

theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.out+8 ≤ 2^64 ∧ a.request+116 ≤ 2^64 ∧
    a.state+56 ≤ headAt a ∧ headAt a+16 ≤ cursor a 0 ∧
    cursor a a.count ≤ a.state+a.extent := by
  have sf := he.stateFit
  have ofit := he.outFit
  have rf := he.requestFit
  have := he.fits
  have := he.fixed
  have : 56 ≤ valRef (shape a) ∧ valRef (shape a)+16 ≤ fixedBytes a.preset a.fork := by
    unfold shape;cases a.preset <;> cases a.fork <;> decide
  unfold Fits at *
  unfold headAt cursor
  omega

theorem Entry.num (he : Entry m a) : a.count < 2^64 :=
  he.countEq ▸ u64At_lt m (headAt a+8)

theorem Entry.range (he : Entry m a) (hi : i < a.count) :
    a.state ≤ cursor a i ∧ cursor a i+128 ≤ a.state+a.extent := by
  have := he.fits
  unfold cursor
  omega


theorem epochBound (a : Args) : current a < 2^64-1 := by
  have := a.slot.toNat_lt
  unfold current shape
  rw [Nat.shiftRight_eq_div_pow]
  cases a.preset <;> simp [log2SlotsPerEpoch] <;> omega

theorem agreement {st : StateAt a} (hs : st.slot = a.slot) (hr : st.validators.data = a.items) :
    reference (a := a) st (requestAt m a.request) = view a (requestAt m a.request) := by
  have h : getCurrentEpoch st = UInt64.ofNat (current a) := by
    apply UInt64.toNat_inj.mp
    unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
    rw [hs,UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' (show current a < 2^64 by have := epochBound a;omega)]
    unfold current shape
    rw [Nat.shiftRight_eq_div_pow]
    have hz : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
        2 ^ log2SlotsPerEpoch a.preset := by cases a.preset <;> rfl
    rw [hz]
  unfold view
  rw [← hr]
  unfold reference viewOn findValidatorByPubkey
  split
  · cases st.validators.data.findFinIdx? (·.pubkey == (requestAt m a.request).sourcePubkey) <;>
      simp [isValidSwitchToCompoundingRequest,h]
  · rfl

theorem answer {b : Bool} (h : view a (requestAt m a.request) = b) : Answer m a b :=
  ⟨h,fun _ hs hr => (agreement hs hr).trans h⟩

private theorem readLE_inj (m : Memory) (a b : Nat) :
    ∀ w, readLE m a w = readLE m b w → ∀ i < w, m (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m (a + 1) (b + 1) w
    have hb1 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]

private theorem readLE_congr (m : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m (addr (a + i)) = m (addr (b + i))) → readLE m a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]


def same (m : Memory) (x y n : Nat) := readLE m x n = readLE m y n
instance (m : Memory) (x y n : Nat) : Decidable (same m x y n) := by unfold same;infer_instance

theorem splitBytes (m : Memory) (x y w n : Nat) :
    same m x y (w+n) ↔ readLE m x w = readLE m y w ∧ same m (x+w) (y+w) n := by
  constructor
  · intro h
    have hb := readLE_inj m x y (w+n) h
    exact ⟨readLE_congr m x y w fun i hi => hb i (by omega),
      readLE_congr m (x+w) (y+w) n fun i hi => by
        simpa only [Nat.add_assoc] using hb (w+i) (by omega)⟩
  · rintro ⟨h,k⟩
    apply readLE_congr
    intro i hi
    by_cases lt : i < w
    · exact readLE_inj m x y w h i lt
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : w ≤ i)] using
        readLE_inj m (x+w) (y+w) n k (i-w) (by omega)

private theorem bytes (m : Memory) (x y n : Nat) :
    (Vector.ofFn fun i : Fin n => byteAt m (x+i.val)) =
    (Vector.ofFn fun i : Fin n => byteAt m (y+i.val)) ↔ same m x y n := by
  constructor
  · intro h
    apply readLE_congr
    intro i hi
    have eq := congrArg (fun v : Vector UInt8 n => v[i]'hi) h
    simp only [Vector.getElem_ofFn] at eq
    exact congrArg UInt8.toBitVec eq
  · intro h
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    exact UInt8.eq_of_toBitVec_eq (readLE_inj m x y n h i hi)

theorem key (m : Memory) (x y : Nat) :
    PubkeyLookup.pubkey m x = PubkeyLookup.pubkey m y ↔ same m x y 48 := by
  simp only [PubkeyLookup.pubkey,EthLib.Cryptography.Bls.BLSPubkey.mk.injEq,bytes]

def gate (m : Memory) (a : Args) := same m (a.request+20) (a.request+68) 48
def hit (m : Memory) (a : Args) (i : Nat) := same m (a.request+20) (cursor a i) 48
def valid (m : Memory) (a : Args) (i : Nat) :=
  u8At m (cursor a i+48) = 1 ∧ same m a.request (cursor a i+60) 20 ∧
  u64At m (cursor a i+104) ≤ current a ∧ u64At m (cursor a i+112) = 2^64-1

instance (m : Memory) (a : Args) : Decidable (gate m a) := by unfold gate;infer_instance
instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by unfold hit;infer_instance
instance (m : Memory) (a : Args) (i : Nat) : Decidable (valid m a i) := by unfold valid;infer_instance

def Prior (m : Memory) (a : Args) (i : Nat) := gate m a ∧ ∀ j < i, ¬hit m a j

theorem priorNext (h : Prior m a i) (no : ¬hit m a i) : Prior m a (i+1) := by
  refine ⟨h.1,fun j hj => ?_⟩
  by_cases eq : j = i
  · exact eq ▸ no
  · exact h.2 j (by omega)

theorem different (no : ¬gate m a) : Answer m a false := by
  apply answer
  unfold view viewOn
  rw [ite_eq_right (by rw [beq_iff_eq]; exact fun h => no ((key m _ _).mp h))]

private theorem record (he : Entry m a) (hi : i < a.count) :
    a.items[i]'hi = IsActiveValidator.validatorAt m (cursor a i) := by
  rw [he.records i hi]
  unfold Args.count at hi
  simp [item,hi]

private theorem keyMatch (he : Entry m a) (hi : i < a.count) :
    ((a.items[i]'hi).pubkey == (requestAt m a.request).sourcePubkey) = true ↔ hit m a i := by
  rw [beq_iff_eq,record he hi,eq_comm]
  exact key m _ _

theorem absent (he : Entry m a) (h : Prior m a a.count) : Answer m a false := by
  apply answer
  have none : a.items.findFinIdx? (·.pubkey == (requestAt m a.request).sourcePubkey) = Option.none := by
    cases e : a.items.findFinIdx? (·.pubkey == (requestAt m a.request).sourcePubkey) with
    | none => rfl
    | some ix => exact False.elim (h.2 ix.val ix.isLt ((keyMatch he ix.isLt).mp
        (Array.findFinIdx?_eq_some_iff.mp e).1))
  unfold view viewOn
  rw [none];simp

private theorem address (m : Memory) (x y : Nat) :
    credentialAddress (IsActiveValidator.validatorAt m y).withdrawalCredentials =
      (requestAt m x).sourceAddress ↔ same m x (y+60) 20 := by
  rw [eq_comm,← bytes]
  have eq : credentialAddress (IsActiveValidator.validatorAt m y).withdrawalCredentials =
      Vector.ofFn (fun i : Fin 20 => byteAt m (y+60+i.val)) := by
    apply Vector.ext
    intro j hj
    simp only [credentialAddress,IsActiveValidator.validatorAt,Vector.getElem_ofFn]
    congr 1;omega
  rw [eq]
  rfl

theorem found (he : Entry m a) (hi : i < a.count) (h : Prior m a i) (yes : hit m a i) :
    Answer m a (decide (valid m a i)) := by
  apply answer
  have found : a.items.findFinIdx? (·.pubkey == (requestAt m a.request).sourcePubkey) =
      some ⟨i,hi⟩ := by
    rw [Array.findFinIdx?_eq_some_iff]
    refine ⟨(keyMatch he hi).mpr yes,fun j hj eq => h.2 j hj ((keyMatch he j.isLt).mp eq)⟩
  have sameKey : ((requestAt m a.request).sourcePubkey == (requestAt m a.request).targetPubkey) = true :=
    beq_iff_eq.mpr ((key m _ _).mpr h.1)
  unfold view viewOn
  rw [ite_eq_left sameKey,found]
  simp only [Fin.getElem_fin]
  erw [record he hi]
  have ep := epochBound a
  have pref : hasEth1WithdrawalCredential (IsActiveValidator.validatorAt m (cursor a i)) = true ↔
      u8At m (cursor a i+48) = 1 := by
    rw [hasEth1WithdrawalCredential,beq_iff_eq,← UInt8.toNat_inj]
    simp only [IsActiveValidator.validatorAt,Vector.getElem_ofFn]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,pref,beq_iff_eq,address,decide_eq_true_eq,valid]
  simp only [isActiveValidator,IsActiveValidator.validatorAt,Bool.and_eq_true,decide_eq_true_eq,
    UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj,
    UInt64.toNat_ofNat_of_lt' (u64At_lt _ _),
    UInt64.toNat_ofNat_of_lt' (show current a < 2^64 by omega)]
  have far : FAR_FUTURE_EPOCH.toNat = 2^64-1 := rfl
  rw [far]
  constructor
  · rintro ⟨⟨⟨ad,pre⟩,act,_⟩,ex⟩;exact ⟨pre,ad,act,ex⟩
  · rintro ⟨pre,ad,act,ex⟩;exact ⟨⟨⟨ad,pre⟩,act,ex.symm ▸ ep⟩,ex⟩

theorem low (m : Memory) (x : Nat) : u64At m x % 256 = u8At m x := by
  have h : (byteAt m x).toNat < 256 := (byteAt m x).toBitVec.isLt
  simp only [u64At,readLE,u8At];omega

theorem small (m : Memory) (x : Nat) : u32At m x < 2^32 :=
  ComputeEpochAtSlot.readLE_lt m x 4

theorem finish {b : Bool} (hb : Answer m a b) (hw : Write m a.out b.toNat f) :
    Post m a 0 f := ⟨⟨rfl,b,hw.1,hb⟩,hw.2⟩

end Lantern.Reference.IsValidSwitchToCompoundingRequest
