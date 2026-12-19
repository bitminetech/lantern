import LanternProofs.ParticipationSchedule

namespace Lantern.Proofs.GetUnslashedParticipatingIndices

open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Reference.ForkDataRoot (Wrote)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

variable {m b c d : Memory} {a : Args} {p i j k n : Nat} {xs : List UInt64}



structure Matching (m b : Memory) (a : Args) : Prop where
  after : ∀ i, i < a.validators → activation m a i = activation b a i
  exitEq : ∀ i, i < a.validators → exitAt m a i = exitAt b a i
  penalty : ∀ i, i < a.validators → slashed m a i = slashed b a i
  flagsEq : ∀ i, i < a.validators → flags m a i = flags b a i

theorem matching (he : Entry m a) (same : ∀ p, Readable a p → m p = b p) : Matching m b a := by
  have read {p n : Nat} (h : Input a p n) : readLE m p n = readLE b p n :=
    GetMaxPayloadGasLimit.readLE_congr fun _ hi => same _ (h.rd _ (AddBuilderToRegistry.atByte h.fit hi))
  constructor
  · exact fun _ hi => read (itemSpan he hi (off:=104) (n:=8) (by decide))
  · exact fun _ hi => read (itemSpan he hi (off:=112) (n:=8) (by decide))
  · intro i hi
    have e := read (itemSpan he hi (off:=88) (n:=1) (by decide))
    rwa [byteEq,byteEq] at e
  · intro i hi
    have e := read (flagSpan he hi)
    rwa [byteEq,byteEq] at e

theorem scanEq (t : Matching m b a) (lt : i+n = a.validators) : scan m a n i j = scan b a n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have hi : i < a.validators := by omega
    rw [scan,scan]
    unfold check picked active eligible
    rw [t.after i hi,t.exitEq i hi,t.penalty i hi,t.flagsEq i hi,
      ih (i:=i+1) (j:=j+1) (by omega),ih (i:=i+1) (j:=j) (by omega)]

theorem Schedule.transfer {last : EndAt} {path : Tape} (h : Schedule m a last path)
    (t : Matching m b a) : Schedule b a last path := by
  cases h with
  | roomFail bad => exact .roomFail bad
  | short room bad => exact .short room bad
  | zero en ne hz => exact .zero en ne hz
  | invalid en ne nz old => exact .invalid en ne nz old
  | cur en yes => rw [scanEq t (Nat.zero_add _)];exact .cur en yes
  | prev en ne nz old => rw [scanEq t (Nat.zero_add _)];exact .prev en ne nz old

open AddBuilderToRegistry (addrVal)

theorem sameAddr {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) : addr p = addr q ↔ p = q := by
  rw [← BitVec.toNat_inj,addrVal hp,addrVal hq]

theorem wordEq {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) :
    (addr p - addr q == 0) = true ↔ p = q := by
  rw [beq_iff_eq,← sameAddr hp hq]
  bv_omega

theorem notEq {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) :
    (!(addr p - addr q == 0)) = true ↔ p ≠ q := by
  simp [← wordEq hp hq]

theorem maskZero {u : Nat} :
    addr (u &&& 1) = 0#64 ↔ ¬(u &&& 1) = 1 := by
  have h : u &&& 1 = u%2 := Nat.and_one_is_mod u
  rw [h,AddBuilderToRegistry.addrZero (by omega : u%2 < 2^64)]
  omega

theorem bitShift {x : Nat} (hu : x < 256) (hk : k < 8) :
    addr x >>> ((addr k).setWidth 6).toNat = addr (x >>> k) := by
  apply BitVec.eq_of_toNat_eq
  have hs : x >>> k < 256 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hu
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,addrVal (by omega),addrVal (by omega),
    Nat.mod_eq_of_lt (by omega),addrVal (by omega)]

theorem maskEq (x : Nat) : addr x &&& 1 = addr (x &&& 1) := by
  change addr x &&& addr 1 = _
  exact BitVec.ofNat_and.symm

theorem subOne {x : Nat} (nz : x ≠ 0) : addr x - 1 = addr (x-1) :=
  AddBuilderToRegistry.addrDiff (by omega : 1 ≤ x)

end Lantern.Proofs.GetUnslashedParticipatingIndices
