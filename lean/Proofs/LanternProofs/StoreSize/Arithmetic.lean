import LanternReference.StoreSize

namespace Lantern.Proofs.StoreSize

open Lantern.Models Lantern.Reference Lantern.Reference.StoreSize

inductive Exit where
  | validatorOverflow | nodeOverflow | partsOverflow | fixedOverflow | success
  deriving DecidableEq, Repr

def exitFor (p : Preset) (nodes validators : Nat) : Exit :=
  if 2 ^ 64 ≤ validators * 32 then .validatorOverflow
  else if 2 ^ 64 ≤ nodes * nodeStride p then .nodeOverflow
  else if 2 ^ 64 ≤ validators * 32 + nodes * nodeStride p then .partsOverflow
  else if 2 ^ 64 ≤ exactSize p nodes validators then .fixedOverflow
  else .success

def outcome (m : Memory) (a : Args) : Exit :=
  exitFor a.preset (u64At m a.room) (u64At m (a.room + 8))

theorem exitSuccess_iff (p : Preset) (s r : Nat) :
    exitFor p s r = .success ↔ accepts p s r := by
  unfold exitFor accepts exactSize validatorStride
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · split <;> simp <;> omega

theorem addr_exact {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem validatorBytesHigh {r : Nat} (hr : r < 2 ^ 64) :
    (addr r >>> 59) = 0#64 ↔ r * 32 < 2 ^ 64 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, addr_exact hr]
  change r / 2 ^ 59 = 0 ↔ _
  omega

theorem validatorBytesLow (r : Nat) : addr r <<< 5 = addr (r * 32) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 5 = addr 32 by decide,
    ← BitVec.ofNat_mul]

theorem nodeProduct128 (p : Preset) {s : Nat} (hs : s < 2 ^ 64) :
    (addr s).zeroExtend 128 * BitVec.ofNat 128 (nodeStride p) =
      BitVec.ofNat 128 (s * nodeStride p) := by
  rw [BitVec.toNat_eq]
  change (BitVec.setWidth 128 (addr s) * BitVec.ofNat 128 (nodeStride p)).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  simp only [addr_exact hs, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show nodeStride p < 2 ^ 128 by cases p <;> decide)]

theorem highProductTest (p : Preset) {s : Nat} (hs : s < 2 ^ 64) :
    (((addr s).zeroExtend 128 * BitVec.ofNat 128 (nodeStride p)) >>> 64).truncate 64 = 0#64 ↔
      s * nodeStride p < 2 ^ 64 := by
  have hb : s * nodeStride p < 2 ^ 128 := by
    cases p <;> simp only [stride_mainnet, stride_minimal] <;> omega
  rw [nodeProduct128 p hs, BitVec.toNat_eq]
  change (BitVec.setWidth 64 (BitVec.ofNat 128 (s * nodeStride p) >>> 64)).toNat = _ ↔ _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (by omega : s * nodeStride p / 2 ^ 64 < 2 ^ 64)]
  change s * nodeStride p / 2 ^ 64 = 0 ↔ _
  omega

theorem addCarry {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (addr (x + y)).toNat < (addr x).toNat ↔ 2 ^ 64 ≤ x + y := by
  rw [addr_exact hx, BitVec.toNat_ofNat]
  by_cases h : x + y < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · omega

end Lantern.Proofs.StoreSize
