import LanternReference.SeenSize

namespace Lantern.Proofs.SeenSize

open Lantern.Reference Lantern.Reference.SeenSize

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem indexSlots_bound {keys : Nat} (h : keys < 2 ^ 31) : indexSlots keys ≤ 2 ^ 32 :=
  Nat.nextPowerOfTwo_le (by omega) (by decide)

theorem indexSlots_exp {keys : Nat} (h : keys < 2 ^ 31) :
    ∃ n ≤ 32, indexSlots keys = 2 ^ n := by
  obtain ⟨n, hn⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (2 * keys)
  have hb := indexSlots_bound h
  change (2 * keys).nextPowerOfTwo ≤ 2 ^ 32 at hb
  rw [hn, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hb
  exact ⟨n, hb, hn⟩

theorem slots_continue {keys n i : Nat} (hn : indexSlots keys = 2 ^ n) (hi : i < n) :
    2 ^ i < 2 * keys := by
  apply Nat.lt_of_not_ge
  intro h
  have hbound : indexSlots keys ≤ 2 ^ i :=
    Nat.nextPowerOfTwo_le h ⟨i, rfl⟩
  rw [hn, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hbound
  omega

theorem slots_done {keys n : Nat} (h : indexSlots keys = 2 ^ n) :
    2 * keys ≤ 2 ^ n := h ▸ Nat.le_nextPowerOfTwo (2 * keys)

theorem slots_approx_lt {i : Nat} (hi : i ≤ 32) : 2 ^ i < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hi) (by decide)

def loopCount (keys : Nat) : Nat := (indexSlots keys).log2

theorem loopCount_spec {keys : Nat} (h : keys < 2 ^ 31) :
    loopCount keys ≤ 32 ∧ indexSlots keys = 2 ^ loopCount keys := by
  obtain ⟨n, hn, he⟩ := indexSlots_exp h
  unfold loopCount
  rw [he, Nat.log2_two_pow]
  exact ⟨hn, rfl⟩

theorem baseBound (k : Nat) (hk : k < 2 ^ 31) :
    112 + indexBytes k + k * 32 < 2 ^ 64 := by
  have h := indexSlots_bound hk
  change 112 + (indexSlots k * 4 + 7) / 8 * 8 + k * 32 < 2 ^ 64
  omega

def initialSize (k : Nat) : Nat := 112 + indexBytes k + k * 32

def throughBits (k b : Nat) : Nat := initialSize k + b * 320

def throughBlocks (k b c : Nat) : Nat := throughBits k b + c * 48

inductive Exit where
  | tooManyKeys | bitsProduct | bitsSum | blocksProduct | blocksSum
  | headersSum | rootsProduct | rootsSum | success
  deriving DecidableEq, Repr

/-- The only difference in error order is whether the header bytes precede the roots. -/
def exitFor (headersFirst : Bool) (k b c h r : Nat) : Exit :=
  if 2 ^ 31 ≤ k then .tooManyKeys
  else if 2 ^ 64 ≤ b * 320 then .bitsProduct
  else if 2 ^ 64 ≤ throughBits k b then .bitsSum
  else if 2 ^ 64 ≤ c * 48 then .blocksProduct
  else if 2 ^ 64 ≤ throughBlocks k b c then .blocksSum
  else if headersFirst && decide (2 ^ 64 ≤ throughBlocks k b c + h) then .headersSum
  else if 2 ^ 64 ≤ r * 128 then .rootsProduct
  else if 2 ^ 64 ≤ throughBlocks k b c + (if headersFirst then h else 0) + r * 128 then .rootsSum
  else if !headersFirst && decide (2 ^ 64 ≤ exactSize k b c h r) then .headersSum
  else .success

def roomKeys (m : Memory) (a : Args) := u64At m a.room
def roomBits (m : Memory) (a : Args) := u64At m (a.room + 8)
def roomBlocks (m : Memory) (a : Args) := u64At m (a.room + 16)
def roomHeaders (m : Memory) (a : Args) := u64At m (a.room + 24)
def roomRoots (m : Memory) (a : Args) := u64At m (a.room + 32)

def exact (m : Memory) (a : Args) :=
  exactSize (roomKeys m a) (roomBits m a) (roomBlocks m a) (roomHeaders m a) (roomRoots m a)

def outcome (headersFirst : Bool) (m : Memory) (a : Args) : Exit :=
  exitFor headersFirst (roomKeys m a) (roomBits m a) (roomBlocks m a) (roomHeaders m a) (roomRoots m a)

theorem exitSuccess_iff (pre : Bool) (k b c h r : Nat) :
    exitFor pre k b c h r = .success ↔ accepts k b c h r := by
  cases pre <;> simp only [exitFor, accepts, keysLimit, Bool.false_and, Bool.true_and,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
    decide_eq_true_eq] <;>
    repeat' first
      | split <;> rename_i hq
      | simp only [Exit.noConfusion, reduceCtorEq, true_iff, false_iff]
      | simp only [exactSize, throughBlocks, throughBits, initialSize,
          fixedBytes, keyStride, bitsStride, blockStride, rootStride] at *
      | omega

theorem addr_exact {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem addr_lt {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (addr n).toNat < (addr k).toNat ↔ n < k := by
  rw [addr_exact hn, addr_exact hk]

theorem highKeyTest {k : Nat} (hk : k < 2 ^ 64) :
    addr k >>> 31 = 0#64 ↔ k < 2 ^ 31 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, addr_exact hk]
  change k / 2 ^ 31 = 0 ↔ _
  omega

theorem highRootTest {r : Nat} (hr : r < 2 ^ 64) :
    addr r >>> 57 = 0#64 ↔ r * 128 < 2 ^ 64 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, addr_exact hr]
  change r / 2 ^ 57 = 0 ↔ _
  omega

theorem shiftLow (v n : Nat) : addr v <<< n = addr (v * 2 ^ n) := by
  simp only [BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod (v % 2 ^ 64), Nat.mul_mod v, Nat.mod_mod]

theorem roundedIndex {k : Nat} (hk : k < 2 ^ 31) :
    addr (indexSlots k * 4 + 7) &&& (-8#64) = addr (indexBytes k) := by
  have hb := indexSlots_bound hk
  have hr : indexSlots k * 4 + 7 < 2 ^ 64 := by omega
  have hh : (indexSlots k * 4 + 7) / 8 * 8 < 2 ^ 64 := by omega
  have hmask (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
    (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
  rw [hmask, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    addr_exact hr, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((indexSlots k * 4 + 7) / 8 * 8) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt hh]
  exact (addr_exact hh).symm

theorem product128 {n stride : Nat} (hn : n < 2 ^ 64) (hs : stride < 2 ^ 64) :
    (addr n).zeroExtend 128 * (addr stride).zeroExtend 128 = BitVec.ofNat 128 (n * stride) := by
  rw [BitVec.toNat_eq]
  change (BitVec.setWidth 128 (addr n) * BitVec.setWidth 128 (addr stride)).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128),
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  simp only [addr_exact hn, addr_exact hs, BitVec.toNat_ofNat]

theorem highProduct {n stride : Nat} (hn : n < 2 ^ 64) (hs : stride ≤ 320) :
    (((addr n).zeroExtend 128 * (addr stride).zeroExtend 128) >>> 64).truncate 64 = 0#64 ↔
      n * stride < 2 ^ 64 := by
  rw [product128 hn (by omega), BitVec.toNat_eq]
  change (BitVec.setWidth 64 (BitVec.ofNat 128 (n * stride) >>> 64)).toNat = _ ↔ _
  have hmul := Nat.mul_le_mul_left n hs
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n * stride < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : n * stride / 2 ^ 64 < 2 ^ 64)]
  change n * stride / 2 ^ 64 = 0 ↔ _
  omega

theorem addCarry {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (addr (x + y)).toNat < (addr x).toNat ↔ 2 ^ 64 ≤ x + y := by
  rw [addr_exact hx, BitVec.toNat_ofNat]
  by_cases h : x + y < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · omega

end Lantern.Proofs.SeenSize
