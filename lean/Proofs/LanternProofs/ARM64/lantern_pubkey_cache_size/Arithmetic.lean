import LanternProofs.ARM64.lantern_pubkey_cache_size.Memory

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option linter.unusedSimpArgs false

abbrev put (s : State) (k : Nat) (v : Addr) : State := (s.writeReg64 (r k) v).advancePC

def movPatch (old : Addr) (imm : BitVec 16) (shift : Nat) : Addr :=
  (old &&& ~~~(0xffff#64 <<< shift)) ||| (imm.zeroExtend 64 <<< shift)

theorem limitValue (p : Preset) :
    movPatch (movPatch (movPatch ((limitLow p).zeroExtend 64) 0xca17 16) 0x286b 32) 0x01af 48 =
      addr (maxValidators p) := by
  cases p <;> decide

theorem prefixValue (p : Preset) :
    movPatch ((prefixLow p).zeroExtend 64) 0x0200 16 = addr (fixedBytes p - 32) := by
  cases p <;> decide

theorem execMovZ (s : State) (k : Nat) (imm : BitVec 16) :
    run (movZ k imm) s = put s k (imm.zeroExtend 64) := by
  simp [run, execInstWithSvc, execMoveWide, State.writeReg]

theorem execMovK (s : State) (k : Nat) (imm : BitVec 16) (shift : Nat) :
    run (movK k imm shift) s = put s k (movPatch (s.readReg64 (r k)) imm shift) := by
  simp [run, execInstWithSvc, execMoveWide, State.writeReg, State.readReg, movPatch]

theorem execSetFrame (s : State) :
    run setFrame s = put s 29 s.sp := by
  simp [run, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_false_res,
    State.readReg, State.readReg64, State.writeReg]

theorem execCount (s : State) (h : s.mem.canRead (s.readReg64 (r 0)) 8 = true) :
    run loadCount s = put s 9 (s.mem.read64 (s.readReg64 (r 0))) := by
  have ha : evalAddrMode s (.Offset (r 0) 0) = (s.readReg64 (r 0), none) := by
    simp [evalAddrMode]
  have hs : checkAddrSPAligned s (.Offset (r 0) 0) = true := rfl
  simp only [run, execInstWithSvc, execLdr, hs, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ha, MemWidth.bytes, h, Arm64.Memory.readSized, State.writeReg]

theorem execCompare (s : State) :
    run compare s = (s.setPState (AddWithCarry64 (s.readReg64 (r 9))
        (~~~(s.readReg64 (r 10))) true).2).advancePC := by
  simp only [run, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]

theorem greater (x y : Addr) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~y).setWidth 65 + x.setWidth 65)
  have hx := x.isLt
  have hy := y.isLt
  have hsum : sum.toNat = 2 ^ 64 + x.toNat - y.toNat := by
    dsimp [sum]
    simp only [BitVec.toNat_setWidth]
    simp [BitVec.toNat_not]
    omega
  have ht : sum.setWidth 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]
    omega
  have hc : sum.msb = decide (y.toNat ≤ x.toNat) := by
    rw [BitVec.msb_eq_decide, hsum]
    by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega
  change (sum.msb && !(sum.setWidth 64 == 0#64)) = _
  rw [hc, ht]
  by_cases h : y.toNat < x.toNat
  · have hge : y.toNat ≤ x.toNat := by omega
    have hn : x - y ≠ 0#64 := by
      intro hz
      have he := congrArg BitVec.toNat hz
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)] at he
      change x.toNat - y.toNat = 0 at he
      omega
    simp [h, hge, hn]
  · by_cases hxy : x = y
    · subst y; simp
    · have hlt : ¬y.toNat ≤ x.toNat := fun hle => hxy (BitVec.eq_of_toNat_eq (by omega))
      simp [hlt, h]

theorem execMultiply (s : State) :
    run multiply s = put s 9 (s.readReg64 (r 9) * s.readReg64 (r 10)) := by
  simp [run, execInstWithSvc, execDataProc3, State.readReg64, State.writeReg]

theorem execFields (s : State) :
    run addFields s = put s 9 (s.readReg64 (r 9) + 32) := by
  simp [run, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_false_res, State.readReg, State.writeReg]

theorem execPrefix (s : State) :
    run addPrefix s = put s 9 (s.readReg64 (r 9) + s.readReg64 (r 10)) := by
  simp [run, execInstWithSvc, execAddSubShift, shiftVal, shift64,
    evalAddSub, addWithCarry64_false_res, State.readReg, State.writeReg]

theorem execStore (s : State) (h : s.mem.canWrite (s.readReg64 (r 1)) 8 = true) :
    run storeSize s = (s.setMem (s.mem.write64 (s.readReg64 (r 1)) (s.readReg64 (r 9)))).advancePC := by
  have ha : evalAddrMode s (.Offset (r 1) 0) = (s.readReg64 (r 1), none) := by simp [evalAddrMode]
  have hs : checkAddrSPAligned s (.Offset (r 1) 0) = true := rfl
  simp only [run, execInstWithSvc, execStr, hs, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ha, MemWidth.bytes, h, Arm64.Memory.writeSized]

theorem sizeWord (p : Preset) (n : Nat) :
    addr n * 152 + 32 + addr (fixedBytes p - 32) = addr (exactSize p n) := by
  have hf : 32 ≤ fixedBytes p := by cases p <;> decide
  have h152 : (152 : Addr) = addr 152 := rfl
  have h32 : (32 : Addr) = addr 32 := rfl
  rw [h152, h32, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  change n * 152 + 32 + (fixedBytes p - 32) = fixedBytes p + 152 * n
  omega

end Lantern.Proofs.ARM64.lantern_pubkey_cache_size
