import LanternProofs.ARM64.lantern_seen_size.Traversal

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem sumCarry (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.zero_add]
  rw [BitVec.msb_eq_decide]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hsum : (y.zeroExtend 65 + x.zeroExtend 65).toNat = x.toNat + y.toNat := by
    change (y.setWidth 65 + x.setWidth 65).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
      BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hsum]

theorem sumCarryOfNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (AddWithCarry64 (addr x) (addr y) false).2.c = decide (2 ^ 64 ≤ x + y) := by
  rw [sumCarry, addr_exact hx, addr_exact hy]

theorem loadRootsStep (p : Program) (s : State) (hc : s.mem.canRead (value s 0 + 32) 8 = true) :
    p.evalInst loadRoots s = (put s 4 (s.mem.read64 (value s 0 + 32))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 32#64) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
    argReg, put, value, hc]

theorem wordAdd (x y : Nat) : addr x + addr y = addr (x + y) :=
  (BitVec.ofNat_add _ _).symm

theorem wordMul (x y : Nat) : addr x * addr y = addr (x * y) :=
  (BitVec.ofNat_mul _ _).symm

theorem indexSum (k : Nat) (hk : k < 2 ^ 31) :
    addr 112 + ((addr (indexSlots k) <<< (2 : Nat)) + 7#64 &&& -8#64) +
      (addr k <<< (5 : Nat)) = addr (initialSize k) := by
  rw [shiftLow, shiftLow]
  change addr 112 + ((addr (indexSlots k * 4) + addr 7) &&& -8#64) + addr (k * 32) = _
  rw [wordAdd, roundedIndex hk, wordAdd, wordAdd]
  rfl

end Lantern.Proofs.ARM64.lantern_seen_size
