import LanternProofs.ARM64.SeenIndex.Program

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega



abbrev loadCell : Instr := .ldr .W32 .W32 false (r 8) (.RegOffset (r 2) (r 6) .UXTX 2)
theorem readCell (p : Program) (s : State)
    (hc : s.mem.canRead (get s 2 + (get s 6 <<< 2)) 4 = true) :
    p.evalInst loadCell s =
      (put s 8 ((s.mem.read32 (get s 2 + (get s 6 <<< 2))).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 2#5) + (s.readReg64 (.gpr 6#5) <<< 2)) 4 = true at hc
  simp [Program.evalInst,loadCell,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,extendVal,hc,State.writeReg]
  <;> rfl

theorem madd8 (p : Program) (s : State) :
    p.evalInst (.dataProc3 .W64 .MADD (r 6) (r 6) (r 9) (r 8)) s =
      (put s 6 (get s 6 * get s 9 + get s 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64, BitVec.add_comm] <;> rfl

theorem madd7 (p : Program) (s : State) :
    p.evalInst (.dataProc3 .W64 .MADD (r 6) (r 6) (r 9) (r 7)) s =
      (put s 6 (get s 6 * get s 9 + get s 7)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64, BitVec.add_comm] <;> rfl

theorem xorStep (p : Program) (s : State) :
    p.evalInst (.logicalShift .W64 .EOR (r 6) (r 6) (r 6) .LSR 29) s =
      (put s 6 (get s 6 ^^^ (get s 6 >>> 29))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  <;> rfl

theorem subStep (p : Program) (s : State) (dst n : Nat) (lt : n < 4096) :
    p.evalInst (immOp .SUB dst dst (BitVec.ofNat 12 n)) s =
      (put s dst (get s dst - addr n)).advancePC := by
  have hh : (BitVec.ofNat 12 n).zeroExtend 64 = addr n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Program.evalInst,immOp,execInstWithSvc,evalAddSub,hh,State.writeReg,subResult] <;> rfl

def Path (e : Env) (s t : State) (log : List Event) :=
  ∀ f l, DWalk e.prog e.mkEvent 0 t f l → DWalk e.prog e.mkEvent 0 s f (log ++ l)

end Lantern.ARM64.SeenIndex
