import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.EnterArgs


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

abbrev restorePC (e : Setup) (bad : Bool) (k : Nat) :=
  (if bad then shortPC e + 2 else finalPos e 18) + k

open ForkDataRoot (Put)
theorem restoreSlot (ha : Admitted e m a) (h : Ready e i u s) (sp : s.reg 2 = addr (frame e))
    (sec : Secured e s) (lt : j < 11)
    (even : i%2 = 0) (lim : i+2 ≤ length e.pr) (room : i+4 ≤ fetchExtent e.pr ∨ i%4 = 2)
    (imm : BitVec 6) (g : Reg) (ng : g ≠ 0) (off : (imm +++ 0#3).zeroExtend 64 = addr (240+8*j))
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = true)
    (dec : Dec16 e.pr (deltas e.layout e.pr) u i (.Make_instruction_C (.C_LDSP (imm,.Regidx g)))) :
    ∃ v t, Ready e (i+2) v t ∧ Segment e u s v t [rwEvent e i false (slot e j) 8] ∧
      Put s t g (savedWord e j) := by
  have fit := slotFit ha lt
  have ptr : s.reg 2 + (imm +++ 0#3).zeroExtend 64 = addr (slot e j) := by
    rw [sp,off,← BitVec.ofNat_add];unfold slot addr;rw [Nat.add_assoc]
  obtain ⟨win,al,perm⟩ := span fit (framePerm ha (by unfold slot;omega) (by unfold slot;omega))
    (by decide) (by have := frameAligned ha;unfold slot;omega) ptr
  apply write16 ha h even lim room _ wide dec (retire_ldsp h imm g perm win al) rfl g ng _ _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  · change cpuPut (cpuAdvance s 2) g (read64Mem s.mem (s.reg 2 + (imm +++ 0#3).zeroExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit,sec j lt,BitVec.ofNat_toNat];rfl

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
