import LanternProofs.AddBuilderScan
import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (first byte64 addrVal addrZero)
open ForkDataRoot (Put)
theorem load4 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 328)
     (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (lwu d rs imm))
    (p : Nat) (fit : Fits p 4) (al : p%4 = 0) (can : ∀ q, Within p 4 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 4] ∧
      Put s t d (addr (readLE s.mem p 4)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (lwu d rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 4]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat s.mem p fit,BitVec.toNat_ofNat]
    rfl

theorem load1 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 328)
     (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (getByte d rs imm))
    (p : Nat) (fit : Fits p 1) (can : ∀ q, Within p 1 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 1] ∧
      Put s t d (addr (readLE s.mem p 1)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) (Nat.mod_one p) ptr
  have rt : Retired u s (getByte d rs imm) :=
    lantern_rlp_uint256.retire_load_1 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr,byte64]


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
