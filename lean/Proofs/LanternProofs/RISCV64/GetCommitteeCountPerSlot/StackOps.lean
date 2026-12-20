import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Snapshot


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
private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro g hg
    exact (SystemRegistersAgree.setPC written pc g hg).trans (congrArg (fun regs => regs.get? g) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩,hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem imm_sdsp_eq (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm; decide

private theorem ze9 (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by revert x; decide

theorem retire_sdsp (h : Ready e i u s) (imm : BitVec 6) (rs2 : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    Retired u s 2 (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) := by
  let inst := instruction.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC u (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#3 +++ (imm +++ 0#3)), .Regidx rs2, .Regidx 2#5, 8))))
        (setNextPC u (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  obtain ⟨u', hret, hb', hag', hs⟩ := retire_store_8_expanded u s h.agree h.board 2 inst rs2 2#5 (0#3 +++ (imm +++ 0#3))
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) hexp
  refine ⟨u',hret,hb',?_,hs⟩
  rw [himm] at hag'
  exact hag'


theorem retire_ldsp (h : Ready e i u s) (imm : BitVec 6) (rd : Reg)
    (perm : canReadSpan ramWindowPred (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8 = true)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    Retired u s 2 (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) := by
  let inst := instruction.Make_instruction_C (.C_LDSP (imm, .Regidx rd))
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC u (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#3 +++ (imm +++ 0#3)), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC u (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#3 +++ (imm +++ 0#3)).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨u', hret, hb', hag', hs⟩ := retire_load_8_expanded u s h.agree h.board 2 inst 2#5 rd (0#3 +++ (imm +++ 0#3))
    hwin' (by simpa only [himm] using hal) (by rw [himm];exact perm) hexp
  refine ⟨u',hret,hb',?_,hs⟩
  rw [himm] at hag'
  exact hag'


theorem retire0 (h : Ready e i u s) : Retired u s 2 i0 := by
  refine lantern_can_builder_cover_bid.retireExpandedGpr u s h.agree h.board 2 i0
    (addi 2 2 3760) 2 (s.reg 2 + (3760#12).signExtend 64) ?_ ?_
  · dsimp [i0,executeSupported,executeScalar,sp];rfl
  · exact exec_ITYPE _ s (h.agree.regs.next _) 3760 2 2 .ADDI

theorem retire450 (h : Ready e i u s) : Retired u s 2 i450 := by
  refine lantern_can_builder_cover_bid.retireExpandedGpr u s h.agree h.board 2 i450
    (addi 2 2 336) 2 (s.reg 2 + (336#12).signExtend 64) ?_ ?_
  · dsimp [i450,executeSupported,executeScalar,sp];rfl
  · exact exec_ITYPE _ s (h.agree.regs.next _) 336 2 2 .ADDI

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
