import LanternProofs.RISCV64.PtcVote.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

theorem retire_expanded_system {canRead : Addr → Nat → Bool} {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst expanded : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s k).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem retireGprExpanded {canRead : Addr → Nat → Bool} {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (v : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr_expanded m s h b bytes i expanded dst v hexpand hexec
  refine ⟨m', hret, hb, ha, retire_expanded_system (target := (cpuAdvance s bytes).pc) h hexpand hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

theorem retire_branch_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  dsimp only
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board bytes i cond target hexec
  refine ⟨m', hret, hb', hag', ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system agree hexec (lookup_setNextPC _ _) hret
      (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system agree hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retire_branch_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  dsimp only
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch_expanded m s agree board bytes i expanded cond target hexpand hexec
  refine ⟨m', hret, hb', hag', ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_expanded_system agree hexpand hexec (lookup_setNextPC _ _) hret
      (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_expanded_system agree hexpand hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retire_jump_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s agree board bytes i expanded target hexpand hexec
  have h : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) := by
    simpa [writeGpr] using hexec
  exact ⟨m', hret, hb', hag',
    retire_expanded_system agree hexpand h (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩


theorem retire0 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i0 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 13 0 17 .ADD
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (alu 17 0 13 .ADD) 17 _ rfl ex

theorem retire24 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i24 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 11 7 7 .ADD
  exact retireGprExpanded h b 2 _ (alu 7 7 11 .ADD) 7 _ rfl ex

theorem retire42 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i42 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 10 7 7 .ADD
  exact retireGprExpanded h b 2 _ (alu 7 7 10 .ADD) 7 _ rfl ex

theorem retire10 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i10 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 0 0 5 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 5 0 0) 5 _ rfl ex

theorem retire12 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i12 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 0 0 6 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 6 0 0) 6 _ rfl ex

theorem retire14 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (.Make_instruction_C (.C_LI (16#6,.Regidx 7))) := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 16 0 7 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 7 0 16) 7 _ rfl ex

theorem retire34 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i34 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 1 6 6 .ADDI
  exact retireGprExpanded h b 2 _ (addi 6 6 1) 6 _ rfl ex

theorem retire48 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i48 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 1 0 29 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 29 0 1) 29 _ rfl ex

theorem retire130 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i130 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 1 5 5 .ADDI
  exact retireGprExpanded h b 2 _ (addi 5 5 1) 5 _ rfl ex

theorem retire138 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i138 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 0 0 10 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 10 0 0) 10 _ rfl ex

theorem retire2 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12 + addr 8) 8) (al : (s.reg 12 + addr 8).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 12 + addr 8) 8 = true) :
    Retired canRead m s 2 i2 := by
  exact retireGprExpanded h b 2 _ (readAt 13 12 8) 13 _ rfl
    (execute_LOAD8_RAM _ s 12 13 8 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire4 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12 + addr 16) 8) (al : (s.reg 12 + addr 16).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 12 + addr 16) 8 = true) :
    Retired canRead m s 2 i4 := by
  exact retireGprExpanded h b 2 _ (readAt 14 12 16) 14 _ rfl
    (execute_LOAD8_RAM _ s 12 14 16 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire6 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12 + addr 24) 8) (al : (s.reg 12 + addr 24).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 12 + addr 24) 8 = true) :
    Retired canRead m s 2 i6 := by
  exact retireGprExpanded h b 2 _ (readAt 15 12 24) 15 _ rfl
    (execute_LOAD8_RAM _ s 12 15 24 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire8 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12 + addr 0) 8) (al : (s.reg 12 + addr 0).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 12 + addr 0) 8 = true) :
    Retired canRead m s 2 i8 := by
  exact retireGprExpanded h b 2 _ (readAt 12 12 0) 12 _ rfl
    (execute_LOAD8_RAM _ s 12 12 0 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire30 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 i30 := by
  apply retireBranchAux h b _ (decide (s.reg 7 ≠ s.reg 12)) (s.pc + 100)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 7 12 100 (by decide) hp
    by_cases hc : s.reg 7#5 = s.reg 12#5 <;> simpa [hc,i30,br] using he
  · by_cases hc : s.reg 7#5 = s.reg 12#5 <;> simp [i30,cpuStep, lantern_store_size.cpuStep, cpuAdvance, hc]

theorem retire36 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 i36 := by
  have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 15 0 94 (by decide) hp
  rw [show s.reg 0 = 0#64 by rfl] at he
  obtain ⟨t,r,hb,ag,sys⟩ := retire_branch_expanded_system m s h b 2 i36
    (br 15 0 94 .BEQ) (decide (s.reg 15 = 0)) (s.pc + 94) rfl (by simpa using he)
  refine ⟨t,r,hb,?_,sys⟩
  by_cases eq : s.reg 15#5 = 0#64 <;> simpa [i36,cpuStep,cpuAdvance,eq] using ag

theorem retire132 (p : Preset) (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 (i132 p) := by
  cases p
  case minimal =>
    exact retire_jump_expanded_system m s h b 2 (i132 .minimal) (.Make_instruction_J (.JAL (-118#21,.Regidx 0)))
        (s.pc + (-118#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
          (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-118#21) _ (lookup_setNextPC m _) (by decide) hp)
  case mainnet =>
    exact retire_jump_expanded_system m s h b 2 (i132 .mainnet) (.Make_instruction_J (.JAL (-120#21,.Regidx 0)))
        (s.pc + (-120#21).signExtend 64) rfl (run_JAL _ s (h.regs.next _)
          (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 (-120#21) _ (lookup_setNextPC m _) (by decide) hp)

end Lantern.Proofs.RISCV64.PtcVote
