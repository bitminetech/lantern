import LanternProofs.RISCV64.SeenIndex.Decode

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

abbrev Agrees := StateAgrees

theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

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


theorem retire0 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 88) 8) (al : (s.reg 10 + addr 88).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 88) 8 = true) :
    Retired canRead m s 2 i0 := by
  exact retireGprExpanded h b 2 _ (readAt 11 10 88) 11 _ rfl
    (execute_LOAD8_RAM _ s 10 11 88 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire2 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 80) 8) (al : (s.reg 10 + addr 80).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 80) 8 = true) :
    Retired canRead m s 2 i2 := by
  exact retireGprExpanded h b 2 _ (readAt 12 10 80) 12 _ rfl
    (execute_LOAD8_RAM _ s 10 12 80 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire4 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i4 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 10 12 12 .ADD
  exact retireGprExpanded h b 2 _ (alu 12 12 10 .ADD) 12 _ rfl ex

theorem retire6 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i6 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (0) 0 13 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 13 0 (0)) 13 _ rfl ex

theorem retire16 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i16 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 12 5 5 .ADD
  exact retireGprExpanded h b 2 _ (alu 5 5 12 .ADD) 5 _ rfl ex

theorem retire22 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i22 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (1) 13 13 .ADDI
  exact retireGprExpanded h b 2 _ (addi 13 13 (1)) 13 _ rfl ex

theorem retire26 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i26 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (-1) 11 11 .ADDI
  exact retireGprExpanded h b 2 _ (addi 11 11 (-1)) 11 _ rfl ex

theorem retire28 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 16) 8) (al : (s.reg 10 + addr 16).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 16) 8 = true) :
    Retired canRead m s 2 i28 := by
  exact retireGprExpanded h b 2 _ (readAt 14 10 16) 14 _ rfl
    (execute_LOAD8_RAM _ s 10 14 16 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire30 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 8) 8) (al : (s.reg 10 + addr 8).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 8) 8 = true) :
    Retired canRead m s 2 i30 := by
  exact retireGprExpanded h b 2 _ (readAt 13 10 8) 13 _ rfl
    (execute_LOAD8_RAM _ s 10 13 8 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire32 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i32 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 10 13 13 .ADD
  exact retireGprExpanded h b 2 _ (alu 13 13 10 .ADD) 13 _ rfl ex

theorem retire42 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i42 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (0) 0 15 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 15 0 (0)) 15 _ rfl ex

theorem retire48 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i48 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (1) 15 15 .ADDI
  exact retireGprExpanded h b 2 _ (addi 15 15 (1)) 15 _ rfl ex

theorem retire100 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i100 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 12 5 5 .ADD
  exact retireGprExpanded h b 2 _ (alu 5 5 12 .ADD) 5 _ rfl ex

theorem retire110 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i110 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (1) 16 16 .ADDI
  exact retireGprExpanded h b 2 _ (addi 16 16 (1)) 16 _ rfl ex

theorem retire124 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i124 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (0) 0 10 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 10 0 (0)) 10 _ rfl ex

theorem retire62 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i62 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 5 16 16 .ADD
  exact retireGprExpanded h b 2 _ (alu 16 16 5 .ADD) 16 _ rfl ex

theorem retire72 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i72 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 5 16 16 .ADD
  exact retireGprExpanded h b 2 _ (alu 16 16 5 .ADD) 16 _ rfl ex

theorem retire82 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i82 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 5 16 16 .ADD
  exact retireGprExpanded h b 2 _ (alu 16 16 5 .ADD) 16 _ rfl ex

end Lantern.Proofs.RISCV64.SeenIndex
