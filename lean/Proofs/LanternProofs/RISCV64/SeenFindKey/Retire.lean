import LanternProofs.RISCV64.SeenFindKey.Decode

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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


theorem retire8 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11 + addr 0) 8) (al : (s.reg 11 + addr 0).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 11 + addr 0) 8 = true) :
    Retired canRead m s 2 i8 := by
  exact retireGprExpanded h b 2 _ (readAt 15 11 0) 15 _ rfl
    (execute_LOAD8_RAM _ s 11 15 0 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire46 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i46 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (-1) 6 6 .ADDI
  exact retireGprExpanded h b 2 _ (addi 6 6 (-1)) 6 _ rfl ex

theorem retire48 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 80) 8) (al : (s.reg 10 + addr 80).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 80) 8 = true) :
    Retired canRead m s 2 i48 := by
  exact retireGprExpanded h b 2 _ (readAt 13 10 80) 13 _ rfl
    (execute_LOAD8_RAM _ s 10 13 80 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire50 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i50 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 10 13 13 .ADD
  exact retireGprExpanded h b 2 _ (alu 13 13 10 .ADD) 13 _ rfl ex

theorem retire52 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10 + addr 8) 8) (al : (s.reg 10 + addr 8).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 10 + addr 8) 8 = true) :
    Retired canRead m s 2 i52 := by
  exact retireGprExpanded h b 2 _ (readAt 14 10 8) 14 _ rfl
    (execute_LOAD8_RAM _ s 10 14 8 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire54 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i54 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 14 10 10 .ADD
  exact retireGprExpanded h b 2 _ (alu 10 10 14 .ADD) 10 _ rfl ex

theorem retire56 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i56 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (-32) 10 10 .ADDI
  exact retireGprExpanded h b 2 _ (addi 10 10 (-32)) 10 _ rfl ex

theorem retire66 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i66 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 13 14 14 .ADD
  exact retireGprExpanded h b 2 _ (alu 14 14 13 .ADD) 14 _ rfl ex

theorem retire80 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i80 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 10 14 14 .ADD
  exact retireGprExpanded h b 2 _ (alu 14 14 10 .ADD) 14 _ rfl ex

theorem retire130 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i130 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (1) 15 15 .ADDI
  exact retireGprExpanded h b 2 _ (addi 15 15 (1)) 15 _ rfl ex

theorem retire134 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i134 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (0) 0 13 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 13 0 (0)) 13 _ rfl ex

theorem retire138 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i138 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (1) 0 13 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 13 0 (1)) 13 _ rfl ex

theorem retire142 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i142 := by
  have ex := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) (0) 0 10 .ADDI
  simp only [show s.reg 0 = 0#64 by rfl,BitVec.zero_add] at ex
  exact retireGprExpanded h b 2 _ (addi 10 0 (0)) 10 _ rfl ex

theorem retire14 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11 + addr 24) 8) (al : (s.reg 11 + addr 24).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 11 + addr 24) 8 = true) :
    Retired canRead m s 2 i14 := by
  exact retireGprExpanded h b 2 _ (readAt 13 11 24) 13 _ rfl
    (execute_LOAD8_RAM _ s 11 13 24 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire16 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i16 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 13 15 15 .ADD
  exact retireGprExpanded h b 2 _ (alu 15 15 13 .ADD) 15 _ rfl ex

theorem retire22 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11 + addr 16) 8) (al : (s.reg 11 + addr 16).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 11 + addr 16) 8 = true) :
    Retired canRead m s 2 i22 := by
  exact retireGprExpanded h b 2 _ (readAt 13 11 16) 13 _ rfl
    (execute_LOAD8_RAM _ s 11 13 16 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire24 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i24 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 13 15 15 .ADD
  exact retireGprExpanded h b 2 _ (alu 15 15 13 .ADD) 15 _ rfl ex

theorem retire30 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11 + addr 8) 8) (al : (s.reg 11 + addr 8).toNat % 8 = 0)
    (span : canReadSpan canRead (s.reg 11 + addr 8) 8 = true) :
    Retired canRead m s 2 i30 := by
  exact retireGprExpanded h b 2 _ (readAt 13 11 8) 13 _ rfl
    (execute_LOAD8_RAM _ s 11 13 8 (b.of_system (SystemRegistersAgree.setNextPC m _))
      (h.regs.next _) (h.ram.of_mem_eq rfl) win al span)

theorem retire32 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 i32 := by
  have ex := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) 13 15 15 .ADD
  exact retireGprExpanded h b 2 _ (alu 15 15 13 .ADD) 15 _ rfl ex

end Lantern.Proofs.RISCV64.SeenFindKey
