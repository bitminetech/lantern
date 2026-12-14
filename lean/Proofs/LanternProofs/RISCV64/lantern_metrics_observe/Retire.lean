import LanternProofs.RISCV64.lantern_metrics_observe.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev Agrees := StateAgrees

variable {canRead : Addr → Nat → Bool}

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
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

private theorem retire_expanded_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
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

private theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

private theorem retireGprExpanded {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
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

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧ Agrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 12) : Retired canRead m s 4 (addi rd rs imm) := by
  exact retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) imm rs rd .ADDI)


private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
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

theorem evenMask (x : Addr) (hal : x.toNat % 2 = 0) : x &&& ~~~(1#64) = x := by
  have hz : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hal]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi0 : i = 0
  · subst i; simp [hz]
  · have he : (18446744073709551614#64)[i] = true := by revert hi hi0; revert i; decide
    simp [he]

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 2 retInst := by
  let i : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported retInst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs i) (setNextPC m (cpuAdvance s 2).pc) := by
    have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
    simp [executeSupported, executeScalar, i, zeros, hz]
  have bd := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) bd 1#5 0#5
      (cpuAdvance s 2).pc (lookup_setNextPC m _) hal
  obtain ⟨m', hm', hb', ha'⟩ :=
    retire_jump_expanded m s h b 2 retInst i (s.reg 1) hexpand hexec
  have hexec' : (executeSupported i).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1)) := by
    simpa [i, writeGpr] using hexec
  refine ⟨m', hm', hb', ?_, retire_expanded_system h hexpand hexec' (lookup_setNextPC _ _) hm'
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩
  simpa only [cpuStep, evenMask _ hal] using ha'

private theorem retire_load_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧
      SystemRegistersAgree m m' := by
  intro i a v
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
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [i, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let i := instruction.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [i, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem pageMask_toNat4 (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem scalarDataRAM4_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 4 = 0) :
    ScalarDataRAM s a 4 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) :=
      Int.ofNat_tmod a.toNat 4
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 4 - 1 = a + BitVec.ofNat 64 3 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat4, pageMask_toNat4, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 4 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(4 : Nat) = a + BitVec.ofNat 64 4 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 4 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(4 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

private theorem vmem_read_addr_4_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (board : ScalarBoard s) (win : RAMWindow a 4)
    (aligned : a.toNat % 4 = 0)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 4 = true) :
    (vmem_read_addr (.Virtaddr a) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (read32Mem m a)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned s a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM s a 4 (.Load .Data) board win aligned (Or.inl rfl)
  have ordinary := (ordinary_mmio s a 4 board win).1
  have rd := mem_read_RAM m s a 4 (.Load .Data) (by decide) board ram ordinary agree allowed
  rw [readValue_four] at rd
  simp only [EStateM.run] at page addr rd
  simp [vmem_read_addr, translate_and_read_value, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, rd, sys_misaligned_order_decreasing,
    bits_of_virtaddr, PreSail.sail_assert, LeanRV64D.sail_assert,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

private theorem execute_LOAD4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    RAMWindow a 4 → a.toNat % 4 = 0 → canReadSpan canRead a 4 = true →
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 4)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((read32Mem s.mem a).zeroExtend 64)) := by
  intro a win aligned allowed
  have readBase := run_readGpr m s regs base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_4_RAM s.mem m a board win aligned agree allowed
  have wr := run_writeGpr m dst ((read32Mem s.mem a).zeroExtend 64)
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) true 4).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, extend_value, zero_extend, Sail.BitVec.zeroExtend, wr, RETIRE_SUCCESS, a]


theorem retireAuipc (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (imm : BitVec 20) : Retired canRead m s 4 (auipc rd imm) :=
  retireGpr h b 4 _ rd _ (run_UTYPE_AUIPC _ s (h.regs.next _) rd imm)

theorem retireShift (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 6) : Retired canRead m s 4 (shift rd rs imm) :=
  retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SLLI)

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (bgeu x y imm) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem retireLd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    Retired canRead m s 4 (ld rd base imm) :=
  retire_load_8 m s h b 4 base rd imm win aligned allowed

theorem retireLwu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 4 = true) :
    Retired canRead m s 4 (lwu rd base imm) := by
  let next := setNextPC m (cpuAdvance s 4).pc
  have boardNext := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have regsNext := h.regs.next (cpuAdvance s 4).pc
  have ramNext := h.ram.of_mem_eq (after := next) rfl
  exact retireGpr h b 4 _ rd _ (execute_LOAD4_RAM next s base rd imm boardNext regsNext ramNext win aligned allowed)

theorem retireSd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retired canRead m s 4 (sd rd base imm) :=
  retire_store_8 m s h b 4 rd base imm win aligned

theorem retireClear (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) : Retired canRead m s 2 (cClear rd) := by
  apply retireGprExpanded h b 2 _ (addi rd 0 0) rd _
  · rfl
  · have hex := exec_ITYPE _ s (h.regs.next (cpuAdvance s 2).pc) 0 0 rd .ADDI
    have h0 : s.reg 0#5 + (0#12).signExtend 64 = 0#64 := by simp [CPU.reg]
    change (executeSupported (addi rd 0 0)).run _ =
      .ok (.Retire_Success ()) (writeGpr _ rd (s.reg 0#5 + (0#12).signExtend 64)) at hex
    rw [h0] at hex
    exact hex

theorem retireCAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) : Retired canRead m s 2 (cAdd rd rs) := by
  let i : instruction := .Make_instruction_R (.RTYPE (.Regidx rs, .Regidx rd, .Regidx rd, .ADD))
  apply retireGprExpanded h b 2 _ i rd _
  · rfl
  · exact exec_RTYPE _ s (h.regs.next _) rs rd rd .ADD

theorem retireCAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (imm : BitVec 6) : Retired canRead m s 2 (cAddi rd imm) := by
  apply retireGprExpanded h b 2 _ (addi rd rd (imm.signExtend 12)) rd _
  · rfl
  · have hx := exec_ITYPE _ s (h.regs.next (cpuAdvance s 2).pc) (imm.signExtend 12) rd rd .ADDI
    have hs : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 12),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 64)]
    change (executeSupported (addi rd rd (imm.signExtend 12))).run _ =
      .ok (.Retire_Success ()) (writeGpr _ rd (s.reg rd + (imm.signExtend 12).signExtend 64)) at hx
    rw [hs] at hx
    exact hx

theorem retireCShift (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) {imm : BitVec 6} (hi : imm = 3 ∨ imm = 4) :
    Retired canRead m s 2 (cShift rd imm) := by
  rcases hi with rfl | rfl
  · exact retireGprExpanded h b 2 _ (shift rd rd 3) rd _ rfl
      (exec_SHIFTIOP _ s (h.regs.next _) 3 rd rd .SLLI)
  · exact retireGprExpanded h b 2 _ (shift rd rd 4) rd _ rfl
      (exec_SHIFTIOP _ s (h.regs.next _) 4 rd rd .SLLI)

private theorem retireCLdAux (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (c : BitVec 3) (rd : Reg)
    (win : RAMWindow (s.reg rd) 8)
    (aligned : (s.reg rd).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg rd) 8 = true)
    (hexpand : (executeSupported (cLd c c)).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (ld rd rd 0)) (setNextPC m (cpuAdvance s 2).pc)) :
    ∃ m', (retireScalar 2 (cLd c c)).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg rd))) ∧
      SystemRegistersAgree m m' := by
  let next := setNextPC m (cpuAdvance s 2).pc
  have boardNext := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have regsNext := h.regs.next (cpuAdvance s 2).pc
  have ramNext := h.ram.of_mem_eq (after := next) rfl
  have ho : s.reg rd + (0#12 : BitVec 12).signExtend 64 = s.reg rd := BitVec.add_zero _
  have hex := execute_LOAD8_RAM next s rd rd 0 boardNext regsNext ramNext (ho.symm ▸ win)
    (ho.symm ▸ aligned) (ho.symm ▸ allowed)
  change (executeSupported (ld rd rd 0)).run next = .ok (.Retire_Success ())
    (writeGpr next rd (read64Mem s.mem (s.reg rd + (0#12).signExtend 64))) at hex
  rw [ho] at hex
  exact retireGprExpanded h b 2 _ _ rd _ hexpand hex

theorem retireCLd3 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (aligned : (s.reg 11).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg 11) 8 = true) : Retired canRead m s 2 (cLd 3 3) := by
  have hstep : cpuStep s (cLd 3 3) = cpuPut (cpuAdvance s 2) 11 (read64Mem s.mem (s.reg 11)) := by
    simp only [cpuStep, show addr (8 * (0#5).toNat) = 0#64 from rfl]
    change cpuPut _ 11 (read64Mem _ (s.reg 11 + 0#64)) = _
    rw [BitVec.add_zero]
  unfold Retired
  rw [hstep]
  exact retireCLdAux m s h b 3 11 win aligned allowed rfl

theorem retireCLd4 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 12) 8) (aligned : (s.reg 12).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg 12) 8 = true) : Retired canRead m s 2 (cLd 4 4) := by
  have hstep : cpuStep s (cLd 4 4) = cpuPut (cpuAdvance s 2) 12 (read64Mem s.mem (s.reg 12)) := by
    simp only [cpuStep, show addr (8 * (0#5).toNat) = 0#64 from rfl]
    change cpuPut _ 12 (read64Mem _ (s.reg 12 + 0#64)) = _
    rw [BitVec.add_zero]
  unfold Retired
  rw [hstep]
  exact retireCLdAux m s h b 4 12 win aligned allowed rfl

theorem retireCJump (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 (cJump (-8)) := by
  let i : instruction := .Make_instruction_J (.JAL ((-16 : BitVec 21), .Regidx 0))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (cJump (-8))).run next = .ok (.ExecuteAs i) next := by
    rfl
  have bd := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec := run_JAL next s (h.regs.next _) bd 0 (-16) (cpuAdvance s 2).pc
    (lookup_setNextPC m _) (by decide) hp
  obtain ⟨m', hm', hb', ha'⟩ :=
    retire_jump_expanded m s h b 2 (cJump (-8)) i (s.pc + (-16)) hexpand hexec
  have he : (executeSupported i).run next = .ok (.Retire_Success ()) (setNextPC next (s.pc + (-16))) := by
    simpa [i, writeGpr] using hexec
  exact ⟨m', hm', hb', ha', retire_expanded_system h hexpand he (lookup_setNextPC _ _) hm'
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩

end Lantern.Proofs.RISCV64.lantern_metrics_observe
