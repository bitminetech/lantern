import LanternProofs.RISCV64.lantern_base64url.SailStep

/-!
Sail instruction execution and retirement lemmas (`retireScalar`, `stepScalar`) for
all RV64GC instructions used by `lantern_base64url`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_base64url

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

/-! ## Single-byte write helpers -/

def putByte (s : SailMachine) (address : Nat) (value : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert address value }

@[simp] theorem putByte_regs (s : SailMachine) (address : Nat) (value : BitVec 8) :
    (putByte s address value).regs = s.regs := rfl

theorem RAMAgrees.putByte {mem : Lantern.Reference.Memory} {s : SailMachine}
    (agree : RAMAgrees mem s) (a : Addr) (v : BitVec 8) :
    RAMAgrees (writeMem1 mem a v) (putByte s a.toNat v) := by
  intro q hq
  by_cases heq : q = a
  · subst heq; simp [lantern_base64url.putByte, writeMem1]
  · have hdiff : q.toNat ≠ a.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    have hdiff' : a.toNat ≠ q.toNat := Ne.symm hdiff
    simpa [lantern_base64url.putByte, writeMem1, heq, Std.ExtHashMap.getElem?_insert, hdiff, hdiff'] using agree q hq

private theorem write_ram_plain1 (s : SailMachine) (a : Addr) (v : BitVec 8) :
    (Functions.write_ram .Write_plain (.Physaddr a) 1 v ()).run s =
      .ok true (putByte s a.toNat v) := by
  simp [Functions.write_ram, sail_mem_write, writeBytes, writeByte,
    List.ofFn_succ, List.ofFn_zero,
    EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    lantern_base64url.putByte]

set_option linter.unusedSimpArgs false in
private theorem mem_write_ea_RAM1 (s : SailMachine) (a : Addr)
    (board : ScalarBoard s) (win : RAMWindow a 1) :
    (mem_write_ea (.Physaddr a) 1 (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 1 (.Store .Data) board win (Nat.mod_one _) (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 1 (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    write_ram_ea, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv]

set_option linter.unusedSimpArgs false in
private theorem mem_write_value_RAM1 (s : SailMachine) (a : Addr) (v : BitVec 8)
    (board : ScalarBoard s) (win : RAMWindow a 1) :
    (mem_write_value (.Physaddr a) 1 v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByte s a.toNat v) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 1 (.Store .Data) board win (Nat.mod_one _) (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 1 (.Store .Data) ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a 1 board win).2
  have wr := write_ram_plain1 s a v
  have hslice : Sail.BitVec.extractLsb v 7 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv, pma, pmp, ordinary, wr,
    Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
    sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
    PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, hslice]

private theorem split_on_page_boundary_one (s : SailMachine) (a : Addr) :
    (split_on_page_boundary a 1).run s = .ok (↑(1 : Nat), 0) s := by
  have h1 : Sail.BitVec.subInt (Sail.BitVec.addInt a ↑(1 : Nat)) 1 = a := by
    change (a + 1#64) - 1#64 = a
    exact BitVec.add_sub_cancel a 1#64
  unfold split_on_page_boundary
  rw [h1]
  simp [BEq.rfl]

private theorem aligned_vaddr_one (a : Addr) : is_aligned_vaddr (.Virtaddr a) 1 = true := by
  simp [is_aligned_vaddr, Sail.BitVec.toNatInt]

set_option linter.unusedSimpArgs false in
private theorem transformDataAddress_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (board : ScalarBoard s) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMask := board.security
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have lg0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have lg1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have lg2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have sg0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have sg1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have sg2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe,
      MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      hStatus, hMprv, hPriv, get_pmlen, is_pmm_applicable, get_pmm, hMask,
      _get_Seccfg_PMM, pmm_mode_backwards, pm_transform_PA, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, zero_extend, Sail.BitVec.zeroExtend,
      lg0, lg1, lg2, sg0, sg1, sg2]

/-! ## `executeSupported` lemmas for our scalar opcodes -/

local macro "runAlu " h:term : tactic =>
  `(tactic| simp [run_bind, run_pure, run_map, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
    run_readGpr _ _ $h, run_writeGpr, RETIRE_SUCCESS,
    sign_extend, Sail.BitVec.signExtend, get_arch_pc, run_readRegister _ .PC _ ($h).pc])

theorem run_UTYPE_AUIPC (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 20) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .AUIPC)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.pc + (imm ++ 0#12).signExtend 64)) := by
  change (execute_UTYPE imm (.Regidx d) .AUIPC).run m = _
  unfold execute_UTYPE
  runAlu h

theorem run_ITYPE_ADDI (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) :
    (executeSupported (.Make_instruction_I (.ITYPE (imm, .Regidx x, .Regidx d, .ADDI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x + imm.signExtend 64)) := by
  change (execute_ITYPE imm (.Regidx x) (.Regidx d) .ADDI).run m = _
  unfold execute_ITYPE
  runAlu h

theorem run_ITYPE_ANDI (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) :
    (executeSupported (.Make_instruction_I (.ITYPE (imm, .Regidx x, .Regidx d, .ANDI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x &&& imm.signExtend 64)) := by
  change (execute_ITYPE imm (.Regidx x) (.Regidx d) .ANDI).run m = _
  unfold execute_ITYPE
  runAlu h

theorem run_SHIFTIOP_SLLI (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (shamt : BitVec 6) :
    (executeSupported (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx x, .Regidx d, .SLLI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x <<< shamt.toNat)) := by
  change (execute_SHIFTIOP shamt (.Regidx x) (.Regidx d) .SLLI).run m = _
  unfold execute_SHIFTIOP
  runAlu h
  simp [Sail.shift_bits_left, Sail.BitVec.extractLsb, BitVec.extractLsb,
    LeanRV64D.Functions.log2_xlen]
  rfl

theorem run_SHIFTIOP_SRLI (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (shamt : BitVec 6) :
    (executeSupported (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx x, .Regidx d, .SRLI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x >>> shamt.toNat)) := by
  change (execute_SHIFTIOP shamt (.Regidx x) (.Regidx d) .SRLI).run m = _
  unfold execute_SHIFTIOP
  runAlu h
  simp [Sail.shift_bits_right, Sail.BitVec.extractLsb, BitVec.extractLsb,
    LeanRV64D.Functions.log2_xlen]
  rfl

theorem run_RTYPE_ADD (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) :
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .ADD)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x + s.reg y)) := by
  change (execute_RTYPE (.Regidx y) (.Regidx x) (.Regidx d) .ADD).run m = _
  unfold execute_RTYPE
  runAlu h

theorem run_RTYPE_OR (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) :
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .OR)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x ||| s.reg y)) := by
  change (execute_RTYPE (.Regidx y) (.Regidx x) (.Regidx d) .OR).run m = _
  unfold execute_RTYPE
  runAlu h

set_option linter.unusedSimpArgs false in
private theorem run_jump_to (m : SailMachine) (target : Addr)
    (haligned : Sail.BitVec.access target 0 = 0#1) (board : ScalarBoard m) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hc := run_currentlyEnabled_zca m board.misa
  cases hb : bit_to_bool (Sail.BitVec.access target 1) <;>
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.assert, PreSail.sail_assert,
    LeanRV64D.sail_assert, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    beq_self_eq_true, ite_true, ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift,
    run_map, andM, orM, toBool, run_bind, run_pure, run_set_next_pc, hc,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ite_false, hb]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  have h1 : (2 ^ 64 : Nat) % 2 = 0 := by decide
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

set_option linter.unusedSimpArgs false in
theorem run_BTYPE_BEQ (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BEQ)))).run m =
      .ok (.Retire_Success ())
        (if s.reg x = s.reg y then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    (access0_of_mod2 (mod2_add_even hpc2 himm2)) board
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BEQ).run m = _
  unfold execute_BTYPE
  by_cases heq : s.reg x = s.reg y
  · simp [heq, run_readGpr _ _ h, run_readRegister _ .PC _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump, RETIRE_SUCCESS]
  · simp [heq, run_readGpr _ _ h, RETIRE_SUCCESS]

set_option linter.unusedSimpArgs false in
theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if s.reg x < s.reg y then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    (access0_of_mod2 (mod2_add_even hpc2 himm2)) board
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : s.reg x < s.reg y
  · have hlt' : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simpa [zopz0zI_u, Sail.BitVec.toNatInt, BitVec.lt_def] using hlt
    simp [hlt, hlt', run_readGpr _ _ h, run_readRegister _ .PC _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump, RETIRE_SUCCESS]
  · have hlt' : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simpa [zopz0zI_u, Sail.BitVec.toNatInt, BitVec.lt_def] using hlt
    simp [hlt, hlt', run_readGpr _ _ h, RETIRE_SUCCESS]

set_option linter.unusedSimpArgs false in
theorem run_JAL (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (d : Reg) (imm : BitVec 21) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (himm2 : (imm.signExtend 64).toNat % 2 = 0) (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JAL (imm, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + imm.signExtend 64)) d link) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    (access0_of_mod2 (mod2_add_even hpc2 himm2)) board
  change (execute_JAL imm (.Regidx d)).run m = _
  unfold execute_JAL
  simp [get_next_pc, sign_extend, Sail.BitVec.signExtend, run_readRegister _ .PC _ h.pc,
    run_readRegister _ .nextPC _ hlink, hJump, run_writeGpr, run_map]

set_option linter.unusedSimpArgs false in
private theorem zicfilp_off (m : SailMachine) (board : ScalarBoard m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister m .mseccfg 0 board.security, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister m .cur_privilege .Machine board.privilege,
    hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
theorem run_JALR_zero (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x)) d link) := by
  have hMask : Sail.BitVec.update (s.reg x) 0 0#1 = s.reg x := by
    have h0 : (s.reg x)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [hx2]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    by_cases hne : i = 0
    · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
    · have hmaskBit : (18446744073709551614#64)[i] = true := by
        revert hi hne; revert i; decide
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hne, hmaskBit]
  have hJump := run_jump_to m (s.reg x) (access0_of_mod2 hx2) board
  have hcf := zicfilp_off m board
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR 0#12 (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_bind, run_map, run_pure, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ .nextPC _ hlink, hMask, hJump, run_writeGpr]

set_option linter.unusedSimpArgs false in
private theorem vmem_read_addr_RAM1 (mem : Lantern.Reference.Memory) (m : SailMachine) (a : Addr)
    (board : ScalarBoard m) (win : RAMWindow a 1) (agree : RAMAgrees mem m) :
    (vmem_read_addr (.Virtaddr a) 1 (.Load .Data) false false false).run m =
      .ok (.Ok (mem a)) m := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have page := split_on_page_boundary_one m a
  have align := aligned_vaddr_one a
  have addr := translateAddr_bare m a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM m a 1 (.Load .Data) board win (Nat.mod_one _) (Or.inl rfl)
  have mread := mem_read_RAM mem m a 1 (.Load .Data) (by decide) board win ram agree
  have read1 : readValue mem a 1 = mem a := rfl
  simp only [EStateM.run] at page addr mread
  have tr : (translate_and_read_value (.Virtaddr a) 1 (.Load .Data) false false false).run m =
      .ok (.Ok (.Physaddr a, mem a)) m := by
    simp [translate_and_read_value, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, addr, mread, read1]
  simp only [EStateM.run] at tr
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not, show (Privilege.Machine == .Machine) = true from rfl, show (SATPMode.Bare == .Bare) = true from rfl,
    hStatus, hMprv, hPriv, page, align, tr, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

set_option linter.unusedSimpArgs false in
private theorem vmem_write_addr_RAM1 (m : SailMachine) (a : Addr) (v : BitVec 8)
    (board : ScalarBoard m) (win : RAMWindow a 1) :
    (vmem_write_addr (.Virtaddr a) 1 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByte m a.toNat v) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have page := split_on_page_boundary_one m a
  have align := aligned_vaddr_one a
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM1 m a board win
  have wr := mem_write_value_RAM1 m a v board win
  have hslice : Sail.BitVec.extractLsb v 7 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at page addr ea wr
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    show (SATPMode.Bare == .Bare) = true from rfl,
    hStatus, hMprv, hPriv, page, align, addr, ea, wr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, is_store_conditional, PreSail.assert, PreSail.sail_assert,
    LeanRV64D.sail_assert, hslice]

set_option linter.unusedSimpArgs false in
theorem run_LOAD_byte (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (agree : RAMAgrees s.mem m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((s.mem a).zeroExtend 64)) := by
  intro a
  have readBase := run_readGpr m s h base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_RAM1 s.mem m a board win agree
  have wr := run_writeGpr m dst ((s.mem a).zeroExtend 64)
  have hwidth : (1 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hext : extend_value true (s.mem a) = (s.mem a).zeroExtend 64 := rfl
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) true 1).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, hext, wr, RETIRE_SUCCESS, a]

set_option linter.unusedSimpArgs false in
theorem run_STORE_byte (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (agree : RAMAgrees s.mem m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
      .ok (.Retire_Success ()) (putByte m a.toNat v) ∧
    ScalarBoard (putByte m a.toNat v) ∧
    RAMAgrees (writeMem1 s.mem a v) (putByte m a.toNat v) := by
  intro a v
  have readBase := run_readGpr m s h base
  have readSrc := run_readGpr m s h src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM1 m a v board win
  have hwidth : (1 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb (s.reg src) 7 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at readBase readSrc tf vw
  simp only [a, BitVec.toNat_add] at vw
  refine ⟨?_, board.of_system (fun _ _ => rfl), agree.putByte a v⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 1).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a, BitVec.toNat_add]

/-! ## `retireScalar` and `stepScalar` unified wrappers -/

theorem retire_gpr (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (val : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees m' (cpuPut (cpuAdvance s bytes) dst val) := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by simp)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact ((agree.regs.next pc).put dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retire_gpr_expanded (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees m' (cpuPut (cpuAdvance s bytes) dst val) := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by simp)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact ((agree.regs.next pc).put dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retire_branch (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees m' { s with pc := nextPC } := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, ite_true, run_bind, run_pure]
      rw [run_tick_pc _ target (by simp)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, Bool.false_eq_true, ite_false, run_bind, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl

theorem retire_branch_expanded (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees m' { s with pc := nextPC } := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, ite_true, run_pure]
      rw [run_tick_pc _ target (by simp)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, Bool.false_eq_true, ite_false, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl

theorem retire_jump_expanded (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees m' { s with pc := target } := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; simp [next])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)

theorem retire_store_byte (m : SailMachine) (s : CPU) (agree : StateAgrees m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    run_STORE_byte next s regsNext boardNext ramNext base src imm win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem stepScalar_rvc (m m' : SailMachine) (s : CPU) (agree : StateAgrees m s)
    (board : ScalarBoard m) (hmod2 : s.pc.toNat % 2 = 0)
    (win2 : RAMWindow s.pc 2) (win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hw : BitVec 16) (hread : readValue s.mem s.pc 2 = hw) (hrvc : isRVC hw = true)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (hret : (retireScalar 2 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  have hfetch := fetch_RAM_rvc s.mem m s.pc board agree.regs.pc hmod2 win2 win4 agree.ram (hread ▸ hrvc)
  have hzca := run_currentlyEnabled_zca m board.misa
  simp only [stepScalar, run_bind, hfetch, hread, hzca, Bool.not_true, Bool.false_eq_true,
    ite_false, hdec, hret, ite_true, run_pure]

theorem stepScalar_base (m m' : SailMachine) (s : CPU) (agree : StateAgrees m s)
    (board : ScalarBoard m) (hmod2 : s.pc.toNat % 2 = 0)
    (win4 : RAMWindow s.pc 4)
    (w : BitVec 32) (hread : readValue s.mem s.pc 4 = w) (hrvc : isRVC (readValue s.mem s.pc 2) = false)
    (inst : instruction) (hdec : (ext_decode w).run m = .ok inst m)
    (hret : (retireScalar 4 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  have hfetch := fetch_RAM_base s.mem m s.pc board agree.regs.pc hmod2 win4 agree.ram hrvc
  simp only [stepScalar, run_bind, hfetch, hread, hdec, hret, ite_true, run_pure]

end Lantern.Proofs.RISCV64.lantern_base64url
end
