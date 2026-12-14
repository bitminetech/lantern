import LanternProofs.RISCV64.lantern_node_aggregate.Fetch
import LanternProofs.RISCV64.lantern_db_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_aggregate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeAggregate Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev Agrees := StateAgrees

variable {canRead : Addr → Nat → Bool}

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
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧ Agrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 12) : Retired canRead m s 4 (addi rd rs imm) := by
  exact retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) imm rs rd .ADDI)


theorem retireAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .ADD) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .ADD)

theorem retireSub (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .SUB) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .SUB)

theorem retireSll (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 6) : Retired canRead m s 4 (shift rd rs imm .SLLI) :=
  retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SLLI)

theorem retireSrl (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 6) : Retired canRead m s 4 (shift rd rs imm .SRLI) :=
  retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SRLI)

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

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (branch x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, cpuAdvance, branchCpu, cond, hc]

theorem retireBne (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (branch x y imm .BNE) := by
  let cond := decide (s.reg x ≠ s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, cpuAdvance, branchCpu, cond, hc]

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (branch x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, cpuAdvance, branchCpu, cond, hc]

theorem retireBltu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hp : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Retired canRead m s 4 (branch x y imm .BLTU) := by
  let cond := decide ((s.reg x).toNat < (s.reg y).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)).bare imm y x hp
    by_cases hc : (s.reg x).toNat < (s.reg y).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg x).toNat < (s.reg y).toNat <;> simp [cpuStep, cpuAdvance, branchCpu, cond, hc]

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
    readBase, tf, vr, extend_value,zero_extend,Sail.BitVec.zeroExtend, wr, RETIRE_SUCCESS, a]

theorem retire_load_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 4 = true) :
    let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 4))
    let a := s.reg base + imm.signExtend 64
    let v := (read32Mem s.mem a).zeroExtend 64
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧
      SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD4_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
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

theorem retire_load_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1)
    (_aligned : (s.reg base + imm.signExtend 64).toNat % 1 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 1 = true) :
    let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1))
    let a := s.reg base + imm.signExtend 64
    let v := (s.mem a).zeroExtend 64
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧
      SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD1_RAM next s base dst imm true boardNext regsNext ramNext win allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [i, run_bind, hexec, run_pure,ite_true]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retireOr (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .OR) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .OR)

theorem retire_load_8 {canRead : Addr → Nat → Bool}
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

theorem retire_store_8 {canRead : Addr → Nat → Bool}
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

theorem retireLoad (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (dst : Reg) (imm : BitVec 12) (win : RAMWindow (s.reg 10 + imm.signExtend 64) 8)
    (hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0)
    (hr : canReadSpan canRead (s.reg 10 + imm.signExtend 64) 8 = true) :
    Retired canRead m s 4 (load dst imm) :=
  retire_load_8 m s h b 4 10 dst imm win hal hr

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 4 returnInst := by
  let fall := (cpuAdvance s 4).pc
  have bd := b.of_system (SystemRegistersAgree.setNextPC m fall)
  have hexec := run_JALR_zero (setNextPC m fall) s (h.regs.next _) bd 1#5 0#5
    fall (lookup_setNextPC m _) hal
  refine retireBranchAux h b _ true (s.reg 1) ?_ ?_
  · change (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run
        (setNextPC m fall) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m fall) (s.reg 1#5))
    simpa [writeGpr] using hexec
  · change {s with pc := s.reg 1 &&& ~~~(1#64)} = {s with pc := s.reg 1}
    rw [lantern_db_size.evenMask _ hal]

end Lantern.Proofs.RISCV64.lantern_node_aggregate
