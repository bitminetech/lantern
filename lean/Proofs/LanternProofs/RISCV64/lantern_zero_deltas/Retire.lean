import LanternProofs.RISCV64.lantern_zero_deltas.Fetch

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2300000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU)
    (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
    ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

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
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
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
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', this]

theorem retireAsGpr {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (bytes : Nat) (inst expanded : instruction)
    (rd : Reg) (v : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) rd v))
    (hs : cpuStep s inst = cpuPut (cpuAdvance s bytes) rd v) :
    Retired canRead m s bytes inst := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr_expanded m s h b bytes inst expanded rd v hexpand hexec
  exact ⟨m', hr, hb, hs ▸ ha, retire_expanded_system h hexpand hexec
    (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ rd v))⟩

theorem retireGpr {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (bytes : Nat) (inst : instruction)
    (rd : Reg) (v : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) rd v))
    (hs : cpuStep s inst = cpuPut (cpuAdvance s bytes) rd v) :
    Retired canRead m s bytes inst := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr m s h b bytes inst rd v hexec
  exact ⟨m', hr, hb, hs ▸ ha, retire_system h hexec
    (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ rd v))⟩

private theorem signExtendTwice6 (x : BitVec 6) : (x.signExtend 12).signExtend 64 = x.signExtend 64 := by
  revert x
  decide

theorem retireCAddi {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 6) (rd : Reg) :
    Retired canRead m s 2 (caddi imm rd) := by
  let imm12 := imm.signExtend 12
  let exp := wideAdd imm12 rd rd
  apply retireAsGpr m s h b 2 (caddi imm rd) exp rd (s.reg rd + imm.signExtend 64)
  · rfl
  · simpa only [exp, imm12, signExtendTwice6] using exec_ITYPE _ s (h.regs.next _) imm12 rd rd .ADDI
  · rfl

theorem retireCLi {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 6) (rd : Reg) :
    Retired canRead m s 2 (cimm imm rd) := by
  let imm12 := imm.signExtend 12
  let exp := wideAdd imm12 0 rd
  apply retireAsGpr m s h b 2 (cimm imm rd) exp rd (imm.signExtend 64)
  · rfl
  · simpa [exp, imm12, signExtendTwice6, CPU.reg] using exec_ITYPE _ s (h.regs.next _) imm12 0 rd .ADDI
  · rfl

theorem retireCShift {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 6) (rd : Reg) :
    Retired canRead m s 2 (cshift imm rd) := by
  let exp := instruction.Make_instruction_S (.SHIFTIOP (imm, .Regidx rd, .Regidx rd, .SLLI))
  exact retireAsGpr m s h b 2 (cshift imm rd) exp rd _
    rfl (exec_SHIFTIOP _ s (h.regs.next _) imm rd rd .SLLI) rfl

theorem retireCMove {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (rd rs : Reg) :
    Retired canRead m s 2 (cmove rd rs) := by
  let exp := instruction.Make_instruction_R (.RTYPE (.Regidx rs, .Regidx 0, .Regidx rd, .ADD))
  apply retireAsGpr m s h b 2 (cmove rd rs) exp rd (s.reg rs)
  · rfl
  · simpa [exp, CPU.reg] using exec_RTYPE _ s (h.regs.next _) rs 0 rd .ADD
  · rfl

theorem retireAdd {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 12) (rs rd : Reg) :
    Retired canRead m s 4 (wideAdd imm rs rd) :=
  retireGpr m s h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) imm rs rd .ADDI) rfl

theorem retireShift {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 6) (rs rd : Reg) :
    Retired canRead m s 4 (.Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SLLI))) :=
  retireGpr m s h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SLLI) rfl

theorem retireAuipc {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (.Make_instruction_U (.UTYPE (imm, .Regidx 1, .AUIPC))) :=
  retireGpr m s h b 4 _ 1 _ (run_UTYPE_AUIPC _ s (h.regs.next _) 1 imm) rfl

theorem retireCompare {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 13) (lhs rhs : Reg)
    (ht : (s.pc + imm.signExtend 64).toNat % 2 = 0) :
    Retired canRead m s 4 (compare imm lhs rhs) := by
  let inst := compare imm lhs rhs
  have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
    (b.of_system (SystemRegistersAgree.setNextPC m _)).bare imm rhs lhs (access0_of_mod2 ht)
  obtain ⟨m', hr, hb, ha⟩ := retire_branch m s h b 4 inst
    (decide ((s.reg lhs).toNat < (s.reg rhs).toNat)) (s.pc + imm.signExtend 64)
    (by by_cases hlt : (s.reg lhs).toNat < (s.reg rhs).toNat <;> simp [hlt] at hexec ⊢ <;> exact hexec)
  have hsys : SystemRegistersAgree m m' := by
    by_cases hlt : (s.reg lhs).toNat < (s.reg rhs).toNat
    · simp only [hlt, ite_true] at hexec
      exact retire_system h hexec (lookup_setNextPC _ _) hr
        ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))
    · simp only [hlt, ite_false] at hexec
      exact retire_system h hexec (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC m _)
  refine ⟨m', hr, hb, ?_, hsys⟩
  by_cases hlt : (s.reg lhs).toNat < (s.reg rhs).toNat <;>
    simpa [inst, cpuStep, Lantern.RISCV64.lantern_committee_cache_size.cpuStep, cpuAdvance, hlt] using ha
private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2 hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem scaled5 (i : BitVec 5) :
    ((i.append (0#3)).zeroExtend 12).signExtend 64 = (i.append (0#3)).zeroExtend 64 := by
  revert i
  decide

private theorem scaled6 (i : BitVec 6) :
    ((i.append (0#3)).zeroExtend 12).signExtend 64 = (i.append (0#3)).zeroExtend 64 := by
  revert i
  decide

theorem retireCLoad {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (i : BitVec 5) (src dst : BitVec 3)
    (win : RAMWindow (s.reg (compressedReg src) + (i.append (0#3)).zeroExtend 64) 8)
    (align : (s.reg (compressedReg src) + (i.append (0#3)).zeroExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg (compressedReg src) + (i.append (0#3)).zeroExtend 64) 8 = true) :
    Retired canRead m s 2 (cload i src dst) := by
  let imm := (i.append (0#3)).zeroExtend 12
  have hi : imm.signExtend 64 = (i.append (0#3)).zeroExtend 64 := scaled5 i
  obtain ⟨m', hr, hb, ha, hs⟩ := retire_load_8_expanded m s h b 2 (cload i src dst)
    (compressedReg src) (compressedReg dst) imm (by rwa [hi]) (by rwa [hi]) (by rwa [hi]) rfl
  exact ⟨m', hr, hb, by simpa only [cpuStep, hi] using ha, hs⟩

theorem retireCStore {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (i : BitVec 5) (base src : BitVec 3)
    (win : RAMWindow (s.reg (compressedReg base) + (i.append (0#3)).zeroExtend 64) 8)
    (align : (s.reg (compressedReg base) + (i.append (0#3)).zeroExtend 64).toNat % 8 = 0) :
    Retired canRead m s 2 (cstore i base src) := by
  let imm := (i.append (0#3)).zeroExtend 12
  have hi : imm.signExtend 64 = (i.append (0#3)).zeroExtend 64 := scaled5 i
  obtain ⟨m', hr, hb, ha, hs⟩ := retire_store_8_expanded m s h b 2 (cstore i base src)
    (compressedReg src) (compressedReg base) imm (by rwa [hi]) (by rwa [hi]) rfl
  exact ⟨m', hr, hb, by simpa only [cpuStep, hi] using ha, hs⟩

theorem retireCSave {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (i : BitVec 6) (src : Reg)
    (win : RAMWindow (s.reg 2#5 + (i.append (0#3)).zeroExtend 64) 8)
    (align : (s.reg 2#5 + (i.append (0#3)).zeroExtend 64).toNat % 8 = 0) :
    Retired canRead m s 2 (csave i src) := by
  let imm := (i.append (0#3)).zeroExtend 12
  have hi : imm.signExtend 64 = (i.append (0#3)).zeroExtend 64 := scaled6 i
  obtain ⟨m', hr, hb, ha, hs⟩ := retire_store_8_expanded m s h b 2 (csave i src)
    src 2#5 imm (by rwa [hi]) (by rwa [hi]) rfl
  exact ⟨m', hr, hb, by simpa only [cpuStep, hi] using ha, hs⟩

theorem retireCRestore {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (i : BitVec 6) (dst : Reg)
    (win : RAMWindow (s.reg 2#5 + (i.append (0#3)).zeroExtend 64) 8)
    (align : (s.reg 2#5 + (i.append (0#3)).zeroExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg 2#5 + (i.append (0#3)).zeroExtend 64) 8 = true) :
    Retired canRead m s 2 (crestore i dst) := by
  let imm := (i.append (0#3)).zeroExtend 12
  have hi : imm.signExtend 64 = (i.append (0#3)).zeroExtend 64 := scaled6 i
  obtain ⟨m', hr, hb, ha, hs⟩ := retire_load_8_expanded m s h b 2 (crestore i dst)
    2#5 dst imm (by rwa [hi]) (by rwa [hi]) (by rwa [hi]) rfl
  exact ⟨m', hr, hb, by simpa only [cpuStep, hi] using ha, hs⟩

theorem retireCJump {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (i : BitVec 11) (hpc : s.pc.toNat % 2 = 0) :
    Retired canRead m s 2 (cjump i) := by
  let imm := (i.append (0#1)).signExtend 21
  let exp := instruction.Make_instruction_J (.JAL (imm, .Regidx 0))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hi : imm.signExtend 64 = (i.append (0#1)).signExtend 64 := by clear next exp; revert i; decide
  have hm : (imm.signExtend 64).toNat % 2 = 0 := by clear next exp; revert i; decide
  have hy := run_JAL next s (h.regs.next _) (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 imm
    (cpuAdvance s 2).pc (lookup_setNextPC _ _) hm hpc
  have hexp : (executeSupported (cjump i)).run next = .ok (.ExecuteAs exp) next := rfl
  have hex : (executeSupported exp).run next = .ok (.Retire_Success ())
      (setNextPC next (s.pc + (i.append (0#1)).signExtend 64)) := by
    simpa only [exp, hi, show (∀ a v, writeGpr a 0 v = a) from fun _ _ => rfl] using hy
  obtain ⟨m', hr, hb, ha⟩ := retire_jump_expanded m s h b 2 (cjump i) exp _ hexp hex
  exact ⟨m', hr, hb, ha, retire_expanded_system h hexp hex (lookup_setNextPC _ _) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩

theorem retireRet {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (hal : (s.reg 1).toNat % 2 = 0) :
    Retired canRead m s 2 ret := by
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1, .Regidx 0))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexp : (executeSupported ret).run next = .ok (.ExecuteAs exp) next := rfl
  have hy := run_JALR_zero next s (h.regs.next _) (b.of_system (SystemRegistersAgree.setNextPC m _))
    1 0 (cpuAdvance s 2).pc (lookup_setNextPC _ _) hal
  have hex : (executeSupported exp).run next = .ok (.Retire_Success ()) (setNextPC next (s.reg 1)) := by
    simpa only [exp, show (∀ a v, writeGpr a 0 v = a) from fun _ _ => rfl] using hy
  obtain ⟨m', hr, hb, ha⟩ := retire_jump_expanded m s h b 2 ret exp _ hexp hex
  exact ⟨m', hr, hb, ha, retire_expanded_system h hexp hex (lookup_setNextPC _ _) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩

theorem retireCall {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (h : StateAgrees canRead m s) (b : ScalarBoard m) (imm : BitVec 12)
    (ht : (s.reg 1 + imm.signExtend 64).toNat % 2 = 0) :
    Retired canRead m s 4 (.Make_instruction_J (.JALR (imm, .Regidx 1, .Regidx 1))) := by
  let ins := instruction.Make_instruction_J (.JALR (imm, .Regidx 1, .Regidx 1))
  let link := (cpuAdvance s 4).pc
  let target := s.reg 1 + imm.signExtend 64
  let next := setNextPC m link
  let goto := setNextPC next target
  let written := writeGpr goto 1 link
  let f := setPC written target
  have hex := run_JALR_any next s (h.regs.next _)
    (b.of_system (SystemRegistersAgree.setNextPC m _)) imm 1 1 link (lookup_setNextPC _ _) ht
  have hnext : written.regs.get? .nextPC = some target := by
    dsimp only [written, goto]
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  have hf : (retireScalar 4 ins).run m = .ok true f := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [ins, next, link] at hex
    rw [hex]
    change (do tick_pc (); pure true).run written = .ok true f
    rw [run_bind, run_tick_pc written target hnext]
    rfl
  have hsys := (((SystemRegistersAgree.setNextPC m link).trans (SystemRegistersAgree.setNextPC next target)).trans
    (SystemRegistersAgree.writeGpr goto 1 link)).trans (SystemRegistersAgree.setPC written target)
  refine ⟨f, hf, b.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · have hag := (RegistersAgree.put ((h.regs.next link).next target) 1 link).setPC target
    have hm : Sail.BitVec.update target 0 0#1 = target := sail_update_even _ ht
    have he : cpuStep s ins = { cpuPut s 1 link with pc := target } := by
      change {cpuPut (cpuAdvance s 4) 1 link with pc := Sail.BitVec.update target 0 0#1} = _
      rw [hm]
      unfold cpuPut writeRegCpu cpuAdvance
      rfl
    rw [he]
    exact hag
  · change RAMAgrees canRead (cpuStep s ins).mem f
    have he : (cpuStep s ins).mem = s.mem := by
      change (cpuPut (cpuAdvance s 4) 1 link).mem = s.mem
      rw [cpuPut_mem, cpuAdvance_mem]
    rw [he]
    exact h.ram.of_mem_eq rfl

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
