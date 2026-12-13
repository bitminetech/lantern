import LanternProofs.RISCV64.lantern_seen_size.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize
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
    (rd rs : Reg) (v : BitVec 12) : Retired canRead m s 4 (imm rd rs v .ADDI) := by
  exact retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) v rs rd .ADDI)


theorem retireAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .ADD) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .ADD)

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

theorem retireBne (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BNE) := by
  let cond := decide (s.reg x ≠ s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem retireBltu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hp : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Retired canRead m s 4 (br x y imm .BLTU) := by
  let cond := decide ((s.reg x).toNat < (s.reg y).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)).bare imm y x hp
    by_cases hc : (s.reg x).toNat < (s.reg y).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg x).toNat < (s.reg y).toNat <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem retireStatus (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    ∀ imm ∈ ([0, 4] : List (BitVec 6)), Retired canRead m s 2 (cLi 10 imm) := by
  intro imm hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl
  · apply retireGprExpanded h b 2 _ (imm 10 0 0 .ADDI) 10 _
    · rfl
    · exact exec_ITYPE _ s (h.regs.next _) 0 0 10 .ADDI
  · apply retireGprExpanded h b 2 _ (imm 10 0 4 .ADDI) 10 _
    · rfl
    · exact exec_ITYPE _ s (h.regs.next _) 4 0 10 .ADDI

theorem evenMask (x : Addr) (hal : x.toNat % 2 = 0) : x &&& ~~~(1#64) = x := by
  have hz : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hal]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi0 : i = 0
  · subst i; simp [hz]
  · have he : (18446744073709551614#64)[i] = true := by revert hi hi0; revert i; decide
    simp [he]

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 2 returnInst := by
  let i : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported returnInst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs i) (setNextPC m (cpuAdvance s 2).pc) := by
    have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
    simp [executeSupported, executeScalar, i, zeros, hz]
  have bd := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (h.regs.next _) bd 1#5 0#5
      (cpuAdvance s 2).pc (lookup_setNextPC m _) hal
  obtain ⟨m', hm', hb', ha'⟩ :=
    retire_jump_expanded m s h b 2 returnInst i (s.reg 1) hexpand hexec
  have hexec' : (executeSupported i).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1)) := by
    simpa [writeGpr] using hexec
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

private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem retireLoad (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (imm : BitVec 12) (win : RAMWindow (s.reg 10 + imm.signExtend 64) 8)
    (hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0)
    (hr : canReadSpan canRead (s.reg 10 + imm.signExtend 64) 8 = true) :
    Retired canRead m s 4 (loadRoom rd imm) :=
  retire_load_8 m s h b 4 10 rd imm win hal hr

theorem retireStore (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (hal : (s.reg 11).toNat % 8 = 0) :
    Retired canRead m s 4 storeSize := by
  have hp : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := by
    change s.reg 11 + 0#64 = _
    simp
  exact retire_store_8 m s h b 4 30 11 0 (hp.symm ▸ win) (hp.symm ▸ hal)

theorem retireMultiply (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) (op : mul_op) : Retired canRead m s 4 (multiply rd rs1 rs2 op) :=
  retireGpr h b 4 _ rd _ (exec_MUL _ s (h.regs.next _) rs2 rs1 rd op)

theorem retireAndi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (v : BitVec 12) : Retired canRead m s 4 (imm rd rs v .ANDI) :=
  retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) v rs rd .ANDI)

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem retireCLi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (v : BitVec 6) : Retired canRead m s 2 (cLi rd v) := by
  apply retireGprExpanded h b 2 _ (imm rd 0 (v.signExtend 12) .ADDI) rd _
  · rfl
  · have hh := exec_ITYPE _ s (h.regs.next (cpuAdvance s 2).pc) (v.signExtend 12) 0 rd .ADDI
    have hz : s.reg 0 = 0#64 := rfl
    have hv : (v.signExtend 12).signExtend 64 = v.signExtend 64 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 12),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 64)]
    simpa only [hz, BitVec.zero_add, hv] using hh

theorem retireCAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (v : BitVec 6) : Retired canRead m s 2 (cAddi rd v) := by
  apply retireGprExpanded h b 2 _ (imm rd rd (v.signExtend 12) .ADDI) rd _
  · rfl
  · have hh := exec_ITYPE _ s (h.regs.next (cpuAdvance s 2).pc) (v.signExtend 12) rd rd .ADDI
    have hv : (v.signExtend 12).signExtend 64 = v.signExtend 64 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 12),
        BitVec.toInt_signExtend_of_le (by decide : 6 ≤ 64)]
    rw [hv] at hh
    exact hh

theorem retireCSll (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (v : BitVec 6) : Retired canRead m s 2 (cSll rd v) := by
  apply retireGprExpanded h b 2 _ (shift rd rd v .SLLI) rd _
  · rfl
  · exact exec_SHIFTIOP _ s (h.regs.next _) v rd rd .SLLI

theorem retireCAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) : Retired canRead m s 2 (cAdd rd rs) := by
  apply retireGprExpanded h b 2 _ (alu rd rd rs .ADD) rd _
  · simp [executeSupported, executeScalar, cAdd, alu]
  · exact exec_RTYPE _ s (h.regs.next _) rs rd rd .ADD

theorem retireCMv (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) : Retired canRead m s 2 (cMv rd rs) := by
  apply retireGprExpanded h b 2 _ (alu rd 0 rs .ADD) rd _
  · simp [executeSupported, executeScalar, cMv, alu, zreg, zero_extend, Sail.BitVec.zeroExtend]
  · have hh := exec_RTYPE _ s (h.regs.next (cpuAdvance s 2).pc) rs 0 rd .ADD
    have hz : s.reg 0 = 0#64 := rfl
    simpa only [hz, BitVec.zero_add] using hh

theorem retireJumpBack (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 2 jumpBack := by
  let i : instruction := .Make_instruction_J (.JAL ((-6 : BitVec 21), .Regidx 0))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported jumpBack).run next = .ok (.ExecuteAs i) next := by
    dsimp only [executeSupported, executeScalar]
    rfl
  have bd := b.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec := run_JAL next s (h.regs.next _) bd 0#5 (-6#21) (cpuAdvance s 2).pc
    (lookup_setNextPC m _) (by decide) hp
  have hs : (-6#21).signExtend 64 = -6#64 := by decide
  rw [hs] at hexec
  obtain ⟨m', hm', hb', ha'⟩ :=
    retire_jump_expanded m s h b 2 jumpBack i (s.pc + (-6#64)) hexpand hexec
  have hexec' : (executeSupported i).run next =
      .ok (.Retire_Success ()) (setNextPC next (s.pc + (-6#64))) := by
    simpa [i, writeGpr] using hexec
  have hcpu : cpuStep s jumpBack = { s with pc := s.pc + (-6#64) } := by
    change { s with pc := s.pc + (BitVec.ofNat 11 2045 ++ 0#1).signExtend 64 } = _
    rw [backEdge]
  exact ⟨m', hm', hb', hcpu.symm ▸ ha',
    retire_expanded_system h hexpand hexec' (lookup_setNextPC _ _) hm'
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩

end Lantern.Proofs.RISCV64.lantern_seen_size
