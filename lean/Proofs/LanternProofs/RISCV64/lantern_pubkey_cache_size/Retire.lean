import LanternProofs.RISCV64.lantern_pubkey_cache_size.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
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

theorem retireLui (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (imm : BitVec 20) : Retired canRead m s 4 (lui rd imm) := by
  apply retireGpr h b 4 _ rd
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireSubSp (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 subSp := by
  apply retireGprExpanded h b 2 _ (addi 2 2 0xfe0) 2 _
  · rfl
  · exact exec_ITYPE _ s (h.regs.next _) 0xfe0 2 2 .ADDI

theorem retireAddSp (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 addSp := by
  apply retireGprExpanded h b 2 _ (addi 2 2 32) 2 _
  · rfl
  · exact exec_ITYPE _ s (h.regs.next _) 32 2 2 .ADDI

theorem retireShift (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) (a : BitVec 6) :
    Retired canRead m s 2 (cslli 6 a) := by
  let i : instruction := .Make_instruction_S (.SHIFTIOP (a, .Regidx 6#5, .Regidx 6#5, .SLLI))
  apply retireGprExpanded h b 2 _ i 6 _
  · rfl
  · exact exec_SHIFTIOP _ s (h.regs.next _) a 6 6 .SLLI

theorem retireAddFixed (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 addFixed := by
  let i : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .ADD))
  apply retireGprExpanded h b 2 _ i 5 _
  · rfl
  · exact exec_RTYPE _ s (h.regs.next _) 6 5 5 .ADD

theorem retireStatus (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    ∀ imm ∈ ([0, 4] : List (BitVec 6)), Retired canRead m s 2 (cStatus imm) := by
  intro imm hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl
  · apply retireGprExpanded h b 2 _ (addi 10 0 0) 10 _
    · rfl
    · exact exec_ITYPE _ s (h.regs.next _) 0 0 10 .ADDI
  · apply retireGprExpanded h b 2 _ (addi 10 0 4) 10 _
    · rfl
    · exact exec_ITYPE _ s (h.regs.next _) 4 0 10 .ADDI

theorem retireBranch (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : Sail.BitVec.access (s.pc + 34#64) 0 = 0#1) : Retired canRead m s 4 branch := by
  let target := s.pc + BitVec.signExtend 64 (34 : BitVec 13)
  have exe := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
    (b.of_system (SystemRegistersAgree.setNextPC m _)).bare 0x22 5 6 (show Sail.BitVec.access target 0 = 0#1 from hal)
  obtain ⟨m', hr, hb, ha⟩ :=
    retire_branch m s h b 4 branch (decide ((s.reg 6).toNat < (s.reg 5).toNat)) target (by
      by_cases hc : (s.reg 6).toNat < (s.reg 5).toNat <;> simpa only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, target] using exe)
  have hsys : SystemRegistersAgree m m' := by
    by_cases hc : (s.reg 6).toNat < (s.reg 5).toNat
    · simp only [hc, ite_true] at exe
      exact retire_system h exe (lookup_setNextPC _ _) hr
        ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))
    · simp only [hc, ite_false] at exe
      exact retire_system h exe (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC m _)
  refine ⟨m', hr, hb, ?_, hsys⟩
  by_cases hc : (s.reg 6).toNat < (s.reg 5).toNat <;>
    simpa only [cpuStep, hc, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false, cpuAdvance, target] using ha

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
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧
      SystemRegistersAgree m m' := by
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
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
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

private theorem mul_152_eq (x : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x 152#64 .Low =
      BitVec.ofNat 64 ((x.toNat * 152) % 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h152 : (152#64 : BitVec 64).toInt = 152 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  rw [h152]
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_setWidth]
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [hexp129, hexp128, hexp64]
  have hnonneg : 0 ≤ x.toInt * 152 % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have hmod_nat : (x.toInt * 152 % (2 ^ 129 : Int)).toNat % 2 ^ 128 % 2 ^ 64 % 2 ^ 64 =
      (x.toNat * 152) % 2 ^ 64 := by
    have hint_eq : x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hlt_pow : x.toNat * 152 < 2 ^ 128 := by omega
    have hmod_int : x.toInt * 152 % (2 ^ 129 : Int) % (2 ^ 128 : Int) % (2 ^ 64 : Int) =
        (((x.toNat * 152) % 2 ^ 64 : Nat) : Int) := by
      rw [hint_eq]
      by_cases hlt : x.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]
        have hpos : 0 ≤ (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 152 := by omega
        have hlt2 : (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 152 < 2 ^ 129 := by omega
        have h1 : (((x.toNat : Int) - 2 ^ 64) * 152) % (2 ^ 129 : Int) =
            (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 152 := by omega
        rw [h1]
        omega
    have htoNat_eq : ∀ (a : Int) (b : Nat), 0 ≤ a → a % (2 ^ 128 : Int) % (2 ^ 64 : Int) = (b : Int) →
        a.toNat % 2 ^ 128 % 2 ^ 64 = b := by
      intro a b ha hab; omega
    have hmod64 : ((x.toNat * 152) % 2 ^ 64) % 2 ^ 64 = (x.toNat * 152) % 2 ^ 64 := Nat.mod_mod _ _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
    exact htoNat_eq _ _ hnonneg hmod_int
  simpa using hmod_nat

theorem retireMultiply (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hv : s.reg 6 = 152#64) : Retired canRead m s 4 multiply := by
  apply retireGpr h b 4 multiply 5
  have hex := exec_MUL (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _) 6 5 5 mulOp
  rw [hv] at hex
  have hmult : mult_to_bits_half (l := 64) .Signed .Signed (s.reg 5) 152#64 .Low = s.reg 5 * 152#64 := by
    rw [mul_152_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul]
    rfl
  rw [show mulOp.signed_rs1 = .Signed from rfl, show mulOp.signed_rs2 = .Signed from rfl,
    show mulOp.result_part = .Low from rfl, hmult] at hex
  simpa only [hv] using hex

theorem retireSave (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 2 + 16#64) 8) (hal : (s.reg 2 + 16#64).toNat % 8 = 0) :
    Retired canRead m s 2 saveRa :=
  retire_store_8_expanded m s h b 2 saveRa 1 2 16 win hal rfl

theorem retireRestore (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 2 + 16#64) 8) (hal : (s.reg 2 + 16#64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 2 + 16#64) 8 = true) :
    Retired canRead m s 2 restoreRa :=
  retire_load_8_expanded m s h b 2 restoreRa 2 1 16 win hal hspan rfl

theorem retireWrite (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (hal : (s.reg 11).toNat % 8 = 0) : Retired canRead m s 4 storeSize := by
  have noff : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have win' : RAMWindow (s.reg 11 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [noff, BitVec.add_zero] using win
  have hal' : (s.reg 11 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa only [noff, BitVec.add_zero] using hal
  obtain ⟨m', hret, hb, ha⟩ := retire_store_8 m s h b 5 11 0 win' hal'
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := b.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := h.regs.next pc
  have ramNext := h.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, _⟩ :=
    execute_STORE8_RAM next s 5 11 0 boardNext regsNext ramNext win' hal'
  refine ⟨m', hret, hb, ha, retire_system (target := pc) h hexec ?_ hret ?_⟩
  · rw [hregs]
    exact lookup_setNextPC _ _
  · intro r hr
    exact (congrArg (fun regs => regs.get? r) hregs).trans (SystemRegistersAgree.setNextPC m pc r hr)

theorem retireCount (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (win : RAMWindow (s.reg 10) 8) (hal : (s.reg 10).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 10) 8 = true) : Retired canRead m s 4 loadCount := by
  apply retireGpr h b 4 loadCount 5
  have noff : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  let pc := (cpuAdvance s 4).pc
  have win' : RAMWindow (s.reg 10 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [noff, BitVec.add_zero] using win
  exact execute_LOAD8_RAM (setNextPC m pc) s 10 5 0 (b.of_system (SystemRegistersAgree.setNextPC m pc))
    (h.regs.next pc) (h.ram.of_mem_eq rfl) win' (by change (s.reg 10 + 0#64).toNat % 8 = 0; rwa [BitVec.add_zero])
    (by change canReadSpan canRead (s.reg 10 + 0#64) 8 = true; rwa [BitVec.add_zero])

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_size
