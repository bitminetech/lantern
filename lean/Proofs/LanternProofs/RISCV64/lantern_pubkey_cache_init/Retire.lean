import LanternProofs.RISCV64.lantern_pubkey_cache_init.Execution
import LanternProofs.RISCV64.lantern_pubkey_cache_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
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


theorem retireShift (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd : Reg) (shift : BitVec 6) : Retired canRead m s 4 (slli rd shift) := by
  exact retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) shift rd rd .SLLI)

theorem retireAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (add rd rs1 rs2) := by
  exact retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .ADD)

private theorem retireBranch (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (view : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch m s h b 4 i cond target hexec
  have hsys : SystemRegistersAgree m m' := by
    cases cond
    · simp only [Bool.false_eq_true, ite_false] at hexec
      exact retire_system h hexec (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC m _)
    · simp only [ite_true] at hexec
      exact retire_system h hexec (lookup_setNextPC _ _) hr
        ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))
  exact ⟨m', hr, hb, view.symm ▸ ha, hsys⟩

theorem retireBltu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rs1 rs2 : Reg) (imm : BitVec 13)
    (hal : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Retired canRead m s 4 (branch rs1 rs2 imm .BLTU) := by
  have exec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
    (b.of_system (SystemRegistersAgree.setNextPC m _)).bare imm rs2 rs1 hal
  apply retireBranch m s h b _ (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64)
  · by_cases hh : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simpa [hh] using exec
  · by_cases hh : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [cpuStep, hh, cpuAdvance]

private theorem execEquality (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (b : BareMachine m) (rs1 rs2 : Reg) (imm : BitVec 13) (nonzero : Bool)
    (hal : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    let op := if nonzero then bop.BNE else bop.BEQ
    let taken := (s.reg rs1 == s.reg rs2) != nonzero
    (executeSupported (branch rs1 rs2 imm op)).run m =
      .ok (.Retire_Success ()) (if taken then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  dsimp only
  cases nonzero <;> by_cases heq : s.reg rs1 = s.reg rs2 <;>
    simp [executeSupported, executeScalar, execute_BTYPE, run_readGpr m s h,
      run_readRegister m h.pc, sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ b hal, RETIRE_SUCCESS, heq]

theorem retireEquality (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rs1 rs2 : Reg) (imm : BitVec 13) (nonzero : Bool)
    (hal : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    Retired canRead m s 4 (branch rs1 rs2 imm (if nonzero then bop.BNE else bop.BEQ)) := by
  apply retireBranch m s h b _ ((s.reg rs1 == s.reg rs2) != nonzero) (s.pc + imm.signExtend 64)
  · exact execEquality (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)).bare rs1 rs2 imm nonzero hal
  · cases nonzero <;> by_cases hh : s.reg rs1 = s.reg rs2 <;> simp [cpuStep, hh, cpuAdvance]

theorem retireReturn (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 4 returnInst := by
  have en := (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have ex := run_JALR_zero (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
    (b.of_system en) 1#5 0#5 (cpuAdvance s 4).pc (lookup_setNextPC m _) hal
  have hx : (executeSupported returnInst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg 1)) := by
    simpa [returnInst, writeGpr] using ex
  apply retireBranch m s h b _ true (s.reg 1)
  · exact hx
  · change { s with pc := s.reg 1 &&& ~~~(1#64) } = { s with pc := s.reg 1 }
    rw [lantern_pubkey_cache_size.evenMask _ hal]

theorem retireLoad {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    Retired canRead m s 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))) := by
  let a := s.reg base + imm.signExtend 64
  let v := read64Mem s.mem a
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s 4) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · change RegistersAgree m' (cpuPut (cpuAdvance s 4) dst v)
    rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · change RAMAgrees canRead (cpuPut (cpuAdvance s 4) dst v).mem m'
    rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retireStore {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retired canRead m s 4 (write64 src base imm) := by
  let a := s.reg base + imm.signExtend 64
  let v := s.reg src
  let pc := (cpuAdvance s 4).pc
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
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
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
  apply retireGpr h b 4 multiply 7
  have hex := exec_MUL (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _) 6 5 7 mulOp
  rw [hv] at hex
  have hmult : mult_to_bits_half (l := 64) .Signed .Signed (s.reg 5) 152#64 .Low = s.reg 5 * 152#64 := by
    rw [mul_152_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul]
    rfl
  rw [show mulOp.signed_rs1 = .Signed from rfl, show mulOp.signed_rs2 = .Signed from rfl,
    show mulOp.result_part = .Low from rfl, hmult] at hex
  simpa only [hv] using hex

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
