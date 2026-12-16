import LanternProofs.RISCV64.ValidatorReward.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

theorem retire_000808b7 (h : Active e l u s) :
    Retires e 4 op000808b7 u s := by
  exact retire_gpr u s h.view h.board 4 op000808b7 17#5 _ (exec_UTYPE_LUI _ 128#20 17#5)

theorem retire_3b9ad337 (h : Active e l u s) :
    Retires e 4 op3b9ad337 u s := by
  exact retire_gpr u s h.view h.board 4 op3b9ad337 6#5 _ (exec_UTYPE_LUI _ 0x3b9ad#20 6#5)

theorem retire_6885 (h : Active e l u s) :
    Retires e 2 op6885 u s := by
  exact retire_gpr_expanded u s h.view h.board 2 op6885 _ 17#5 _ rfl (exec_UTYPE_LUI _ 1#20 17#5)

theorem retire_13088893 (h : Active e l u s) :
    Retires e 4 op13088893 u s := by
  have he := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 304#12 17#5 17#5 .ADDI
  dsimp only at he
  exact retire_gpr u s h.view h.board 4 op13088893 17#5 _ he

theorem retire_12888893 (h : Active e l u s) :
    Retires e 4 op12888893 u s := by
  have he := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 296#12 17#5 17#5 .ADDI
  dsimp only at he
  exact retire_gpr u s h.view h.board 4 op12888893 17#5 _ he

theorem retire_04000313 (h : Active e l u s) :
    Retires e 4 op04000313 u s := by
  have he := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 64#12 0#5 6#5 .ADDI
  dsimp only at he
  exact retire_gpr u s h.view h.board 4 op04000313 6#5 _ he

theorem retire_a0030313 (h : Active e l u s) :
    Retires e 4 opa0030313 u s := by
  have he := exec_ITYPE (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 2560#12 6#5 6#5 .ADDI
  dsimp only at he
  exact retire_gpr u s h.view h.board 4 opa0030313 6#5 _ he

theorem retire_026282b3 (h : Active e l u s) :
    Retires e 4 op026282b3 u s := by
  have he := exec_MUL_run (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 6#5 5#5 5#5
    {result_part := .Low,signed_rs1 := .Signed,signed_rs2 := .Signed}
  exact retire_gpr u s h.view h.board 4 op026282b3 5#5 _ he

theorem retire_027282b3 (h : Active e l u s) :
    Retires e 4 op027282b3 u s := by
  have he := exec_MUL_run (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 7#5 5#5 5#5
    {result_part := .Low,signed_rs1 := .Signed,signed_rs2 := .Signed}
  exact retire_gpr u s h.view h.board 4 op027282b3 5#5 _ he

theorem retire_0262d2b3 (h : Active e l u s) (nz : s.reg 6#5 ≠ 0#64) :
    Retires e 4 op0262d2b3 u s := by
  have he := exec_DIVU (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 6#5 5#5 5#5 nz
  have eq : cpuStep s op0262d2b3 = cpuPut (cpuAdvance s 4) 5#5
      (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := by
    change cpuPut (cpuAdvance s 4) 5#5 (if s.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else
      BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) = _
    rw [ite_eq_right nz]
  unfold Retires;rw [eq]
  exact retire_gpr u s h.view h.board 4 op0262d2b3 5#5 _ he

theorem retire_059e (h : Active e l u s) :
    Retires e 2 op059e u s := by
  have he := exec_SHIFTIOP (setNextPC u (cpuAdvance s 2).pc) s (h.view.regs.next _) 7#6 11#5 11#5 .SLLI
  exact retire_gpr_expanded u s h.view h.board 2 op059e _ 11#5 _ rfl he

theorem retire_0022d293 (h : Active e l u s) :
    Retires e 4 op0022d293 u s := by
  have he := exec_SHIFTIOP (setNextPC u (cpuAdvance s 4).pc) s (h.view.regs.next _) 2#6 5#5 5#5 .SRLI
  exact retire_gpr u s h.view h.board 4 op0022d293 5#5 _ he

end Lantern.Proofs.RISCV64.ValidatorReward
