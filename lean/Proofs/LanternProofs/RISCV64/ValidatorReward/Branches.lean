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
variable {e d : Env} {u n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem retire_e931 (h : Active e l u s) (hm2 : s.pc.toNat % 2 = 0) :
    Retires e 2 ope931 u s := by
  let imm9 : BitVec 9 := (42#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported ope931).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ope931, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 84#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 84#64) else next) := by
    have he := run_BTYPE_BNE next s (h.view.regs.next pc')
      (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded u s h.view h.board 2 ope931 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 84#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 84#64 else pc' } = cpuStep s ope931 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 84#64 else pc'}
    simp
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

theorem retire_e521 (h : Active e l u s) (hm2 : s.pc.toNat % 2 = 0) :
    Retires e 2 ope521 u s := by
  let imm9 : BitVec 9 := (36#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported ope521).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ope521, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 72#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 72#64) else next) := by
    have he := run_BTYPE_BNE next s (h.view.regs.next pc')
      (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded u s h.view h.board 2 ope521 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 72#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 72#64 else pc' } = cpuStep s ope521 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 72#64 else pc'}
    simp
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

theorem retire_e921 (h : Active e l u s) (hm2 : s.pc.toNat % 2 = 0) :
    Retires e 2 ope921 u s := by
  let imm9 : BitVec 9 := (40#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported ope921).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ope921, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 80#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 80#64) else next) := by
    have he := run_BTYPE_BNE next s (h.view.regs.next pc')
      (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded u s h.view h.board 2 ope921 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 80#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 80#64 else pc' } = cpuStep s ope921 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 80#64 else pc'}
    simp
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

theorem retire_e131 (h : Active e l u s) (hm2 : s.pc.toNat % 2 = 0) :
    Retires e 2 ope131 u s := by
  let imm9 : BitVec 9 := (34#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported ope131).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [ope131, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 68#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 68#64) else next) := by
    have he := run_BTYPE_BNE next s (h.view.regs.next pc')
      (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded u s h.view h.board 2 ope131 exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 68#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 68#64 else pc' } = cpuStep s ope131 := by
    change _ = {s with pc := if s.reg 10#5 ≠ 0#64 then s.pc + 68#64 else pc'}
    simp
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

theorem retire_8082 (h : Active e l u s) (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    Retires e 2 op8082 u s := by
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC u pc'
  have hexp : (executeSupported op8082).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (h.view.regs.next pc')
    (h.board.of_system (SystemRegistersAgree.setNextPC u pc')) 1#5 0#5 pc' (lookup_setNextPC u pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded u s h.view h.board 2 op8082 exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s op8082 := by
    change _ = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
    rw [mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m',hret,hboard',hagree'⟩

end Lantern.Proofs.RISCV64.ValidatorReward
