import LanternProofs.RISCV64.BalanceChurn.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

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

open Lantern.Reference.BalanceChurn
theorem step_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some iBnez) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBnez) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)

  have hread : readValue s.mem s.pc 2 = 0xe905#16 := by
    rw [hPc,read16_linked s base k hi lo 20 (by decide) hCode]
    simp [linkedByte]
  let imm9 : BitVec 9 := (24#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBnez).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBnez, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 48#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 48#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 iBnez exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 48#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 48#64 else pc' } = cpuStep s iBnez := by
    dsimp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep]; by_cases hc : s.reg 10#5 ≠ 0#64 <;> simp [hc, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xe905#16 hread (by decide) iBnez (dec_bnez m hBoard) hret, hboard', hagree'⟩

theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 14)) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x00536363#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 14) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 14) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide

  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have he := exec_BLTU next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')).bare 6#13 5#5 6#5 (by
      apply access0_of_mod2_local
      rw [show (6#13 : BitVec 13).signExtend 64 = 6#64 from rfl]
      bv_omega)
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC next (s.pc + 6#64) else next) := by
    simp only [decide_eq_true_eq]; exact he
  obtain ⟨m',hret,hb',ha'⟩ :=
    retire_branch m s hAgree hBoard 4 iBltu (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat))
      (s.pc + 6#64) hexec
  simp only [decide_eq_true_eq] at ha'
  exact ⟨m',stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x00536363#32 hw32 hnrvc iBltu (dec_bltu m hBoard) hret,hb',ha'⟩

end Lantern.Proofs.RISCV64.BalanceChurn
