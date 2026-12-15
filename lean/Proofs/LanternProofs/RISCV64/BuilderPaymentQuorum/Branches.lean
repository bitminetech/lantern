import LanternProofs.RISCV64.BuilderPaymentQuorum.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum
theorem step_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 36) :
    ∃ m', stepScalar.run m = .ok (some iBnez) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBnez) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)

  have hread : readValue s.mem s.pc 2 = 0xe10d#16 := by
    rw [hPc,read16_linked s base k hi lo 36 (by decide) hCode]
    simp [linkedByte]
  let imm9 : BitVec 9 := (17#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 10#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBnez).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBnez, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 34#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by rw [himm_eq]; decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (if decide (s.reg 10#5 ≠ 0#64) then setNextPC next (s.pc + 34#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 10#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 10#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 iBnez exp (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 34#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 10#5 ≠ 0#64) = true then s.pc + 34#64 else pc' } = cpuStep s iBnez := by
    dsimp only [cpuStep,_root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep]; by_cases hc : s.reg 10#5 ≠ 0#64 <;> simp [hc, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xe10d#16 hread (by decide) iBnez (dec_bnez m hBoard) hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
