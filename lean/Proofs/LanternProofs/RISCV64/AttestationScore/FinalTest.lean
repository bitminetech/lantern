import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockFinalTest (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s w}, (backend e m a).finalTest w s →
    ∃ t, (if w < cap then (backend e m a).publish w t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksFinalTest .riscv64) := by
  intro s w  hs
  let s260 := s.cpu
  let u260 := s.sail
  obtain ⟨h260,arg0,arg1,arg2,mem⟩ := hs

  by_cases ok : w < cap
  · simp only [ite_eq_left ok]
    have test : packed 0 w = 0 := by simp [packed,ok]
    obtain ⟨u264,s264,h264,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 16 0 (16) .BNE) (wide260 _) (decode260 _ _ h260.ready.board)
      (lantern_store_size.retireBne _ _ h260.ready.agree h260.ready.board 16 0 (16) (by decide) (h260.ready.even (by decide) (by decide))) 264 rfl (by
        change (if decide (s260.reg 16 ≠ s260.reg 0) then ({s260 with pc := s260.pc + (16 : Addr)} : CPU) else cpuAdvance s260 4) = _
        simp only [decide_eq_false (show ¬s260.reg 16 ≠ s260.reg 0 by rw [arg1,test,show s260.reg 0 = (0 : Addr) from rfl];decide),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s260.pc + 4#64 = e.base + addr 264 := advanceAt h260.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u264,s264⟩,⟨h264,
        ((k260 12).trans arg0),
        (((k260 17).trans arg2).trans (congrArg addr (Nat.mod_eq_of_lt ok))),
        (m260).trans mem⟩,
      p260⟩
  · simp only [ite_eq_right ok]
    have test : packed 0 w = 1 := by simp [packed,ok]
    obtain ⟨u276,s276,h276,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 16 0 (16) .BNE) (wide260 _) (decode260 _ _ h260.ready.board)
      (lantern_store_size.retireBne _ _ h260.ready.agree h260.ready.board 16 0 (16) (by decide) (h260.ready.even (by decide) (by decide))) 276 rfl (by
        change (if decide (s260.reg 16 ≠ s260.reg 0) then ({s260 with pc := s260.pc + (16 : Addr)} : CPU) else cpuAdvance s260 4) = _
        simp only [decide_eq_true (show s260.reg 16 ≠ s260.reg 0 by rw [arg1,test,show s260.reg 0 = (0 : Addr) from rfl];decide),ite_true,ite_false,Bool.false_eq_true]
        rw [h260.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u276,s276⟩,⟨h276,
        (m260).trans mem⟩,
      p260⟩

end Lantern.Proofs.RISCV64.AttestationScore
