import LanternProofs.BoostApplies.Backend
import LanternProofs.RISCV64.BoostApplies.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockThresholdTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).thresholdTest w s →
    ∃ t, (if w < threshold m a then (backend e m a).weak t else (backend e m a).allow t) ∧ (backend e m a).segment s t (ticksThresholdTest a .riscv64) := by
  intro s w hw hs
  let s68 := s.cpu
  let u68 := s.sail
  obtain ⟨h68,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u72,s72,h72,p68,v68,k68,m68⟩ := loadInput ha he h68 (by decide) (by decide) 17 12 0 (by decide) (wide68 _) (decode68 _ _ h68.ready.board)
    (show Grant a false a.scores from he.scoreWord (Or.inl rfl)) (by rw [arg2];exact BitVec.add_zero _) (threshold m a) (rfl)
  have hx : w < cap := hw
  have hy : threshold m a < cap := SeenSize.u64At_lt ..
  by_cases ok : w < threshold m a
  · simp only [ite_eq_left ok]
    obtain ⟨u76,s76,h76,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 14 17 72 .BGEU) (wide72 _) (decode72 _ _ h72.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h72.ready.agree h72.ready.board 14 17 (72) (by decide) (h72.ready.even (by decide) (by decide))) 76 rfl (by
        change (if decide ((s72.reg 17).toNat ≤ (s72.reg 14).toNat) then ({s72 with pc := s72.pc + (72 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_false (show ¬(s72.reg 17).toNat ≤ (s72.reg 14).toNat by rw [((k68 14 (by decide)).trans arg4),v68,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s72.pc + 4#64 = e.base + addr 76 := advanceAt h72.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u76,s76⟩,⟨h76,
        ((k72 10).trans ((k68 10 (by decide)).trans arg0)),
        ((k72 11).trans ((k68 11 (by decide)).trans arg1)),
        ((k72 13).trans ((k68 13 (by decide)).trans arg3)),
        ((m72.trans m68)).trans mem⟩,
      (p68.join p72)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u144,s144,h144,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 14 17 72 .BGEU) (wide72 _) (decode72 _ _ h72.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h72.ready.agree h72.ready.board 14 17 (72) (by decide) (h72.ready.even (by decide) (by decide))) 144 rfl (by
        change (if decide ((s72.reg 17).toNat ≤ (s72.reg 14).toNat) then ({s72 with pc := s72.pc + (72 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_true (show (s72.reg 17).toNat ≤ (s72.reg 14).toNat by rw [((k68 14 (by decide)).trans arg4),v68,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h72.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u144,s144⟩,⟨h144,
        ((k72 13).trans ((k68 13 (by decide)).trans arg3)),
        ((m72.trans m68)).trans mem⟩,
      (p68.join p72)⟩

end Lantern.Proofs.RISCV64.BoostApplies
