import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockPhase (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).phase s →
    ∃ t, (if a.fork = .phase0 then (backend e m a).attStart t else (backend e m a).previousFlags t) ∧ (backend e m a).segment s t (ticksPhase a .riscv64) := by
  intro s hl hs
  let s176 := s.cpu
  let u176 := s.sail
  obtain ⟨h176,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := loadInput ha he h176 (by decide) (by decide) 6 15 40 (by decide) (tailWide (by decide) (by decide)) (decode176 _ _ h176.ready.board)
    (he.tableWord 40 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  by_cases ok : a.fork = .phase0
  · simp only [ite_eq_left ok]
    obtain ⟨u724,s724,h724,p180,k180,m180⟩ := jumpStep h180 (by decide) (by decide) (br 6 0 544 .BEQ) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
      (ProduceInSlashing.retireBeq _ _ h180.ready.agree h180.ready.board 6 0 (544) (by decide) (h180.ready.even (by decide) (by decide))) 724 rfl (by
        change (if decide (s180.reg 6 = s180.reg 0) then ({s180 with pc := s180.pc + (544 : Addr)} : CPU) else cpuAdvance s180 4) = _
        simp only [decide_eq_true (show s180.reg 6 = s180.reg 0 by rw [show s180.reg 0 = (0 : Addr) from rfl];exact by rw [v176,(zero40 a hl).mpr ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h180.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u724,s724⟩,⟨h724,
        ((k180 10).trans ((k176 10 (by decide)).trans arg0)),
        ((k180 11).trans ((k176 11 (by decide)).trans arg1)),
        ((k180 15).trans ((k176 15 (by decide)).trans arg2)),
        ((m180.trans m176)).trans mem⟩,
      (p176.join p180)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u184,s184,h184,p180,k180,m180⟩ := jumpStep h180 (by decide) (by decide) (br 6 0 544 .BEQ) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
      (ProduceInSlashing.retireBeq _ _ h180.ready.agree h180.ready.board 6 0 (544) (by decide) (h180.ready.even (by decide) (by decide))) 184 rfl (by
        change (if decide (s180.reg 6 = s180.reg 0) then ({s180 with pc := s180.pc + (544 : Addr)} : CPU) else cpuAdvance s180 4) = _
        simp only [decide_eq_false (show ¬s180.reg 6 = s180.reg 0 by rw [show s180.reg 0 = (0 : Addr) from rfl];exact by rw [v176];exact notZero (Nat.pos_of_ne_zero (fun eq => ok ((zero40 a hl).mp eq))) (show a.field 40 < cap by rw [← he.layout 40 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s180.pc + 4#64 = e.base + addr 184 := advanceAt h180.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u184,s184⟩,⟨h184,
        ((k180 10).trans ((k176 10 (by decide)).trans arg0)),
        ((k180 11).trans ((k176 11 (by decide)).trans arg1)),
        ((k180 15).trans ((k176 15 (by decide)).trans arg2)),
        ((k180 5).trans ((k176 5 (by decide)).trans arg3)),
        ((m180.trans m176)).trans mem⟩,
      (p176.join p180)⟩

end Lantern.Proofs.RISCV64.BlockRoom
