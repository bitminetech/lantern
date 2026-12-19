import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockPrior (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).pendingAt h s →
    ∃ t, (if a.prev = 0 then (backend e m a).publishAt t else (backend e m a).pending t) ∧ (backend e m a).segment s t (pendingTest a h .riscv64) := by
  intro s h cur hs
  let s208 := s.cpu
  let u208 := s.sail
  obtain ⟨h208,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u212,s212,h212,p208,v208,k208,m208⟩ := loadInput ha he h208 (by decide) (by decide) 7 15 40 (by decide) (tailWide (by decide) (by decide)) (decode208 _ _ h208.ready.board)
    (cur.endWord he (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 40) (a.prev) (cur.trailer.previousEq)
  by_cases ok : a.prev = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u268,s268,h268,p212,k212,m212⟩ := jumpStep h212 (by decide) (by decide) (br 7 0 56 .BEQ) (tailWide (by decide) (by decide)) (decode212 _ _ h212.ready.board)
      (ProduceInSlashing.retireBeq _ _ h212.ready.agree h212.ready.board 7 0 (56) (by decide) (h212.ready.even (by decide) (by decide))) 268 rfl (by
        change (if decide (s212.reg 7 = s212.reg 0) then ({s212 with pc := s212.pc + (56 : Addr)} : CPU) else cpuAdvance s212 4) = _
        simp only [decide_eq_true (show s212.reg 7 = s212.reg 0 by rw [show s212.reg 0 = (0 : Addr) from rfl];exact by rw [v208,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h212.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u268,s268⟩,⟨h268,
        ((k212 14).trans ((k208 14 (by decide)).trans arg3)),
        ((k212 5).trans ((k208 5 (by decide)).trans arg2)),
        ((m212.trans m208)).trans mem⟩,
      (p208.join p212)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u216,s216,h216,p212,k212,m212⟩ := jumpStep h212 (by decide) (by decide) (br 7 0 56 .BEQ) (tailWide (by decide) (by decide)) (decode212 _ _ h212.ready.board)
      (ProduceInSlashing.retireBeq _ _ h212.ready.agree h212.ready.board 7 0 (56) (by decide) (h212.ready.even (by decide) (by decide))) 216 rfl (by
        change (if decide (s212.reg 7 = s212.reg 0) then ({s212 with pc := s212.pc + (56 : Addr)} : CPU) else cpuAdvance s212 4) = _
        simp only [decide_eq_false (show ¬s212.reg 7 = s212.reg 0 by rw [show s212.reg 0 = (0 : Addr) from rfl];exact by rw [v208];exact notZero (Nat.pos_of_ne_zero ok) (cur.trailer.previousEq ▸ SaturatingSub.u64At_lt m _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s212.pc + 4#64 = e.base + addr 216 := advanceAt h212.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u216,s216⟩,⟨h216,
        ((k212 10).trans ((k208 10 (by decide)).trans arg0)),
        ((k212 7).trans v208),
        ((k212 5).trans ((k208 5 (by decide)).trans arg2)),
        ((k212 14).trans ((k208 14 (by decide)).trans arg3)),
        ((m212.trans m208)).trans mem⟩,
      (p208.join p212)⟩

end Lantern.Proofs.RISCV64.SlotsRoom
