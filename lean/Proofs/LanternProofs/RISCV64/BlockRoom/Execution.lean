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

theorem blockExecution (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).execution s →
    ∃ t, (if a.execution then (backend e m a).deposits t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksExecution a .riscv64) := by
  intro s  hs
  let s312 := s.cpu
  let u312 := s.sail
  obtain ⟨h312,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u316,s316,h316,p312,v312,k312,m312⟩ := loadInput ha he h312 (by decide) (by decide) 12 15 56 (by decide) (tailWide (by decide) (by decide)) (decode312 _ _ h312.ready.board)
    (he.tableWord 56 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 56) (a.field 56) (he.layout 56 (by decide) (by decide))
  by_cases ok : a.execution
  · simp only [ite_eq_left ok]
    obtain ⟨u320,s320,h320,p316,k316,m316⟩ := jumpStep h316 (by decide) (by decide) (br 12 0 540 .BEQ) (tailWide (by decide) (by decide)) (decode316 _ _ h316.ready.board)
      (ProduceInSlashing.retireBeq _ _ h316.ready.agree h316.ready.board 12 0 (540) (by decide) (h316.ready.even (by decide) (by decide))) 320 rfl (by
        change (if decide (s316.reg 12 = s316.reg 0) then ({s316 with pc := s316.pc + (540 : Addr)} : CPU) else cpuAdvance s316 4) = _
        simp only [decide_eq_false (show ¬s316.reg 12 = s316.reg 0 by rw [show s316.reg 0 = (0 : Addr) from rfl];exact by rw [v312];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero56 a).mp eq ok)) (show a.field 56 < cap by rw [← he.layout 56 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s316.pc + 4#64 = e.base + addr 320 := advanceAt h316.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u320,s320⟩,⟨h320,
        ((k316 10).trans ((k312 10 (by decide)).trans arg0)),
        ((k316 11).trans ((k312 11 (by decide)).trans arg1)),
        ((k316 15).trans ((k312 15 (by decide)).trans arg2)),
        ((k316 5).trans ((k312 5 (by decide)).trans arg3)),
        ((k316 12).trans v312),
        ((m316.trans m312)).trans mem⟩,
      (p312.join p316)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u856,s856,h856,p316,k316,m316⟩ := jumpStep h316 (by decide) (by decide) (br 12 0 540 .BEQ) (tailWide (by decide) (by decide)) (decode316 _ _ h316.ready.board)
      (ProduceInSlashing.retireBeq _ _ h316.ready.agree h316.ready.board 12 0 (540) (by decide) (h316.ready.even (by decide) (by decide))) 856 rfl (by
        change (if decide (s316.reg 12 = s316.reg 0) then ({s316 with pc := s316.pc + (540 : Addr)} : CPU) else cpuAdvance s316 4) = _
        simp only [decide_eq_true (show s316.reg 12 = s316.reg 0 by rw [show s316.reg 0 = (0 : Addr) from rfl];exact by rw [v312,(zero56 a).mpr ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h316.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u856,s856⟩,⟨h856,
        ((m316.trans m312)).trans mem⟩,
      (p312.join p316)⟩

end Lantern.Proofs.RISCV64.BlockRoom
