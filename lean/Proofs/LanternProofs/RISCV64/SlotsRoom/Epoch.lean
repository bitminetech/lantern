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

theorem blockEpoch (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, (backend e m a).epochAt h s →
    ∃ t, (if a.epochs = 0 then (backend e m a).publishAt t else (backend e m a).pendingAt h t) ∧ (backend e m a).segment s t (epochTest .riscv64) := by
  intro s h hs
  let s204 := s.cpu
  let u204 := s.sail
  obtain ⟨h204,arg0,arg1,arg2,arg3,mem⟩ := hs

  by_cases ok : a.epochs = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u268,s268,h268,p204,k204,m204⟩ := jumpStep h204 (by decide) (by decide) (br 5 0 64 .BEQ) (tailWide (by decide) (by decide)) (decode204 _ _ h204.ready.board)
      (ProduceInSlashing.retireBeq _ _ h204.ready.agree h204.ready.board 5 0 (64) (by decide) (h204.ready.even (by decide) (by decide))) 268 rfl (by
        change (if decide (s204.reg 5 = s204.reg 0) then ({s204 with pc := s204.pc + (64 : Addr)} : CPU) else cpuAdvance s204 4) = _
        simp only [decide_eq_true (show s204.reg 5 = s204.reg 0 by rw [show s204.reg 0 = (0 : Addr) from rfl];exact by rw [arg2,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h204.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u268,s268⟩,⟨h268,
        ((k204 14).trans arg3),
        ((k204 5).trans arg2),
        (m204).trans mem⟩,
      p204⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u208,s208,h208,p204,k204,m204⟩ := jumpStep h204 (by decide) (by decide) (br 5 0 64 .BEQ) (tailWide (by decide) (by decide)) (decode204 _ _ h204.ready.board)
      (ProduceInSlashing.retireBeq _ _ h204.ready.agree h204.ready.board 5 0 (64) (by decide) (h204.ready.even (by decide) (by decide))) 208 rfl (by
        change (if decide (s204.reg 5 = s204.reg 0) then ({s204 with pc := s204.pc + (64 : Addr)} : CPU) else cpuAdvance s204 4) = _
        simp only [decide_eq_false (show ¬s204.reg 5 = s204.reg 0 by rw [show s204.reg 0 = (0 : Addr) from rfl];exact by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) (he.epochsLt)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s204.pc + 4#64 = e.base + addr 208 := advanceAt h204.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u208,s208⟩,⟨h208,
        ((k204 10).trans arg0),
        ((k204 15).trans arg1),
        ((k204 5).trans arg2),
        ((k204 14).trans arg3),
        (m204).trans mem⟩,
      p204⟩

end Lantern.Proofs.RISCV64.SlotsRoom
