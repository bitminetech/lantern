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

theorem blockMore (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → (backend e m a).scanning p (n::ns).length left s →
    ∃ t, (backend e m a).probe p (n::ns).length left t ∧ (backend e m a).segment s t (scanTest .riscv64) := by
  intro s p n ns left w hs
  let s240 := s.cpu
  let u240 := s.sail
  obtain ⟨h240,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u244,s244,h244,p240,k240,m240⟩ := jumpStep h240 (by decide) (by decide) (br 12 0 28 .BEQ) (tailWide (by decide) (by decide)) (decode240 _ _ h240.ready.board)
    (ProduceInSlashing.retireBeq _ _ h240.ready.agree h240.ready.board 12 0 (28) (by decide) (h240.ready.even (by decide) (by decide))) 244 rfl (by
      change (if decide (s240.reg 12 = s240.reg 0) then ({s240 with pc := s240.pc + (28 : Addr)} : CPU) else cpuAdvance s240 4) = _
      simp only [decide_eq_false (show ¬s240.reg 12 = s240.reg 0 by rw [show s240.reg 0 = (0 : Addr) from rfl];exact by rw [arg3];exact notZero (by simp) (w.len he)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s240.pc + 4#64 = e.base + addr 244 := advanceAt h240.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  exact ⟨⟨u244,s244⟩,⟨h244,
      ((k240 14).trans arg0),
      ((k240 5).trans arg1),
      ((k240 11).trans arg2),
      ((k240 12).trans arg3),
      ((k240 29).trans arg4),
      (m240).trans mem⟩,
    p240⟩

end Lantern.Proofs.RISCV64.SlotsRoom
