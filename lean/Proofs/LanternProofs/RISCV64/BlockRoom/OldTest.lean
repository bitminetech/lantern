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

theorem blockOldTest (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).oldTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).oldEnough left t else (backend e m a).oldItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksOldTest .riscv64) := by
  intro s n p left hl hs
  let s772 := s.cpu
  let u772 := s.sail
  obtain ⟨h772,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u796,s796,h796,p772,k772,m772⟩ := jumpStep h772 (by decide) (by decide) (br 29 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode772 _ _ h772.ready.board)
      (ProduceInSlashing.retireBeq _ _ h772.ready.agree h772.ready.board 29 0 (24) (by decide) (h772.ready.even (by decide) (by decide))) 796 rfl (by
        change (if decide (s772.reg 29 = s772.reg 0) then ({s772 with pc := s772.pc + (24 : Addr)} : CPU) else cpuAdvance s772 4) = _
        simp only [decide_eq_true (show s772.reg 29 = s772.reg 0 by rw [show s772.reg 0 = (0 : Addr) from rfl];exact by rw [arg4,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h772.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u796,s796⟩,⟨h796,
        ((k772 10).trans arg0),
        ((k772 15).trans arg1),
        ((k772 5).trans arg2),
        ((k772 7).trans arg5),
        (m772).trans mem⟩,
      p772⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u776,s776,h776,p772,k772,m772⟩ := jumpStep h772 (by decide) (by decide) (br 29 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode772 _ _ h772.ready.board)
      (ProduceInSlashing.retireBeq _ _ h772.ready.agree h772.ready.board 29 0 (24) (by decide) (h772.ready.even (by decide) (by decide))) 776 rfl (by
        change (if decide (s772.reg 29 = s772.reg 0) then ({s772 with pc := s772.pc + (24 : Addr)} : CPU) else cpuAdvance s772 4) = _
        simp only [decide_eq_false (show ¬s772.reg 29 = s772.reg 0 by rw [show s772.reg 0 = (0 : Addr) from rfl];exact by rw [arg4];exact notZero (Nat.pos_of_ne_zero ok) hl),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s772.pc + 4#64 = e.base + addr 776 := advanceAt h772.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u776,s776⟩,⟨h776,
        ((k772 10).trans arg0),
        ((k772 15).trans arg1),
        ((k772 5).trans arg2),
        ((k772 28).trans arg3),
        (((k772 29).trans arg4).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k772 7).trans arg5),
        (m772).trans mem⟩,
      p772⟩

end Lantern.Proofs.RISCV64.BlockRoom
