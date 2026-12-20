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

theorem blockNewTest (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).newTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).newEnough left t else (backend e m a).newItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksNewTest .riscv64) := by
  intro s n p left hl hs
  let s828 := s.cpu
  let u828 := s.sail
  obtain ⟨h828,arg0,arg1,arg2,arg3,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u852,s852,h852,p828,k828,m828⟩ := jumpStep h828 (by decide) (by decide) (br 29 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode828 _ _ h828.ready.board)
      (ProduceInSlashing.retireBeq _ _ h828.ready.agree h828.ready.board 29 0 (24) (by decide) (h828.ready.even (by decide) (by decide))) 852 rfl (by
        change (if decide (s828.reg 29 = s828.reg 0) then ({s828 with pc := s828.pc + (24 : Addr)} : CPU) else cpuAdvance s828 4) = _
        simp only [decide_eq_true (show s828.reg 29 = s828.reg 0 by rw [show s828.reg 0 = (0 : Addr) from rfl];exact by rw [arg2,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h828.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u852,s852⟩,⟨h852,
        ((k828 5).trans arg0),
        ((k828 7).trans arg3),
        (m828).trans mem⟩,
      p828⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u832,s832,h832,p828,k828,m828⟩ := jumpStep h828 (by decide) (by decide) (br 29 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode828 _ _ h828.ready.board)
      (ProduceInSlashing.retireBeq _ _ h828.ready.agree h828.ready.board 29 0 (24) (by decide) (h828.ready.even (by decide) (by decide))) 832 rfl (by
        change (if decide (s828.reg 29 = s828.reg 0) then ({s828 with pc := s828.pc + (24 : Addr)} : CPU) else cpuAdvance s828 4) = _
        simp only [decide_eq_false (show ¬s828.reg 29 = s828.reg 0 by rw [show s828.reg 0 = (0 : Addr) from rfl];exact by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) hl),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s828.pc + 4#64 = e.base + addr 832 := advanceAt h828.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u832,s832⟩,⟨h832,
        ((k828 5).trans arg0),
        ((k828 28).trans arg1),
        (((k828 29).trans arg2).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k828 7).trans arg3),
        (m828).trans mem⟩,
      p828⟩

end Lantern.Proofs.RISCV64.BlockRoom
