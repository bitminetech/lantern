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

theorem blockBtest (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n = a.nodes → (backend e m a).btest i n s →
    ∃ t, (if n = 0 then (backend e m a).allow t else (backend e m a).parentTest i (n-1) t) ∧ (backend e m a).segment s t (ticksBtest .riscv64) := by
  intro s i n hi hs
  let s96 := s.cpu
  let u96 := s.sail
  obtain ⟨h96,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+272); rw [he.count] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u144,s144,h144,p96,k96,m96⟩ := jumpStep h96 (by decide) (by decide) (br 16 0 48 .BEQ) (wide96 _) (decode96 _ _ h96.ready.board)
      (ProduceInSlashing.retireBeq _ _ h96.ready.agree h96.ready.board 16 0 (48) (by decide) (h96.ready.even (by decide) (by decide))) 144 rfl (by
        change (if decide (s96.reg 16 = s96.reg 0) then ({s96 with pc := s96.pc + (48 : Addr)} : CPU) else cpuAdvance s96 4) = _
        simp only [decide_eq_true (show s96.reg 16 = s96.reg 0 by rw [show s96.reg 0 = (0 : Addr) from rfl];exact by rw [arg5,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h96.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u144,s144⟩,⟨h144,
        ((k96 13).trans arg2),
        (m96).trans mem⟩,
      p96⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u100,s100,h100,p96,k96,m96⟩ := jumpStep h96 (by decide) (by decide) (br 16 0 48 .BEQ) (wide96 _) (decode96 _ _ h96.ready.board)
      (ProduceInSlashing.retireBeq _ _ h96.ready.agree h96.ready.board 16 0 (48) (by decide) (h96.ready.even (by decide) (by decide))) 100 rfl (by
        change (if decide (s96.reg 16 = s96.reg 0) then ({s96 with pc := s96.pc + (48 : Addr)} : CPU) else cpuAdvance s96 4) = _
        simp only [decide_eq_false (show ¬s96.reg 16 = s96.reg 0 by rw [show s96.reg 0 = (0 : Addr) from rfl];exact by rw [arg5];exact notZero (Nat.pos_of_ne_zero ok) lt),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s96.pc + 4#64 = e.base + addr 100 := advanceAt h96.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u100,s100⟩,⟨h100,
        ((k96 11).trans arg0),
        ((k96 12).trans arg1),
        ((k96 13).trans arg2),
        ((k96 14).trans arg3),
        ((k96 15).trans arg4),
        (((k96 16).trans arg5).trans (congrArg addr (show n = n-1+1 by omega))),
        (m96).trans mem⟩,
      p96⟩

end Lantern.Proofs.RISCV64.BoostApplies
