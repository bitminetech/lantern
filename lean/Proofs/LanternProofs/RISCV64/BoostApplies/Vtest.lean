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

theorem blockVtest (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → w < cap → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).thresholdTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .riscv64) := by
  intro s i n w hi hw hs
  let s24 := s.cpu
  let u24 := s.sail
  obtain ⟨h24,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+288); rw [he.size] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u68,s68,h68,p24,k24,m24⟩ := jumpStep h24 (by decide) (by decide) (br 16 0 44 .BEQ) (wide24 _) (decode24 _ _ h24.ready.board)
      (ProduceInSlashing.retireBeq _ _ h24.ready.agree h24.ready.board 16 0 (44) (by decide) (h24.ready.even (by decide) (by decide))) 68 rfl (by
        change (if decide (s24.reg 16 = s24.reg 0) then ({s24 with pc := s24.pc + (44 : Addr)} : CPU) else cpuAdvance s24 4) = _
        simp only [decide_eq_true (show s24.reg 16 = s24.reg 0 by rw [show s24.reg 0 = (0 : Addr) from rfl];exact by rw [arg6,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h24.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u68,s68⟩,⟨h68,
        ((k24 10).trans arg0),
        ((k24 11).trans arg1),
        ((k24 12).trans arg2),
        ((k24 13).trans arg3),
        ((k24 14).trans arg4),
        (m24).trans mem⟩,
      p24⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u28,s28,h28,p24,k24,m24⟩ := jumpStep h24 (by decide) (by decide) (br 16 0 44 .BEQ) (wide24 _) (decode24 _ _ h24.ready.board)
      (ProduceInSlashing.retireBeq _ _ h24.ready.agree h24.ready.board 16 0 (44) (by decide) (h24.ready.even (by decide) (by decide))) 28 rfl (by
        change (if decide (s24.reg 16 = s24.reg 0) then ({s24 with pc := s24.pc + (44 : Addr)} : CPU) else cpuAdvance s24 4) = _
        simp only [decide_eq_false (show ¬s24.reg 16 = s24.reg 0 by rw [show s24.reg 0 = (0 : Addr) from rfl];exact by rw [arg6];exact notZero (Nat.pos_of_ne_zero ok) lt),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s24.pc + 4#64 = e.base + addr 28 := advanceAt h24.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u28,s28⟩,⟨h28,
        ((k24 10).trans arg0),
        ((k24 11).trans arg1),
        ((k24 12).trans arg2),
        ((k24 13).trans arg3),
        ((k24 14).trans arg4),
        ((k24 15).trans arg5),
        (((k24 16).trans arg6).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k24 5).trans arg7),
        ((k24 6).trans arg8),
        (m24).trans mem⟩,
      p24⟩

end Lantern.Proofs.RISCV64.BoostApplies
