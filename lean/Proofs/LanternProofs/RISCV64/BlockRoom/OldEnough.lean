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

theorem blockOldEnough (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).oldEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).curStart t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksOldEnough .riscv64) := by
  intro s left hp hl hs
  let s796 := s.cpu
  let u796 := s.sail
  obtain ⟨h796,arg0,arg1,arg2,arg3,mem⟩ := hs

  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨u800,s800,h800,p796,k796,m796⟩ := jumpStep h796 (by decide) (by decide) (br 7 5 68 .BLTU) (tailWide (by decide) (by decide)) (decode796 _ _ h796.ready.board)
      (lantern_store_size.retireBltu _ _ h796.ready.agree h796.ready.board 7 5 (68) (by apply access0_of_mod2; change (s796.pc + addr 68).toNat%2 = 0;rw [h796.ready.pc,BitVec.add_assoc,addrPlus,pcNat h796.ready.code (by decide)];have := h796.ready.code.aligned;omega)) 800 rfl (by
        change (if decide ((s796.reg 7).toNat < (s796.reg 5).toNat) then ({s796 with pc := s796.pc + (68 : Addr)} : CPU) else cpuAdvance s796 4) = _
        simp only [decide_eq_false (show ¬(s796.reg 7).toNat < (s796.reg 5).toNat by rw [arg3,arg2,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s796.pc + 4#64 = e.base + addr 800 := advanceAt h796.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u800,s800⟩,⟨h800,
        ((k796 10).trans arg0),
        ((k796 15).trans arg1),
        ((k796 5).trans arg2),
        (m796).trans mem⟩,
      p796⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p796,k796,m796⟩ := jumpStep h796 (by decide) (by decide) (br 7 5 68 .BLTU) (tailWide (by decide) (by decide)) (decode796 _ _ h796.ready.board)
      (lantern_store_size.retireBltu _ _ h796.ready.agree h796.ready.board 7 5 (68) (by apply access0_of_mod2; change (s796.pc + addr 68).toNat%2 = 0;rw [h796.ready.pc,BitVec.add_assoc,addrPlus,pcNat h796.ready.code (by decide)];have := h796.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s796.reg 7).toNat < (s796.reg 5).toNat) then ({s796 with pc := s796.pc + (68 : Addr)} : CPU) else cpuAdvance s796 4) = _
        simp only [decide_eq_true (show (s796.reg 7).toNat < (s796.reg 5).toNat by rw [arg3,arg2,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h796.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        (m796).trans mem⟩,
      p796⟩

end Lantern.Proofs.RISCV64.BlockRoom
