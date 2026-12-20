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

theorem blockNewEnough (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).newEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).succeed t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksNewEnough .riscv64) := by
  intro s left hp hl hs
  let s852 := s.cpu
  let u852 := s.sail
  obtain ⟨h852,arg0,arg1,mem⟩ := hs

  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨u856,s856,h856,p852,k852,m852⟩ := jumpStep h852 (by decide) (by decide) (br 7 5 12 .BLTU) (tailWide (by decide) (by decide)) (decode852 _ _ h852.ready.board)
      (lantern_store_size.retireBltu _ _ h852.ready.agree h852.ready.board 7 5 (12) (by apply access0_of_mod2; change (s852.pc + addr 12).toNat%2 = 0;rw [h852.ready.pc,BitVec.add_assoc,addrPlus,pcNat h852.ready.code (by decide)];have := h852.ready.code.aligned;omega)) 856 rfl (by
        change (if decide ((s852.reg 7).toNat < (s852.reg 5).toNat) then ({s852 with pc := s852.pc + (12 : Addr)} : CPU) else cpuAdvance s852 4) = _
        simp only [decide_eq_false (show ¬(s852.reg 7).toNat < (s852.reg 5).toNat by rw [arg1,arg0,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s852.pc + 4#64 = e.base + addr 856 := advanceAt h852.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u856,s856⟩,⟨h856,
        (m852).trans mem⟩,
      p852⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p852,k852,m852⟩ := jumpStep h852 (by decide) (by decide) (br 7 5 12 .BLTU) (tailWide (by decide) (by decide)) (decode852 _ _ h852.ready.board)
      (lantern_store_size.retireBltu _ _ h852.ready.agree h852.ready.board 7 5 (12) (by apply access0_of_mod2; change (s852.pc + addr 12).toNat%2 = 0;rw [h852.ready.pc,BitVec.add_assoc,addrPlus,pcNat h852.ready.code (by decide)];have := h852.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s852.reg 7).toNat < (s852.reg 5).toNat) then ({s852 with pc := s852.pc + (12 : Addr)} : CPU) else cpuAdvance s852 4) = _
        simp only [decide_eq_true (show (s852.reg 7).toNat < (s852.reg 5).toNat by rw [arg1,arg0,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h852.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        (m852).trans mem⟩,
      p852⟩

end Lantern.Proofs.RISCV64.BlockRoom
