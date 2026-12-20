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

theorem blockPresent (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).present i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 22 then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksPresent .riscv64) := by
  intro s i n w hi hw hs
  let s40 := s.cpu
  let u40 := s.sail
  obtain ⟨h40,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs

  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 22 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) ↔ Lantern.Reference.BoostApplies.flags m a i = 22 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 22
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := hh.mpr ok
    obtain ⟨u44,s44,h44,p40,k40,m40⟩ := jumpStep h40 (by decide) (by decide) (br 17 6 16 .BNE) (wide40 _) (decode40 _ _ h40.ready.board)
      (lantern_store_size.retireBne _ _ h40.ready.agree h40.ready.board 17 6 (16) (by decide) (h40.ready.even (by decide) (by decide))) 44 rfl (by
        change (if decide (s40.reg 17 ≠ s40.reg 6) then ({s40 with pc := s40.pc + (16 : Addr)} : CPU) else cpuAdvance s40 4) = _
        simp only [decide_eq_false (show ¬s40.reg 17 ≠ s40.reg 6 by rw [arg9,arg8];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s40.pc + 4#64 = e.base + addr 44 := advanceAt h40.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u44,s44⟩,⟨h44,
        ((k40 10).trans arg0),
        ((k40 11).trans arg1),
        ((k40 12).trans arg2),
        ((k40 13).trans arg3),
        ((k40 14).trans arg4),
        ((k40 15).trans arg5),
        ((k40 16).trans arg6),
        ((k40 5).trans arg7),
        ((k40 6).trans arg8),
        (m40).trans mem⟩,
      p40⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := fun eq => ok (hh.mp eq)
    obtain ⟨u56,s56,h56,p40,k40,m40⟩ := jumpStep h40 (by decide) (by decide) (br 17 6 16 .BNE) (wide40 _) (decode40 _ _ h40.ready.board)
      (lantern_store_size.retireBne _ _ h40.ready.agree h40.ready.board 17 6 (16) (by decide) (h40.ready.even (by decide) (by decide))) 56 rfl (by
        change (if decide (s40.reg 17 ≠ s40.reg 6) then ({s40 with pc := s40.pc + (16 : Addr)} : CPU) else cpuAdvance s40 4) = _
        simp only [decide_eq_true (show s40.reg 17 ≠ s40.reg 6 by rw [arg9,arg8];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h40.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u56,s56⟩,⟨h56,
        ((k40 10).trans arg0),
        ((k40 11).trans arg1),
        ((k40 12).trans arg2),
        ((k40 13).trans arg3),
        ((k40 14).trans arg4),
        ((k40 15).trans arg5),
        ((k40 16).trans arg6),
        ((k40 5).trans arg7),
        ((k40 6).trans arg8),
        (m40).trans mem⟩,
      p40⟩

end Lantern.Proofs.RISCV64.BoostApplies
