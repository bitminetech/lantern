import LanternProofs.RISCV64.BaseReward.Branches
import LanternProofs.RISCV64.BaseReward.Invoke

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def branchPC (m : Lantern.Reference.Memory) (a : Args) := if good m a then 18 else 54

theorem testStatus (h : Layout e a l) (v : Valid e m a)
    (ready : Ready e l u0 s0 16) (r : Resume e m a s0) :
    ∃ u1 s1, Segment e u0 s0 u1 s1 [⟨e.base + BitVec.ofNat 64 (16),frame e,[],none⟩] ∧
      Ready e l u1 s1 (branchPC m a) ∧ Resume e m a s1 := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_bnez u0 s0 e.base l.hi l.lo l.rh l.rl b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iBnez := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iBnez = ⟨e.base + BitVec.ofNat 64 (16),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iBnez) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, s1.reg x = s0.reg x := by intro x; rw [eq0]; rfl
  have save1 : Saved e s1 := by intro x hx nx; rw [reg1]; exact save0 x hx nx
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1,sp0]

  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (branchPC m a) := by
    rw [eq0]
    change (if s0.reg 10#5 ≠ 0#64 then s0.pc + BitVec.ofNat 64 38 else s0.pc + BitVec.ofNat 64 2) = _
    have iff : s0.reg 10#5 = 0#64 ↔ good m a := by
      unfold good
      rw [← r.status]
      exact ⟨by intro h; rw [h]; rfl,fun h => BitVec.eq_of_toNat_eq h⟩
    rw [pc0,pc_step,pc_step]
    unfold branchPC
    by_cases hb : good m a
    · rw [ite_eq_left hb, ite_eq_right (fun hne => hne (iff.mpr hb))]
    · rw [ite_eq_right hb, ite_eq_left (mt iff.mp hb)]
  have ld1 : Loaded e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  refine ⟨_,_,p0,⟨b1,a1,pc1,sp1,save1,ld1⟩,?_,?_,?_,?_,?_⟩
  · unfold Outside; rw [mem1]; exact r.outside
  · rw [mem1]; exact r.out
  · rw [mem1]; exact r.caller
  · rw [reg1]; exact r.status
  · rw [mem1]; exact r.result


end Lantern.Proofs.RISCV64.BaseReward
