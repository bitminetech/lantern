import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockOldEnough (ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).oldEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).curStart t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksOldEnough .arm64) := by
  intro s left hp hl hs
  let s848 := s
  obtain ⟨h848,arg0,arg1,arg2,arg3,mem⟩ := hs
  let s852 := flags s848 (addr (left)) (addr (a.attBytes))
  have h852 : Ready e m a 213 s852 := h848.flags _ _
  have p848 := one (t:=s852) ha h848 (by decide) (show (ops e a)[212]! = regOp .SUBS .xzr (r 6) (r 3) from rfl) rfl rfl
    (by rw [cmpStep,arg3,arg2] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h848.pc,h848.sp,rfl,rfl⟩)
  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    let s856 := s852.advancePC
    have h856 : Ready e m a 214 s856 := h852.inc
    have p852 := one (t:=s856) ha h852 (by decide) (show (ops e a)[213]! = .bCond .CC (72) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s852.pstate = false from (condCC (addr (left)) (addr (a.attBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h852.pc,h852.sp,rfl,rfl⟩)
    have k852 : ∀ d, get s856 d = get s852 d := fun d => getPc s852 d _
    have m852 : s856.mem = s852.mem := memPC s852 _
    exact ⟨s856,⟨h856,
        ((k852 0).trans arg0),
        ((k852 5).trans arg1),
        ((k852 3).trans arg2),
        (congrArg (fun b : Arm64.Memory => b.read8) m852).trans mem⟩,
      (p848.join p852)⟩
  · simp only [ite_eq_right ok]
    let s924 := s852.setPC (s852.pc+(72))
    have h924 : Ready e m a 231 s924 := h852.hop (72) (j:=231) rfl
    have p852 := one (t:=s924) ha h852 (by decide) (show (ops e a)[213]! = .bCond .CC (72) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s852.pstate = true from (condCC (addr (left)) (addr (a.attBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h852.pc,h852.sp,rfl,rfl⟩)
    have k852 : ∀ d, get s924 d = get s852 d := fun d => getPc s852 d _
    have m852 : s924.mem = s852.mem := memPC s852 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) m852).trans mem⟩,
      (p848.join p852)⟩

end Lantern.ARM64.BlockRoom
