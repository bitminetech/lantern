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

theorem blockNewEnough (ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).newEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).succeed t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksNewEnough .arm64) := by
  intro s left hp hl hs
  let s908 := s
  obtain ⟨h908,arg0,arg1,mem⟩ := hs
  let s912 := flags s908 (addr (left)) (addr (a.attBytes))
  have h912 : Ready e m a 228 s912 := h908.flags _ _
  have p908 := one (t:=s912) ha h908 (by decide) (show (ops e a)[227]! = regOp .SUBS .xzr (r 6) (r 3) from rfl) rfl rfl
    (by rw [cmpStep,arg1,arg0] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h908.pc,h908.sp,rfl,rfl⟩)
  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    let s916 := s912.advancePC
    have h916 : Ready e m a 229 s916 := h912.inc
    have p912 := one (t:=s916) ha h912 (by decide) (show (ops e a)[228]! = .bCond .CC (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s912.pstate = false from (condCC (addr (left)) (addr (a.attBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h912.pc,h912.sp,rfl,rfl⟩)
    have k912 : ∀ d, get s916 d = get s912 d := fun d => getPc s912 d _
    have m912 : s916.mem = s912.mem := memPC s912 _
    exact ⟨s916,⟨h916,
        (congrArg (fun b : Arm64.Memory => b.read8) m912).trans mem⟩,
      (p908.join p912)⟩
  · simp only [ite_eq_right ok]
    let s924 := s912.setPC (s912.pc+(12))
    have h924 : Ready e m a 231 s924 := h912.hop (12) (j:=231) rfl
    have p912 := one (t:=s924) ha h912 (by decide) (show (ops e a)[228]! = .bCond .CC (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s912.pstate = true from (condCC (addr (left)) (addr (a.attBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat ((he.registry (phaseLegacy a hp)).attLt hp)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h912.pc,h912.sp,rfl,rfl⟩)
    have k912 : ∀ d, get s924 d = get s912 d := fun d => getPc s912 d _
    have m912 : s924.mem = s912.mem := memPC s912 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) m912).trans mem⟩,
      (p908.join p912)⟩

end Lantern.ARM64.BlockRoom
