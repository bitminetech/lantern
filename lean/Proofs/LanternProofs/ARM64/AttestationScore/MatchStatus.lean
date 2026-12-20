import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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

theorem blockMatchStatus (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).matchStatus i n w p s →
    ∃ t, (if selector m a = p then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksMatchStatus .arm64) := by
  intro s i n w p hi hp hs
  let s264 := s
  obtain ⟨h264,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  let s268 := flags s264 (addr (selector m a)) (addr (p))
  have h268 : Ready e m a 67 s268 := h264.flags _ _
  have p264 := one (t:=s268) ha h264 (by decide) (show (ops e a)[66]! = regOp .SUBS .xzr (r 4) (r 5) from rfl) rfl rfl
    (by rw [cmpStep,arg9,arg10] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : p < cap := hp
  have hh : addr (selector m a) = addr (p) ↔ selector m a = p := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = p
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (p) := hh.mpr ok
    let s272 := s268.advancePC
    have h272 : Ready e m a 68 s272 := h268.inc
    have p268 := one (t:=s272) ha h268 (by decide) (show (ops e a)[67]! = .bCond .NE (20) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .NE s268.pstate = false by change (!(AddWithCarry64 (addr (selector m a)) (~~~addr (p)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
    have k268 : ∀ d, get s272 d = get s268 d := fun d => getPc s268 d _
    have m268 : s272.mem = s268.mem := memPC s268 _
    exact ⟨s272,⟨h272,
        ((k268 1).trans arg0),
        ((k268 2).trans arg1),
        ((k268 3).trans arg2),
        ((k268 8).trans arg3),
        ((k268 9).trans arg4),
        ((k268 10).trans arg5),
        ((k268 11).trans arg6),
        ((k268 12).trans arg7),
        ((k268 13).trans arg8),
        (congrArg (fun b : Arm64.Memory => b.read8) m268).trans mem⟩,
      (p264.join p268)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (p) := fun eq => ok (hh.mp eq)
    let s288 := s268.setPC (s268.pc+(20))
    have h288 : Ready e m a 72 s288 := h268.hop (20) (j:=72) rfl
    have p268 := one (t:=s288) ha h268 (by decide) (show (ops e a)[67]! = .bCond .NE (20) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .NE s268.pstate = true by change (!(AddWithCarry64 (addr (selector m a)) (~~~addr (p)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
    have k268 : ∀ d, get s288 d = get s268 d := fun d => getPc s268 d _
    have m268 : s288.mem = s268.mem := memPC s268 _
    exact ⟨s288,⟨h288,
        ((k268 1).trans arg0),
        ((k268 2).trans arg1),
        ((k268 3).trans arg2),
        ((k268 8).trans arg3),
        ((k268 9).trans arg4),
        ((k268 10).trans arg5),
        ((k268 11).trans arg6),
        ((k268 12).trans arg7),
        ((k268 13).trans arg8),
        (congrArg (fun b : Arm64.Memory => b.read8) m268).trans mem⟩,
      (p264.join p268)⟩

end Lantern.ARM64.AttestationScore
