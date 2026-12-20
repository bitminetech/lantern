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

theorem blockSetFull (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setFull i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 1 t ∧ (backend e m a).segment s t (ticksSetFull .arm64) := by
  intro s i n w j hi hj hs
  let s176 := s
  obtain ⟨h176,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s180,h180,p176,v176,k176,m176⟩ := register ha h176 (by decide) (show (ops e a)[44]! = movZ 5 0x1 from rfl) rfl rfl
    5 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  let s196 := s180.setPC (s180.pc+(16))
  have h196 : Ready e m a 49 s196 := h180.hop (16) (j:=49) rfl
  have p180 := one (t:=s196) ha h180 (by decide) (show (ops e a)[45]! = .b (16) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have k180 : ∀ d, get s196 d = get s180 d := fun d => getPc s180 d _
  have m180 : s196.mem = s180.mem := memPC s180 _
  exact ⟨s196,⟨h196,
      ((k180 1).trans ((k176 1 (by decide) (by decide)).trans arg0)),
      ((k180 2).trans ((k176 2 (by decide) (by decide)).trans arg1)),
      ((k180 3).trans ((k176 3 (by decide) (by decide)).trans arg2)),
      ((k180 8).trans ((k176 8 (by decide) (by decide)).trans arg3)),
      ((k180 9).trans ((k176 9 (by decide) (by decide)).trans arg4)),
      ((k180 10).trans ((k176 10 (by decide) (by decide)).trans arg5)),
      ((k180 11).trans ((k176 11 (by decide) (by decide)).trans arg6)),
      ((k180 12).trans ((k176 12 (by decide) (by decide)).trans arg7)),
      ((k180 13).trans ((k176 13 (by decide) (by decide)).trans arg8)),
      ((k180 4).trans ((k176 4 (by decide) (by decide)).trans arg9)),
      ((k180 5).trans v176),
      (congrArg (fun b : Arm64.Memory => b.read8) (m180.trans m176)).trans mem⟩,
    (p176.join p180)⟩

end Lantern.ARM64.AttestationScore
