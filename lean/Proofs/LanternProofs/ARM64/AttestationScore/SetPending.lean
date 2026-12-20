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

theorem blockSetPending (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setPending i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 2 t ∧ (backend e m a).segment s t (ticksSetPending .arm64) := by
  intro s i n w j hi hj hs
  let s192 := s
  obtain ⟨h192,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s196,h196,p192,v192,k192,m192⟩ := register ha h192 (by decide) (show (ops e a)[48]! = movZ 5 0x2 from rfl) rfl rfl
    5 (by decide) (addr 2) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  exact ⟨s196,⟨h196,
      ((k192 1 (by decide) (by decide)).trans arg0),
      ((k192 2 (by decide) (by decide)).trans arg1),
      ((k192 3 (by decide) (by decide)).trans arg2),
      ((k192 8 (by decide) (by decide)).trans arg3),
      ((k192 9 (by decide) (by decide)).trans arg4),
      ((k192 10 (by decide) (by decide)).trans arg5),
      ((k192 11 (by decide) (by decide)).trans arg6),
      ((k192 12 (by decide) (by decide)).trans arg7),
      ((k192 13 (by decide) (by decide)).trans arg8),
      ((k192 4 (by decide) (by decide)).trans arg9),
      v192,
      (congrArg (fun b : Arm64.Memory => b.read8) m192).trans mem⟩,
    p192⟩

end Lantern.ARM64.AttestationScore
