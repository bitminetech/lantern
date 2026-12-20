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

theorem blockInitSum (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).initSum s →
    ∃ t, (backend e m a).vtest 0 a.validators 0 t ∧ (backend e m a).segment s t (ticksInitSum .arm64) := by
  intro s   hs
  let s36 := s
  obtain ⟨h36,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s40,h40,p36,v36,k36,m36⟩ := register ha h36 (by decide) (show (ops e a)[9]! = movZ 11 0x0 from rfl) rfl rfl
    11 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p40,v40,k40,m40⟩ := register ha h40 (by decide) (show (ops e a)[10]! = movZ 12 (if a.preset = .mainnet then 576 else 328) from rfl) rfl rfl
    12 (by decide) (addr (stride a.preset)) (by cases a.preset <;> exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  obtain ⟨s48,h48,p44,v44,k44,m44⟩ := register ha h44 (by decide) (show (ops e a)[11]! = .moveWide .W64 .MOVN (r 13) 0 0 from rfl) rfl rfl
    13 (by decide) (addr missing) (by simp [Program.evalInst,execInstWithSvc,State.writeReg];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  exact ⟨s48,⟨h48,
      ((k44 1 (by decide) (by decide)).trans ((k40 1 (by decide) (by decide)).trans ((k36 1 (by decide) (by decide)).trans arg0))),
      ((k44 2 (by decide) (by decide)).trans ((k40 2 (by decide) (by decide)).trans ((k36 2 (by decide) (by decide)).trans arg1))),
      ((k44 3 (by decide) (by decide)).trans ((k40 3 (by decide) (by decide)).trans ((k36 3 (by decide) (by decide)).trans arg2))),
      ((k44 8 (by decide) (by decide)).trans ((k40 8 (by decide) (by decide)).trans ((k36 8 (by decide) (by decide)).trans arg3))),
      ((k44 9 (by decide) (by decide)).trans ((k40 9 (by decide) (by decide)).trans ((k36 9 (by decide) (by decide)).trans arg4))),
      ((k44 10 (by decide) (by decide)).trans ((k40 10 (by decide) (by decide)).trans ((k36 10 (by decide) (by decide)).trans arg5))),
      ((k44 11 (by decide) (by decide)).trans ((k40 11 (by decide) (by decide)).trans v36)),
      ((k44 12 (by decide) (by decide)).trans v40),
      v44,
      (congrArg (fun b : Arm64.Memory => b.read8) (m44.trans (m40.trans m36))).trans mem⟩,
    (p36.join (p40.join p44))⟩

end Lantern.ARM64.AttestationScore
