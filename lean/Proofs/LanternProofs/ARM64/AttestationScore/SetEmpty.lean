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

theorem blockSetEmpty (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setEmpty i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 0 t ∧ (backend e m a).segment s t (ticksSetEmpty .arm64) := by
  intro s i n w j hi hj hs
  let s184 := s
  obtain ⟨h184,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s188,h188,p184,v184,k184,m184⟩ := register ha h184 (by decide) (show (ops e a)[46]! = movZ 5 0x0 from rfl) rfl rfl
    5 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  let s196 := s188.setPC (s188.pc+(8))
  have h196 : Ready e m a 49 s196 := h188.hop (8) (j:=49) rfl
  have p188 := one (t:=s196) ha h188 (by decide) (show (ops e a)[47]! = .b (8) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have k188 : ∀ d, get s196 d = get s188 d := fun d => getPc s188 d _
  have m188 : s196.mem = s188.mem := memPC s188 _
  exact ⟨s196,⟨h196,
      ((k188 1).trans ((k184 1 (by decide) (by decide)).trans arg0)),
      ((k188 2).trans ((k184 2 (by decide) (by decide)).trans arg1)),
      ((k188 3).trans ((k184 3 (by decide) (by decide)).trans arg2)),
      ((k188 8).trans ((k184 8 (by decide) (by decide)).trans arg3)),
      ((k188 9).trans ((k184 9 (by decide) (by decide)).trans arg4)),
      ((k188 10).trans ((k184 10 (by decide) (by decide)).trans arg5)),
      ((k188 11).trans ((k184 11 (by decide) (by decide)).trans arg6)),
      ((k188 12).trans ((k184 12 (by decide) (by decide)).trans arg7)),
      ((k188 13).trans ((k184 13 (by decide) (by decide)).trans arg8)),
      ((k188 4).trans ((k184 4 (by decide) (by decide)).trans arg9)),
      ((k188 5).trans v184),
      (congrArg (fun b : Arm64.Memory => b.read8) (m188.trans m184)).trans mem⟩,
    (p184.join p188)⟩

end Lantern.ARM64.AttestationScore
