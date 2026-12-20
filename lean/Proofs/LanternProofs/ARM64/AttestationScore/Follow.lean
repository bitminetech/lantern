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

theorem blockFollow (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).follow i n w j p s →
    ∃ t, (backend e m a).walkTest i n w j p t ∧ (backend e m a).segment s t (ticksFollow .arm64) := by
  intro s i n w j p hi hj hp hs
  let s224 := s
  obtain ⟨h224,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s228,h228,p224,v224,k224,m224⟩ := register ha h224 (by decide) (show (ops e a)[56]! = .dataProc3 .W64 .MADD (r 4) (r 4) (r 12) .xzr from rfl) rfl rfl
    4 (by decide) (addr (offset a j)) (by rw [product,arg9,arg7,← BitVec.ofNat_mul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  obtain ⟨s232,h232,p228,v228,k228,m228⟩ := register ha h228 (by decide) (show (ops e a)[57]! = regOp .ADD (r 4) (r 4) (r 8) from rfl) rfl rfl
    4 (by decide) (addr (node a j)) (by rw [addRegStep,v224,((k224 8 (by decide) (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  let s196 := s232.setPC (s232.pc+(-36))
  have h196 : Ready e m a 49 s196 := h232.hop (-36) (j:=49) rfl
  have p232 := one (t:=s196) ha h232 (by decide) (show (ops e a)[58]! = .b (-36) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  have k232 : ∀ d, get s196 d = get s232 d := fun d => getPc s232 d _
  have m232 : s196.mem = s232.mem := memPC s232 _
  exact ⟨s196,⟨h196,
      ((k232 1).trans ((k228 1 (by decide) (by decide)).trans ((k224 1 (by decide) (by decide)).trans arg0))),
      ((k232 2).trans ((k228 2 (by decide) (by decide)).trans ((k224 2 (by decide) (by decide)).trans arg1))),
      ((k232 3).trans ((k228 3 (by decide) (by decide)).trans ((k224 3 (by decide) (by decide)).trans arg2))),
      ((k232 8).trans ((k228 8 (by decide) (by decide)).trans ((k224 8 (by decide) (by decide)).trans arg3))),
      ((k232 9).trans ((k228 9 (by decide) (by decide)).trans ((k224 9 (by decide) (by decide)).trans arg4))),
      ((k232 10).trans ((k228 10 (by decide) (by decide)).trans ((k224 10 (by decide) (by decide)).trans arg5))),
      ((k232 11).trans ((k228 11 (by decide) (by decide)).trans ((k224 11 (by decide) (by decide)).trans arg6))),
      ((k232 12).trans ((k228 12 (by decide) (by decide)).trans ((k224 12 (by decide) (by decide)).trans arg7))),
      ((k232 13).trans ((k228 13 (by decide) (by decide)).trans ((k224 13 (by decide) (by decide)).trans arg8))),
      ((k232 4).trans v228),
      ((k232 5).trans ((k228 5 (by decide) (by decide)).trans ((k224 5 (by decide) (by decide)).trans arg10))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m232.trans (m228.trans m224))).trans mem⟩,
    (p224.join (p228.join p232))⟩

end Lantern.ARM64.AttestationScore
