import LanternProofs.BoostApplies.Backend
import LanternProofs.ARM64.BoostApplies.Frame

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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

theorem blockNextV (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .arm64) := by
  intro s i n w hi hw hs
  let s60 := s
  obtain ⟨h60,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have pos : addr (member a i) + addr (32) = addr (member a (i+1)) := by
    rw [addrPlus];simp [member,Nat.add_mul,Nat.add_assoc]
  obtain ⟨s64,h64,p60,v60,k60,m60⟩ := register ha h60 (by decide) (show (ops e a)[15]! = immOp .ADD 9 9 0x20 from rfl) rfl rfl
    9 (by decide) (addr (member a (i+1))) (by rw [addImm,arg5];exact congrArg (fun x => (put s60 9 x).advancePC) (pos)) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  obtain ⟨s68,h68,p64,v64,k64,m64⟩ := register ha h64 (by decide) (show (ops e a)[16]! = immOp .SUB 10 10 0x1 from rfl) rfl rfl
    10 (by decide) (addr n) (by rw [subImm,((k60 10 (by decide) (by decide)).trans arg6)];exact congrArg (fun x => (put s64 10 x).advancePC) ((addrMinus (by omega : 1 ≤ n+1)).trans (by simp))) .none (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  let s20 := s68.setPC (s68.pc+(-48))
  have h20 : Ready e m a 5 s20 := h68.hop (-48) (j:=5) rfl
  have p68 := one (t:=s20) ha h68 (by decide) (show (ops e a)[17]! = .b (-48) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have k68 : ∀ d, get s20 d = get s68 d := fun d => getPc s68 d _
  have m68 : s20.mem = s68.mem := memPC s68 _
  exact ⟨s20,⟨h20,
      ((k68 0).trans ((k64 0 (by decide) (by decide)).trans ((k60 0 (by decide) (by decide)).trans arg0))),
      ((k68 1).trans ((k64 1 (by decide) (by decide)).trans ((k60 1 (by decide) (by decide)).trans arg1))),
      ((k68 2).trans ((k64 2 (by decide) (by decide)).trans ((k60 2 (by decide) (by decide)).trans arg2))),
      ((k68 3).trans ((k64 3 (by decide) (by decide)).trans ((k60 3 (by decide) (by decide)).trans arg3))),
      ((k68 8).trans ((k64 8 (by decide) (by decide)).trans ((k60 8 (by decide) (by decide)).trans arg4))),
      ((k68 9).trans ((k64 9 (by decide) (by decide)).trans v60)),
      ((k68 10).trans v64),
      ((k68 12).trans ((k64 12 (by decide) (by decide)).trans ((k60 12 (by decide) (by decide)).trans arg7))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m68.trans (m64.trans m60))).trans mem⟩,
    (p60.join (p64.join p68))⟩

end Lantern.ARM64.BoostApplies
