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

theorem blockNextV (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .arm64) := by
  intro s i n w hi hs
  let s288 := s
  obtain ⟨h288,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s292,h292,p288,v288,k288,m288⟩ := register ha h288 (by decide) (show (ops e a)[72]! = immOp .ADD 3 3 0x20 from rfl) rfl rfl
    3 (by decide) (addr (member a (i+1))) (by rw [addImm,arg2];exact congrArg (fun x => (put s288 3 x).advancePC) (by rw [show (32 : BitVec 12).zeroExtend 64 = addr 32 from rfl,addrPlus,show member a i+32 = member a (i+1) by unfold member;omega])) .none (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  obtain ⟨s296,h296,p292,v292,k292,m292⟩ := register ha h292 (by decide) (show (ops e a)[73]! = immOp .SUB 10 10 0x2 from rfl) rfl rfl
    10 (by decide) (addr (packed n w)) (by rw [subImm,((k288 10 (by decide) (by decide)).trans arg5)];exact congrArg (fun x => (put s292 10 x).advancePC) (by rw [show (2 : BitVec 12).zeroExtend 64 = addr 2 from rfl,addrMinus (by unfold packed;omega),show packed (n+1) w - 2 = packed n w by unfold packed;omega])) .none (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  let s48 := s296.setPC (s296.pc+(-248))
  have h48 : Ready e m a 12 s48 := h296.hop (-248) (j:=12) rfl
  have p296 := one (t:=s48) ha h296 (by decide) (show (ops e a)[74]! = .b (-248) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have k296 : ∀ d, get s48 d = get s296 d := fun d => getPc s296 d _
  have m296 : s48.mem = s296.mem := memPC s296 _
  exact ⟨s48,⟨h48,
      ((k296 1).trans ((k292 1 (by decide) (by decide)).trans ((k288 1 (by decide) (by decide)).trans arg0))),
      ((k296 2).trans ((k292 2 (by decide) (by decide)).trans ((k288 2 (by decide) (by decide)).trans arg1))),
      ((k296 3).trans ((k292 3 (by decide) (by decide)).trans v288)),
      ((k296 8).trans ((k292 8 (by decide) (by decide)).trans ((k288 8 (by decide) (by decide)).trans arg3))),
      ((k296 9).trans ((k292 9 (by decide) (by decide)).trans ((k288 9 (by decide) (by decide)).trans arg4))),
      ((k296 10).trans v292),
      ((k296 11).trans ((k292 11 (by decide) (by decide)).trans ((k288 11 (by decide) (by decide)).trans arg6))),
      ((k296 12).trans ((k292 12 (by decide) (by decide)).trans ((k288 12 (by decide) (by decide)).trans arg7))),
      ((k296 13).trans ((k292 13 (by decide) (by decide)).trans ((k288 13 (by decide) (by decide)).trans arg8))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m296.trans (m292.trans m288))).trans mem⟩,
    (p288.join (p292.join p296))⟩

end Lantern.ARM64.AttestationScore
