import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.ARM64.ProcessBuilderExitRequest.Steps0
import LanternProofs.ARM64.ProcessBuilderExitRequest.Steps1
import LanternProofs.ARM64.ProcessBuilderExitRequest.Steps2
import LanternProofs.ARM64.ProcessBuilderExitRequest.Steps3
import LanternProofs.ARM64.ProcessBuilderExitRequest.Steps4
namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem executeBlock (ha : admitted e m a) (he : Entry m a) (x : Block)
    (hp : permitted a x) (hs : Here e m a s (x)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (x)) ∧
      Segment e s t (blockLog e a (x)) := by
  cases x with
  | «init» => exact stepInit ha he hp hs
  | «search» idx => exact stepSearch ha he hp hs
  | «beginKey» idx => exact stepBeginKey ha he hp hs
  | «keyAt» idx k => exact stepKeyAt ha he hp hs
  | «keyNext» idx k => exact stepKeyNext ha he hp hs
  | «hit» idx => exact stepHit ha he hp hs
  | «advance» idx => exact stepAdvance ha he hp hs
  | «checkDeposit» idx => exact stepCheckDeposit ha he hp hs
  | «checkExit» idx => exact stepCheckExit ha he hp hs
  | «beginAddress» idx => exact stepBeginAddress ha he hp hs
  | «addressAt» idx k => exact stepAddressAt ha he hp hs
  | «addressNext» idx k => exact stepAddressNext ha he hp hs
  | «beginQueue» idx => exact stepBeginQueue ha he hp hs
  | «queue» idx pos acc => exact stepQueue ha he hp hs
  | «owner» pay idx pos acc =>
    cases pay
    · exact stepOwner ha he hp hs
    · exact stepPayOwner ha he hp hs
  | «credit» pay idx pos acc =>
    cases pay
    · exact stepCredit ha he hp hs
    · exact stepPayCredit ha he hp hs
  | «bump» pay idx pos acc =>
    cases pay
    · exact stepBump ha he hp hs
    · exact stepPayBump ha he hp hs
  | «beginPay» idx acc => exact stepBeginPay ha he hp hs
  | «balance» idx acc => exact stepBalance ha he hp hs
  | «epochAt» idx => exact stepEpochAt ha he hp hs
  | «write» idx => exact stepWrite ha he hp hs
  | «valid» => exact stepValid ha he hp hs
  | «invalid» => exact stepInvalid ha he hp hs
  | done _ => contradiction

theorem traversePath (ha : admitted e m a) (he : Entry m a) {last : Outcome} {x : Block}
    (walk : Path a last x path) (hs : Here e m a s (x)) :
    ∃ t, Here e m a t (.done last) ∧
      Segment e s t (eventsLog e a path) := by
  induction walk generalizing s with
  | stop => exact ⟨s,hs,fun _ _ h => h⟩
  | step hp _ ih =>
    obtain ⟨r,hr,p⟩ := executeBlock ha he _ hp hs
    obtain ⟨t,ht,q⟩ := ih hr
    exact ⟨t,ht,p.join q⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : Outcome} (sched : Schedule a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have hs : Here e m a s (.init) := ⟨h,orig,g0,g1,g2,g4⟩
  obtain ⟨t,ht,p⟩ := traversePath ha he sched.route hs
  obtain ⟨r,fr,st,data⟩ := ht
  exact ⟨t,r,p,fr,⟨by rw [st];rfl,last,sched.agree,data⟩⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
