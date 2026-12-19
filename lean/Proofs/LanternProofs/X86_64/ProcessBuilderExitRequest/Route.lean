import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.X86_64.ProcessBuilderExitRequest.Steps0
import LanternProofs.X86_64.ProcessBuilderExitRequest.Steps1
import LanternProofs.X86_64.ProcessBuilderExitRequest.Steps2
import LanternProofs.X86_64.ProcessBuilderExitRequest.Steps3
import LanternProofs.X86_64.ProcessBuilderExitRequest.Steps4
namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem executeBlock (ha : admitted e m a) (he : Entry m a) (x : Block)
    (hp : permitted a x) (hs : Here e m a s (x)) :
    ∃ t, Here e m a t (Lantern.Proofs.ProcessBuilderExitRequest.next a (x)) ∧
      Segment e s t (blockLog e a (x)) (blockData e a (x)) := by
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
      Segment e s t (eventsLog e a path) (eventsData e a path) := by
  induction walk generalizing s with
  | stop => exact ⟨s,hs,⟨.nil _,by simp [eventsLog],rfl,by intro x hx;cases hx⟩⟩
  | step hp _ ih =>
    obtain ⟨r,hr,p⟩ := executeBlock ha he _ hp hs
    obtain ⟨t,ht,q⟩ := ih hr
    exact ⟨t,ht,p.join q⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : Outcome} (sched : Schedule a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have hs : Here e m a s (.init) := ⟨h,orig,grdi,grsi,grdx,gr8⟩
  obtain ⟨t,ht,p⟩ := traversePath ha he sched.route hs
  obtain ⟨r,fr,st,data⟩ := ht
  exact ⟨t,r,p,fr,⟨by rw [st];rfl,last,sched.agree,data⟩⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
