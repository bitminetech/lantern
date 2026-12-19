import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Steps0
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Steps1
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Steps2
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Steps3
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Steps4
noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem executeBlock (ha : admitted e m a) (he : Entry m a) (x : Block)
    (hp : permitted a x) (hs : Here e m a u s (x)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (x)) ∧
      Segment e u s v t (blockLog e a (x)) := by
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
    (walk : Path a last x path) (hs : Here e m a u s (x)) :
    ∃ v t, Here e m a v t (.done last) ∧
      Segment e u s v t (eventsLog e a path) := by
  induction walk generalizing u s with
  | stop => exact ⟨u,s,hs,⟨fun _ _ _ h => h,SystemRegistersAgree.refl _⟩⟩
  | step hp _ ih =>
    obtain ⟨w,r,hr,p⟩ := executeBlock ha he _ hp hs
    obtain ⟨v,t,ht,q⟩ := ih hr
    exact ⟨v,t,ht,p.join q⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : Outcome} (sched : Schedule a last path)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have hs : Here e m a u s (.init) := ⟨h,orig,keep,g10,g11,g12,g14⟩
  obtain ⟨v,t,ht,p⟩ := traversePath ha he sched.route hs
  obtain ⟨r,held,fr,st,data⟩ := ht
  exact ⟨v,t,r,p,fr,held,⟨by rw [st];rfl,last,sched.agree,data⟩⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
