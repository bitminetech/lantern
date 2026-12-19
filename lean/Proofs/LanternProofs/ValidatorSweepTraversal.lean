import LanternProofs.ValidatorSweepDecision

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

def advanceSteps (a : Args) (idx : Nat) : Tape :=
  if idx+1 < a.validators then [.cycle,.increment] else [.cycle,.wrap,.increment]

def entered (path : Tape) : Tape := .bound :: .count :: .full :: .valid :: .start :: path

def failed : Answer := .error (.accessor (.arith .overflow))
def rejected (idx : Nat) : Answer := .error (.accessor (.indexOutOfRange (UInt64.ofNat idx)))

inductive Sweep (m : Memory) (a : Args) :
    Nat → Array Withdrawal → UInt64 → Nat → Nat → Answer → Tape → Prop
  | endMax {ws : Array Withdrawal} {next : UInt64} {idx k : Nat} (fin : maximum a ≤ k) :
      Sweep m a 0 ws next idx k (.ok (ws,next,k)) [.bound,.done]
  | endCount {ws : Array Withdrawal} {next : UInt64} {idx k : Nat}
      (lt : k < maximum a) (fin : a.validators ≤ k) :
      Sweep m a 0 ws next idx k (.ok (ws,next,k)) [.bound,.count,.done]
  | full {n : Nat} {ws : Array Withdrawal} {next : UInt64} {idx k : Nat}
      (stop : limit a ≤ ws.size+a.used) :
      Sweep m a (n+1) ws next idx k (.ok (ws,next,k)) [.bound,.count,.full,.done]
  | bad {n : Nat} {ws : Array Withdrawal} {next : UInt64} {idx k : Nat}
      (room : ws.size+a.used < limit a) (bad : a.validators ≤ idx) :
      Sweep m a (n+1) ws next idx k (rejected idx) [.bound,.count,.full,.valid,.bad]
  | overflow {n : Nat} {ws : Array Withdrawal} {next : UInt64} {idx k : Nat} {l : Tape}
      (room : ws.size+a.used < limit a) (hi : idx < a.validators)
      (step : Turn m a idx ws next none l) :
      Sweep m a (n+1) ws next idx k failed (entered (l++[.overflow]))
  | more {n : Nat} {ws : Array Withdrawal} {next : UInt64} {idx k : Nat} {l r : Tape}
      {v : Batch} {ans : Answer} (room : ws.size+a.used < limit a) (hi : idx < a.validators)
      (step : Turn m a idx ws next (some v) l)
      (rest : Sweep m a n v.1 v.2 (advance idx a.validators) (k+1) ans r) :
      Sweep m a (n+1) ws next idx k ans (entered (l++(advanceSteps a idx++r)))

variable {ans : Answer} {log : Tape}

theorem Sweep.value (p : Sweep m a n ws next idx k ans log) : normal (loop m a n ws next idx k) = ans := by
  induction p with
  | endMax | endCount => rw [loop];rfl
  | full stop =>
    rw [loop,ite_eq_left (by omega)]
    rfl
  | bad room bad =>
    rw [loop,ite_eq_right (by omega),ite_eq_left bad]
    rfl
  | overflow room hi step => rw [loopTurn room hi,step.value];rfl
  | more room hi step _ ih => rw [loopTurn room hi,step.value];exact ih

theorem sweepExists (m : Memory) (a : Args) (n : Nat) (ws : Array Withdrawal)
    (next : UInt64) (idx k : Nat) (fuel : k+n = visits a) :
    ∃ ans log, Sweep m a n ws next idx k ans log := by
  induction n generalizing ws next idx k with
  | zero =>
    by_cases done : maximum a ≤ k
    · exact ⟨_,_,.endMax done⟩
    change k+0 = min a.validators (maximum a) at fuel
    exact ⟨_,_,.endCount (Nat.lt_of_not_ge done) (by omega)⟩
  | succ n ih =>
    by_cases room : ws.size+a.used < limit a
    · by_cases good : idx < a.validators
      · obtain ⟨_|v,_,t⟩ := turnExists m a idx ws next
        · exact ⟨_,_,.overflow room good t⟩
        obtain ⟨_,_,r⟩ := ih v.1 v.2 (advance idx a.validators) (k+1) (by omega)
        exact ⟨_,_,.more room good t r⟩
      · exact ⟨_,_,.bad room (Nat.le_of_not_lt good)⟩
    · exact ⟨_,_,.full (Nat.le_of_not_lt room)⟩

end Lantern.Proofs.GetValidatorsSweepWithdrawals
