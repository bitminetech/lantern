import LanternProofs.PartialSweepDecision

namespace Lantern.Proofs.GetPendingPartialWithdrawals

open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

def entered (k : Nat) (path : Tape) : Tape :=
  .bound :: .count :: .full :: .due k :: .valid k :: .start :: path

def failed : Answer := .error (.accessor (.arith .overflow))
def rejected (idx : Nat) : Answer := .error (.accessor (.indexOutOfRange (UInt64.ofNat idx)))

inductive Sweep (m : Memory) (a : Args) :
    Nat → Array Withdrawal → UInt64 → Nat → Answer → Tape → Prop
  | done {ws : Array Withdrawal} {next : UInt64} {k : Nat} :
      Sweep m a 0 ws next k (.ok (ws,next,k)) [.bound,.done]
  | portionFull {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat} (stop : portion a ≤ ws.size) :
      Sweep m a (n+1) ws next k (.ok (ws,next,k)) [.bound,.count,.done]
  | full {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat}
      (lt : ws.size < portion a) (stop : limit a ≤ ws.size+a.used) :
      Sweep m a (n+1) ws next k (.ok (ws,next,k)) [.bound,.count,.full,.done]
  | future {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat}
      (room : ws.size+a.used < bound a) (early : epoch a < readyAt m a k) :
      Sweep m a (n+1) ws next k (.ok (ws,next,k)) [.bound,.count,.full,.due k,.done]
  | bad {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat}
      (room : ws.size+a.used < bound a) (time : readyAt m a k ≤ epoch a)
      (bad : a.validators ≤ target m a k) :
      Sweep m a (n+1) ws next k (rejected (target m a k)) [.bound,.count,.full,.due k,.valid k,.bad]
  | overflow {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat} {l : Tape}
      (room : ws.size+a.used < bound a) (time : readyAt m a k ≤ epoch a)
      (hi : target m a k < a.validators) (step : Turn m a k (target m a k) ws next none l) :
      Sweep m a (n+1) ws next k failed (entered k (l++[.overflow]))
  | more {n : Nat} {ws : Array Withdrawal} {next : UInt64} {k : Nat} {l r : Tape}
      {v : Batch} {ans : Answer} (room : ws.size+a.used < bound a) (time : readyAt m a k ≤ epoch a)
      (hi : target m a k < a.validators) (step : Turn m a k (target m a k) ws next (some v) l)
      (rest : Sweep m a n v.1 v.2 (k+1) ans r) :
      Sweep m a (n+1) ws next k ans (entered k (l++(.cycle :: .increment :: r)))

variable {ans : Answer} {log : Tape}

theorem Sweep.value (p : Sweep m a n ws next k ans log) : normal (loop m a n ws next k) = ans := by
  induction p with
  | done => rw [loop];rfl
  | portionFull stop | full _ stop =>
    rw [loop,ite_eq_left (Or.inr (by unfold bound;omega))]
    rfl
  | future _ early =>
    rw [loop,ite_eq_left (Or.inl early)]
    rfl
  | bad room time bad =>
    rw [loop,ite_eq_right (by omega)]
    simp only [ite_eq_left bad]
    rfl
  | overflow room time hi step => rw [loopTurn room time hi,step.value];rfl
  | more room time hi step _ ih => rw [loopTurn room time hi,step.value];exact ih

theorem sweepExists (m : Memory) (a : Args) (n : Nat) (ws : Array Withdrawal)
    (next : UInt64) (k : Nat) : ∃ ans log, Sweep m a n ws next k ans log := by
  induction n generalizing ws next k with
  | zero => exact ⟨_,_,.done⟩
  | succ n ih =>
    by_cases room : ws.size+a.used < bound a
    · by_cases time : readyAt m a k ≤ epoch a
      · by_cases good : target m a k < a.validators
        · obtain ⟨_|v,_,t⟩ := turnExists m a k (target m a k) ws next
          · exact ⟨_,_,.overflow room time good t⟩
          obtain ⟨_,_,r⟩ := ih v.1 v.2 (k+1)
          exact ⟨_,_,.more room time good t r⟩
        · exact ⟨_,_,.bad room time (Nat.le_of_not_lt good)⟩
      · exact ⟨_,_,.future room (Nat.lt_of_not_ge time)⟩
    · unfold bound at room
      by_cases sm : ws.size < portion a
      · exact ⟨_,_,.full sm (by omega)⟩
      · exact ⟨_,_,.portionFull (Nat.le_of_not_lt sm)⟩

end Lantern.Proofs.GetPendingPartialWithdrawals
