import LanternProofs.BuilderSweepFold

namespace Lantern.Proofs.GetBuildersSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

abbrev Batch := Array Withdrawal × UInt64
abbrev Choice := Option Batch

def issue (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) (next sum : UInt64) :
    Except AccessorError Batch :=
  if due m a idx ≤ epoch a ∧ 0 < remaining m a idx sum then
    appendWithdrawal ws next (named idx) (recipient m a idx) (remaining m a idx sum)
  else .ok (ws,next)

def record (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) (next : UInt64) :=
  (withdrawn m a idx ws).bind (issue m a idx ws next)

def output : Choice → Except AccessorError Batch
  | some v => .ok v
  | none => .error (.arith .overflow)

def stores (idx pos : Nat) : Tape :=
  [.pay pos,.address0 idx pos,.address1 idx pos,.address2 idx pos,.bump]

inductive Select (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal)
    (next sum : UInt64) : Choice → Tape → Prop
  | later (early : epoch a < due m a idx) : Select m a idx ws next sum (some (ws,next)) [.due idx]
  | empty (now : due m a idx ≤ epoch a) (low : balance m a idx ≤ sum.toNat) :
      Select m a idx ws next sum (some (ws,next)) [.due idx,.balance idx]
  | fail (now : due m a idx ≤ epoch a) (pos : sum.toNat < balance m a idx)
      (last : next.toNat = 2^64-1) : Select m a idx ws next sum none [.due idx,.balance idx,.check]
  | make (now : due m a idx ≤ epoch a) (pos : sum.toNat < balance m a idx)
      (fit : next.toNat+1 < 2^64) :
      Select m a idx ws next sum
        (some (ws.push (pay m a idx next (remaining m a idx sum)),next+1))
        (.due idx :: .balance idx :: .check :: stores idx ws.size)

inductive Turn (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) (next : UInt64) :
    Choice → Tape → Prop
  | fail {l} (bad : Total m a idx ws none l) : Turn m a idx ws next none l
  | ok {v y l r} (ok : Total m a idx ws (some v) l) (pick : Select m a idx ws next v y r) :
      Turn m a idx ws next y (l++r)

variable {result : Choice} {log : Tape} {batch : Batch}

theorem positive : 0 < remaining m a idx sum ↔ sum.toNat < balance m a idx := by
  rw [UInt64.lt_iff_toNat_lt,remainingNat]
  change (0 : Nat) < _ ↔ _
  omega

theorem Select.value (h : Select m a idx ws next sum result log) :
    issue m a idx ws next sum = output result := by
  unfold issue
  simp only [positive]
  have one : (1 : UInt64).toNat = 1 := rfl
  cases h with
  | later early => rw [ite_eq_right (by omega)];rfl
  | empty _ low => rw [ite_eq_right (by omega)];rfl
  | fail now pos last =>
    rw [ite_eq_left ⟨now,pos⟩,appendWithdrawal,addChecked,one,ite_eq_right (by omega)]
    rfl
  | make now pos fit =>
    rw [ite_eq_left ⟨now,pos⟩,appendWithdrawal,addChecked,one,ite_eq_left fit]
    rfl

theorem Turn.value (h : Turn m a idx ws next result log) :
    record m a idx ws next = output result := by
  unfold record
  cases h with
  | fail bad => rw [bad.value];rfl
  | ok ok pick => rw [ok.value,checked,Except.bind];exact pick.value

theorem Turn.size (h : Turn m a idx ws next (some batch) log) :
    batch.1.size ≤ ws.size+1 := by
  cases h with
  | ok _ pick => cases pick <;> simp

theorem turnExists (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) (next : UInt64) :
    ∃ result log, Turn m a idx ws next result log := by
  obtain ⟨_|sum,_,t⟩ := totalExists m a idx ws
  · exact ⟨_,_,.fail t⟩
  by_cases now : due m a idx ≤ epoch a
  · by_cases pos : sum.toNat < balance m a idx
    · by_cases fit : next.toNat+1 < 2^64
      · exact ⟨_,_,.ok t (.make now pos fit)⟩
      have := next.toNat_lt
      exact ⟨_,_,.ok t (.fail now pos (by omega))⟩
    · exact ⟨_,_,.ok t (.empty now (Nat.le_of_not_lt pos))⟩
  · exact ⟨_,_,.ok t (.later (Nat.lt_of_not_ge now))⟩

theorem loopTurn (room : ws.size+a.used < limit a) (hi : idx < a.builders) :
    loop m a (n+1) ws next idx k =
      (liftAccessor (record m a idx ws next)).bind fun z =>
        loop m a n z.1 z.2 (advance idx a.builders) (k+1) := by
  rw [loop,ite_eq_right (show ¬limit a ≤ a.used+ws.size by omega),ite_eq_right (Nat.not_le.mpr hi)]
  unfold record issue
  cases withdrawn m a idx ws with
  | error => rfl
  | ok v =>
    simp only [liftAccessor,Except.mapError,bind,Except.bind,pure,Except.pure]
    split <;> rfl

end Lantern.Proofs.GetBuildersSweepWithdrawals
