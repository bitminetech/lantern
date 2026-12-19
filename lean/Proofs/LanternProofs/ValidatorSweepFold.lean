import LanternProofs.ValidatorSweepFinish

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

inductive Block where
  | scratch | limitCheck | init | prep | bound | count | full | valid | start
  | test (prior : Bool) | key (prior : Bool) (j : Nat) | amount (prior : Bool) (j : Nat)
  | step (prior : Bool) | switch
  | balance (idx : Nat) | prefixTest (idx : Nat) | other | due (idx : Nat) | positive | direct
  | cap (idx : Nat) | grow | effectiveTest (idx : Nat) | excess | reduce | check | pay (pos : Nat)
  | address0 (idx pos : Nat) | address1 (idx pos : Nat) | address2 (idx pos : Nat)
  | bump | cycle | wrap | increment
  | done | short | invalid | bad | overflow

abbrev Tape := List Block

inductive Scan (p : Bool) (idx : Nat) : Nat → List Withdrawal → UInt64 → Option UInt64 → Tape → Prop
  | stop {j : Nat} {sum : UInt64} : Scan p idx j [] sum (some sum) [.test p]
  | skip {j : Nat} {w : Withdrawal} {xs : List Withdrawal} {sum : UInt64} {res : Option UInt64} {log : Tape} (ne : w.validatorIndex ≠ named idx)
      (rest : Scan p idx (j+1) xs sum res log) :
      Scan p idx j (w::xs) sum res (.test p :: .key p j :: .step p :: log)
  | take {j : Nat} {w : Withdrawal} {xs : List Withdrawal} {sum : UInt64} {res : Option UInt64} {log : Tape} (eq : w.validatorIndex = named idx) (fit : sum.toNat+w.amount.toNat < 2^64)
      (rest : Scan p idx (j+1) xs (sum+w.amount) res log) :
      Scan p idx j (w::xs) sum res (.test p :: .key p j :: .amount p j :: .step p :: log)
  | fail {j : Nat} {w : Withdrawal} {xs : List Withdrawal} {sum : UInt64} (eq : w.validatorIndex = named idx) (bad : 2^64 ≤ sum.toNat+w.amount.toNat) :
      Scan p idx j (w::xs) sum none [.test p,.key p j,.amount p j]

variable {p : Bool} {res : Option UInt64} {log : Tape}

def checked : Option UInt64 → Except AccessorError UInt64
  | some v => .ok v
  | none => .error (.arith .overflow)

theorem scanExists (p : Bool) (idx j : Nat) (xs : List Withdrawal) (sum : UInt64) :
    ∃ res log, Scan p idx j xs sum res log := by
  induction xs generalizing j sum with
  | nil => exact ⟨_,_,.stop⟩
  | cons w xs ih =>
    by_cases eq : w.validatorIndex = named idx
    · by_cases fit : sum.toNat+w.amount.toNat < 2^64
      · obtain ⟨_,_,h⟩ := ih (j+1) (sum+w.amount)
        exact ⟨_,_,.take eq fit h⟩
      · exact ⟨_,_,.fail eq (Nat.le_of_not_lt fit)⟩
    · obtain ⟨_,_,h⟩ := ih (j+1) sum
      exact ⟨_,_,.skip eq h⟩

theorem Scan.value (s : Scan p idx j xs sum res log) :
    xs.foldlM (add idx) sum = checked res := by
  induction s with
  | stop => rfl
  | skip ne _ ih =>
    rw [List.foldlM_cons,add,ite_eq_right ne]
    exact ih
  | take eq fit _ ih =>
    rw [List.foldlM_cons,add,ite_eq_left eq,addChecked,ite_eq_left fit]
    exact ih
  | fail eq bad =>
    rw [List.foldlM_cons,add,ite_eq_left eq,addChecked,ite_eq_right (Nat.not_lt.mpr bad)]
    rfl

inductive Total (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) :
    Option UInt64 → Tape → Prop
  | failed {l} (first : Scan true idx 0 (prior m a).toList 0 none l) : Total m a idx ws none l
  | both {l r v y} (first : Scan true idx 0 (prior m a).toList 0 (some v) l)
      (second : Scan false idx 0 ws.toList v y r) :
      Total m a idx ws y (l ++ .switch :: r)

theorem Total.value (s : Total m a idx ws res log) : withdrawn m a idx ws = checked res := by
  rw [withdrawn,List.foldlM_append]
  cases s with
  | failed first => rw [first.value];rfl
  | both first second => rw [first.value];exact second.value

theorem totalExists (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) :
    ∃ res log, Total m a idx ws res log := by
  obtain ⟨_|v,_,h⟩ := scanExists true idx 0 (prior m a).toList 0
  · exact ⟨_,_,.failed h⟩
  obtain ⟨_,_,t⟩ := scanExists false idx 0 ws.toList v
  exact ⟨_,_,.both h t⟩

end Lantern.Proofs.GetValidatorsSweepWithdrawals
