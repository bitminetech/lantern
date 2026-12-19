import LanternProofs.PartialSweepFold

namespace Lantern.Proofs.GetPendingPartialWithdrawals

open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

abbrev Batch := Array Withdrawal × UInt64
abbrev Choice := Option Batch

def payment (m : Memory) (a : Args) (k idx : Nat) (amount : UInt64) (ws : Array Withdrawal)
    (next : UInt64) : Except TransitionError Batch :=
  if eligible m a idx amount then
    liftAccessor (appendWithdrawal ws next (named idx) (recipient m a idx) (take m a k amount))
  else pure (ws,next)

def issue (m : Memory) (a : Args) (k idx : Nat) (ws : Array Withdrawal) (next sum : UInt64) :
    Except TransitionError Batch := do
  let v ← liftAccessor (remaining m a idx sum)
  payment m a k idx v ws next

def record (m : Memory) (a : Args) (k idx : Nat) (ws : Array Withdrawal) (next : UInt64) :
    Except TransitionError Batch := do
  let v ← liftAccessor (withdrawn m a idx ws)
  issue m a k idx ws next v

def normal {α : Type} : Except TransitionError α → Except TransitionError α
  | .error (.accessor (.arith (.underflow _ _))) => .error (.accessor (.arith .overflow))
  | x => x

theorem postNormal {st : Nat} (ans : Answer) :
    Post m a st b (normal ans) → Post m a st b ans := by
  unfold normal
  split <;> exact id

def output : Choice → Except TransitionError Batch
  | some v => .ok v
  | none => .error (.accessor (.arith .overflow))

def stores (idx pos : Nat) : Tape :=
  [.pay pos,.address0 idx pos,.address1 idx pos,.address2 idx pos,.bump]

def net (m : Memory) (a : Args) (idx : Nat) (sum : UInt64) :=
  UInt64.ofNat (balance m a idx) - sum

def transferPath (m : Memory) (a : Args) (k : Nat) (amount : UInt64) : Tape :=
  [.reduce k] ++ if (amount-32000000000).toNat ≤ requested m a k then [] else [.clip]

inductive Send (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal)
    (next amount : UInt64) : Choice → Tape → Prop
  | fail (last : next.toNat = 2^64-1) : Send m a idx ws next amount none [.check]
  | make (fit : next.toNat+1 < 2^64) :
      Send m a idx ws next amount (some (ws.push (pay m a idx next amount),next+1))
        (.check :: stores idx ws.size)

inductive Select (m : Memory) (a : Args) (k idx : Nat) (ws : Array Withdrawal)
    (next sum : UInt64) : Choice → Tape → Prop
  | under (bad : balance m a idx < sum.toNat) : Select m a k idx ws next sum none [.balance idx]
  | gone (safe : sum.toNat ≤ balance m a idx) (off : exitAt m a idx ≠ 2^64-1) :
      Select m a k idx ws next sum (some (ws,next)) [.balance idx,.exitTest idx]
  | short (safe : sum.toNat ≤ balance m a idx) (live : exitAt m a idx = 2^64-1)
      (low : effective m a idx < 32000000000) :
      Select m a k idx ws next sum (some (ws,next)) [.balance idx,.exitTest idx,.effectiveTest idx]
  | low (safe : sum.toNat ≤ balance m a idx) (live : exitAt m a idx = 2^64-1)
      (ok : 32000000000 ≤ effective m a idx) (small : (net m a idx sum).toNat ≤ 32000000000) :
      Select m a k idx ws next sum (some (ws,next)) [.balance idx,.exitTest idx,.effectiveTest idx,.excess]
  | extra {res log} (safe : sum.toNat ≤ balance m a idx) (live : exitAt m a idx = 2^64-1)
      (ok : 32000000000 ≤ effective m a idx) (more : 32000000000 < (net m a idx sum).toNat)
      (send : Send m a idx ws next (take m a k (net m a idx sum)) res log) :
      Select m a k idx ws next sum res (.balance idx :: .exitTest idx :: .effectiveTest idx :: .excess ::
        (transferPath m a k (net m a idx sum) ++ log))

inductive Turn (m : Memory) (a : Args) (k idx : Nat) (ws : Array Withdrawal) (next : UInt64) :
    Choice → Tape → Prop
  | fail {l} (bad : Total m a idx ws none l) : Turn m a k idx ws next none l
  | ok {v y l r} (ok : Total m a idx ws (some v) l) (pick : Select m a k idx ws next v y r) :
      Turn m a k idx ws next y (l++r)

variable {result : Choice} {log : Tape} {batch : Batch}

theorem netNat (safe : sum.toNat ≤ balance m a idx) :
    (net m a idx sum).toNat = balance m a idx - sum.toNat := by
  have b : (UInt64.ofNat (balance m a idx)).toNat = balance m a idx := WithdrawalAppend.u64exact _ _
  have h : sum ≤ UInt64.ofNat (balance m a idx) := by rw [UInt64.le_iff_toNat_le,b];exact safe
  rw [net,UInt64.toNat_sub_of_le _ _ h,b]

theorem Send.value (h : Send m a idx ws next amount result log) :
    normal (liftAccessor (appendWithdrawal ws next (named idx) (recipient m a idx) amount)) = output result := by
  have one : (1 : UInt64).toNat = 1 := rfl
  cases h with
  | fail last =>
    rw [appendWithdrawal,addChecked,one,ite_eq_right (by omega)]
    rfl
  | make fit =>
    rw [appendWithdrawal,addChecked,one,ite_eq_left fit]
    rfl

theorem issueEq (safe : sum.toNat ≤ balance m a idx) :
    issue m a k idx ws next sum = payment m a k idx (net m a idx sum) ws next := by
  unfold issue remaining EthLib.Base.Uint64.subChecked
  rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le,balance,WithdrawalAppend.u64exact];exact safe)]
  rfl

theorem Select.value (h : Select m a k idx ws next sum result log) :
    normal (issue m a k idx ws next sum) = output result := by
  cases h with
  | under bad =>
    unfold issue remaining EthLib.Base.Uint64.subChecked
    rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le,balance,WithdrawalAppend.u64exact];exact Nat.not_le.mpr bad)]
    rfl
  | gone safe off =>
    rw [issueEq safe,payment,ite_eq_right (fun h => off h.1)]
    rfl
  | short safe _ low =>
    rw [issueEq safe,payment,ite_eq_right (fun h => Nat.not_le.mpr low h.2.1)]
    rfl
  | low safe _ _ small =>
    rw [issueEq safe,payment,ite_eq_right (fun h => Nat.not_lt.mpr small h.2.2)]
    rfl
  | extra safe live ok more send =>
    rw [issueEq safe,payment,ite_eq_left ⟨live,ok,more⟩]
    exact send.value

theorem Turn.value (h : Turn m a k idx ws next result log) :
    normal (record m a k idx ws next) = output result := by
  unfold record
  cases h with
  | fail bad => rw [bad.value];rfl
  | ok ok pick => rw [ok.value];exact pick.value

theorem Turn.size (h : Turn m a k idx ws next (some batch) log) :
    batch.1.size ≤ ws.size+1 := by
  cases h with
  | ok _ pick =>
    cases pick with
    | extra _ _ _ _ send => cases send;simp
    | _ => simp

theorem sendExists (m : Memory) (a : Args) (idx : Nat) (ws : Array Withdrawal) (next amount : UInt64) :
    ∃ res l, Send m a idx ws next amount res l := by
  by_cases fit : next.toNat+1 < 2^64
  · exact ⟨_,_,.make fit⟩
  have := next.toNat_lt
  exact ⟨_,_,.fail (by omega)⟩

theorem turnExists (m : Memory) (a : Args) (k idx : Nat) (ws : Array Withdrawal) (next : UInt64) :
    ∃ result log, Turn m a k idx ws next result log := by
  obtain ⟨_|sum,_,t⟩ := totalExists m a idx ws
  · exact ⟨_,_,.fail t⟩
  by_cases safe : sum.toNat ≤ balance m a idx
  · by_cases live : exitAt m a idx = 2^64-1
    · by_cases ok : 32000000000 ≤ effective m a idx
      · by_cases more : 32000000000 < (net m a idx sum).toNat
        · obtain ⟨_,_,send⟩ := sendExists m a idx ws next (take m a k (net m a idx sum))
          exact ⟨_,_,.ok t (.extra safe live ok more send)⟩
        · exact ⟨_,_,.ok t (.low safe live ok (Nat.le_of_not_lt more))⟩
      · exact ⟨_,_,.ok t (.short safe live (Nat.lt_of_not_ge ok))⟩
    · exact ⟨_,_,.ok t (.gone safe live)⟩
  · exact ⟨_,_,.ok t (.under (Nat.lt_of_not_ge safe))⟩

theorem normalBind {α β : Type} (x : Except TransitionError α) (f : α → Except TransitionError β) :
    normal (x.bind f) = (normal x).bind fun v => normal (f v) := by
  unfold normal
  cases x with
  | ok v => rfl
  | error err =>
    simp only [Except.bind]
    cases err with
    | accessor err =>
      cases err with
      | arith err => cases err <;> rfl
      | _ => rfl
    | _ => rfl

theorem loopTurn (room : ws.size+a.used < bound a) (time : readyAt m a k ≤ epoch a)
    (hi : target m a k < a.validators) :
    normal (loop m a (n+1) ws next k) =
      (normal (record m a k (target m a k) ws next)).bind fun z =>
        normal (loop m a n z.1 z.2 (k+1)) := by
  rw [← normalBind,loop,ite_eq_right (by omega : ¬(epoch a < readyAt m a k ∨ bound a ≤ a.used+ws.size))]
  simp only [ite_eq_right (Nat.not_le.mpr hi)]
  unfold record issue
  cases withdrawn m a (target m a k) ws with
  | error => rfl
  | ok v =>
    simp only [liftAccessor,Except.mapError,bind,Except.bind]
    cases remaining m a (target m a k) v with
    | error => rfl
    | ok bal =>
      simp only [payment,liftAccessor,Except.mapError]
      split <;> rfl

end Lantern.Proofs.GetPendingPartialWithdrawals
