import LanternProofs.ConsolidationsArithmetic

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}


inductive Block where
  | init | test | slashed (i : Nat) | future (i : Nat) | alias (i : Nat) | amount (i : Nat)
  | lower | add (i : Nat) | credit (i : Nat) | reload (i : Nat) | debit (i : Nat)
  | next | finish | count | compact | copyTest | readSource (i : Nat) | putSource (j : Nat)
  | readTarget (i : Nat) | putTarget (j : Nat) | bump | done | invalid

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .slashed i | .future i | .alias i | .amount i | .add i | .credit i | .reload i | .debit i
  | .readSource i | .putSource i | .readTarget i | .putTarget i => i < a.count
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]



def shifting : Nat → Nat → Nat → Tape
  | 0, _, _ => [.copyTest,.done]
  | n+1, i, j =>
    .copyTest :: .readSource i :: .putSource j :: .readTarget i :: .putTarget j :: .bump ::
      shifting n (i+1) (j+1)

def close (a : Args) (i : Nat) : Tape :=
  .finish :: if a.count-i = a.count then [.done] else .count :: .compact :: shifting (a.count-i) i 0

def choose (a : Args) (i : Nat) (xs : Array UInt64) : Tape :=
  if effective a i ≤ bal xs (src a i) then [.amount i] else [.amount i,.lower]

def scan (a : Args) : Nat → Nat → Array UInt64 → Tape
  | 0, i, _ => .test :: close a i
  | n+1, i, bs =>
    .test :: .slashed i :: if slashed a i then .next :: scan a n (i+1) bs
    else .future i :: if following a < withdraw a i then close a i
    else .alias i :: if src a i = dst a i then .next :: scan a n (i+1) bs
    else choose a i bs ++ (.add i :: if 2^64 ≤ credit a i bs then [.invalid]
      else .credit i :: .reload i :: .debit i :: .next :: scan a n (i+1) (transferred a i bs))

inductive EndAt where
  | done | invalid

def lastFor (err : Nat) : EndAt := if err = 0 then .done else .invalid

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | go {n err : Nat} {ys : Array UInt64} (hist : Pass a 0 a.balances n ys err) :
      Schedule a (lastFor err) (.init :: scan a a.count 0 a.balances)

theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := by
  obtain ⟨_,_,_,h⟩ := passExists a a.balances (Nat.zero_add _)
  exact ⟨_,_,.go h⟩

theorem shiftBounds (le : j ≤ i) (lim : i+n = a.count) :
    Allowed a (shifting n i j) ∧ (shifting n i j).length ≤ 6*n+2 := by
  induction n generalizing i j with
  | zero => simp [shifting,Allowed,permitted]
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (i:=i+1) (j:=j+1) (by omega) (by omega)
    simp [shifting,allowHead,permitted,ok]
    omega

theorem closeBounds (le : i ≤ a.count) :
    Allowed a (close a i) ∧ (close a i).length ≤ 6*(a.count-i)+5 := by
  unfold close
  split
  · simp [Allowed,permitted]
  · obtain ⟨ok,len⟩ := shiftBounds (a:=a) (Nat.zero_le i) (n:=a.count-i) (by omega)
    simp [allowHead,permitted,ok]
    omega

theorem scanBounds (fuel : i+n = a.count) :
    Allowed a (scan a n i xs) ∧ (scan a n i xs).length ≤ 11*n+6 := by
  induction n generalizing i xs with
  | zero =>
    obtain ⟨ok,len⟩ := closeBounds (a:=a) (i:=i) (by omega)
    simp [scan,allowHead,permitted,ok]
    omega
  | succ n ih =>
    have hi : i < a.count := by omega
    obtain ⟨ok,len⟩ := ih (i:=i+1) (xs:=xs) (by omega)
    obtain ⟨ok',len'⟩ := ih (i:=i+1) (xs:=transferred a i xs) (by omega)
    obtain ⟨okc,lenc⟩ := closeBounds (Nat.le_of_lt hi)
    have ch : Allowed a (choose a i xs) ∧ (choose a i xs).length ≤ 2 := by
      unfold choose
      split <;> simp [Allowed,permitted,hi]
    rw [scan]
    (repeat' split) <;>
      simp [allowHead,allowJoin,permitted,hi,ok,ok',okc,ch.1,show Allowed a [] by simp [Allowed]] <;> omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    Allowed a path ∧ path.length ≤ 11*a.count+7 := by
  cases h
  obtain ⟨ok,len⟩ := scanBounds (a:=a) (xs:=a.balances) (Nat.zero_add _)
  simp [allowHead,permitted,ok]
  omega

end Lantern.Proofs.ProcessPendingConsolidations
