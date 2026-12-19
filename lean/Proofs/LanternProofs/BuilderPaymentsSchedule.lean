import LanternProofs.BuilderPaymentsArithmetic

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


inductive Block where
  | room | scratch | init | test | activation (i : Nat) | exit (i : Nat) | sum (i : Nat)
  | commit | next | floor | raise | scale | divide | window | weight (i : Nat)
  | take0 (i : Nat) | put0 (k : Nat) | take1 (i : Nat) | put1 (k : Nat) | take2 (i : Nat)
  | put2 (k : Nat) | take3 (i : Nat) | put3 (k : Nat) | take4 (i : Nat) | put4 (k : Nat)
  | advance | bump | count | prepare | read (i : Nat) | write (i : Nat) | clear (i : Nat)
  | rotate | done | invalid | short

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .activation i | .exit i | .sum i => i < a.validators
  | .weight i | .take0 i | .take1 i | .take2 i | .take3 i | .take4 i => i < slots a
  | .put0 k | .put1 k | .put2 k | .put3 k | .put4 k => sufficient a ∧ k < slots a
  | .count => sufficient a
  | .read i | .write i | .clear i => i < 7*slots a
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]




def rotation : Nat → Nat → Tape
  | 0, _ => [.done]
  | n+1, i => .read i :: .write i :: .clear i :: .rotate :: rotation n (i+1)

def copying (i k : Nat) : Tape :=
  [.take0 i,.put0 k,.take1 i,.put1 k,.take2 i,.put2 k,.take3 i,.put3 k,.take4 i,.put4 k,.advance]

def releasesAt (a : Args) : Nat → Nat → Tape
  | 0, _ => .count :: .prepare :: rotation (7*slots a) 0
  | n+1, i => .weight i :: (if weight a i < quorum a then [] else copying i (indices a i).length)
    ++ (.bump :: releasesAt a n (i+1))

def settle (a : Args) : Tape :=
  .floor :: (if 1000000000 ≤ total a then [] else [.raise]) ++
    (.scale :: .divide :: .window :: releasesAt a (slots a) 0)

def scan (a : Args) : Nat → Nat → Nat → Tape
  | 0, _, _ => .test :: settle a
  | n+1, i, acc =>
    .test :: .activation i ::
      if current a < (a.activation i).toNat then .next :: scan a n (i+1) acc
      else .exit i :: if (a.exitEpoch i).toNat ≤ current a then .next :: scan a n (i+1) acc
      else .sum i :: if 2^64 ≤ acc+(a.effective i).toNat then [.invalid]
        else .commit :: .next :: scan a n (i+1) (acc+(a.effective i).toNat)

def routePlan (a : Args) : Tape :=
  .room :: if room a < 40*slots a then [.short] else
    .scratch :: if a.capacity < need a then [.short] else .init :: scan a a.validators 0 0

inductive EndAt where
  | done | invalid | short

def lastFor (a : Args) : EndAt := if 2^64 ≤ total a then .invalid else .done

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | go : Schedule a (if sufficient a then lastFor a else .short) (routePlan a)

theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := ⟨_,_,.go⟩

theorem rotationBounds (fuel : i+n = 7*slots a) :
    Allowed a (rotation n i) ∧ (rotation n i).length ≤ 4*n+1 := by
  induction n generalizing i with
  | zero => simp [rotation,Allowed,permitted]
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega)
    simp [rotation,allowHead,permitted,ok]
    omega

theorem releaseBounds (en : sufficient a) (fuel : i+n = slots a) :
    Allowed a (releasesAt a n i) ∧ (releasesAt a n i).length ≤ 13*n+28*slots a+3 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨ok,len⟩ := rotationBounds (a:=a) (Nat.zero_add _)
    simp [releasesAt,allowHead,permitted,en,ok]
    omega
  | succ n ih =>
    have hi : i < slots a := by omega
    have hk := Nat.lt_of_le_of_lt (lengthLe a i) hi
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega)
    rw [releasesAt]
    split <;> simp [copying,allowHead,permitted,hi,hk,en,ok] <;> omega

theorem settleBounds (en : sufficient a) :
    Allowed a (settle a) ∧ (settle a).length ≤ 41*slots a+8 := by
  obtain ⟨ok,len⟩ := releaseBounds en (Nat.zero_add _)
  unfold settle
  split <;> simp [allowHead,permitted,ok] <;> omega

theorem scanBounds (en : sufficient a) (fuel : i+n = a.validators) (acc : Nat) :
    Allowed a (scan a n i acc) ∧ (scan a n i acc).length ≤ 6*n+41*slots a+9 := by
  induction n generalizing i acc with
  | zero =>
    obtain ⟨ok,len⟩ := settleBounds en
    simp [scan,allowHead,permitted,ok]
    omega
  | succ n ih =>
    have hi : i < a.validators := by omega
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega) acc
    obtain ⟨ok',len'⟩ := ih (i:=i+1) (by omega) (acc+(a.effective i).toNat)
    rw [scan]
    (repeat' split) <;> simp [allowHead,permitted,hi,ok,ok',show Allowed a [] by simp [Allowed]] <;> omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    Allowed a path ∧ path.length ≤ 6*a.validators+41*slots a+12 := by
  cases h
  unfold routePlan
  split
  · simp [Allowed,permitted]
  split
  · simp [Allowed,permitted]
  have en : sufficient a := by unfold sufficient;omega
  obtain ⟨ok,len⟩ := scanBounds en (Nat.zero_add _) 0
  simp [allowHead,permitted,ok]
  omega

end Lantern.Proofs.ProcessBuilderPendingPayments
