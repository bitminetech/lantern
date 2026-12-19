import LanternProofs.InactivityArithmetic

namespace Lantern.Proofs.ProcessInactivityUpdates

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open EthLib.Consensus (Validator Config TransitionError AccessorError getCurrentEpoch getPreviousEpoch
  getUnslashedParticipatingIndices getActiveValidatorIndicesChecked getValidator hasFlag
  markIndices isActiveValidator liftArith liftAccessor getEligibleValidatorIndices
  getFinalityDelay isInInactivityLeak nextInactivityScore updateInactivityScore processInactivityUpdates)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {cfg : Config} {p n i j k : Nat}


inductive Block where
  | room | genesis | final | invalidTime | delay | rate | init | test
  | activation (i : Nat) | exitCheck (i : Nat) | slashed (i : Nat) | flag (i : Nat)
  | hit (i : Nat) | dec | inactive (i : Nat) | withdraw (i : Nat)
  | miss | add (i : Nat) | advance | checkHit | recover | clamp | sub | store (i : Nat)
  | next | done | short | invalid

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .activation i | .exitCheck i | .slashed i | .flag i | .hit i | .inactive i | .withdraw i
  | .add i | .store i => i < a.validators
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]


def retired (a : Args) (i : Nat) : Tape :=
  if slashed a i then [.inactive i,.withdraw i] else [.inactive i]

def check (a : Args) (i : Nat) : Tape :=
  .activation i :: if current a ≤ activation a i then retired a i else
    .exitCheck i :: if exitAt a i < current a then retired a i else
      .slashed i :: if slashed a i then [] else [.flag i]

def changeScore (a : Args) (i : Nat) : Tape :=
  if hit a i then
    .hit i :: if (a.scores i).toNat = 0 then [.checkHit] else [.dec,.checkHit]
  else .miss :: if biasPtr a = 0 then [] else
    .add i :: if 2^64 ≤ scored a i then [] else [.advance]

def writeScore (a : Args) (i : Nat) : Tape :=
  [.recover, if recovery a ≤ scored a i then .sub else .clamp, .store i]

def visit (a : Args) (i : Nat) : Tape :=
  if eligible a i then changeScore a i ++ (if bad a i then [] else writeScore a i) else []

inductive EndAt where
  | done | short | invalid

inductive Scan (a : Args) : Nat → EndAt → Tape → Prop
  | done : Scan a a.validators .done [.test,.done]
  | fail {i : Nat} (lt : i < a.validators) (err : bad a i) :
      Scan a i .invalid (.test :: (check a i ++ (visit a i ++ [.invalid])))
  | more {i : Nat} {last : EndAt} {l : Tape} (lt : i < a.validators) (ok : ¬bad a i)
      (tail : Scan a (i+1) last l) :
      Scan a i last (.test :: (check a i ++ (visit a i ++ (.next :: l))))

theorem scanExists (a : Args) (fuel : i+n = a.validators) : ∃ last l, Scan a i last l := by
  induction n generalizing i with
  | zero =>
    rw [show i = a.validators by omega]
    exact ⟨_,_,.done⟩
  | succ n ih =>
    by_cases bad : bad a i
    · exact ⟨_,_,.fail (by omega) bad⟩
    obtain ⟨_,_,rest⟩ := ih (i:=i+1) (by omega)
    exact ⟨_,_,.more (by omega) bad rest⟩

def setup (a : Args) : Tape :=
  .final :: if a.finalized.toNat < current a then
    .delay :: if a.finalized.toNat+5 < current a then [] else [.rate]
  else [.invalidTime]

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | short (low : a.capacity < need a) : Schedule a .short [.room,.short]
  | zero (en : need a ≤ a.capacity) (hz : current a = 0) :
      Schedule a .done [.room,.genesis,.done]
  | go {last : EndAt} {l : Tape} (en : need a ≤ a.capacity) (nz : current a ≠ 0)
      (scan : Scan a 0 last l) :
      Schedule a last (.room :: .genesis :: (setup a ++ (.init :: l)))

theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := by
  by_cases ready : need a ≤ a.capacity
  · by_cases hz : current a = 0
    · exact ⟨_,_,.zero ready hz⟩
    obtain ⟨_,_,scan⟩ := scanExists a (Nat.zero_add _)
    exact ⟨_,_,.go ready hz scan⟩
  · exact ⟨_,_,.short (Nat.lt_of_not_ge ready)⟩

theorem checkBounds (hi : i < a.validators) :
    Allowed a (check a i) ∧ (check a i).length ≤ 4 := by
  unfold check retired
  (repeat' split) <;> simp [Allowed,permitted,hi]

theorem visitBounds (hi : i < a.validators) :
    Allowed a (visit a i) ∧ (visit a i).length ≤ 6 := by
  have c : Allowed a (changeScore a i) ∧ (changeScore a i).length ≤ 3 := by
    unfold changeScore
    (repeat' split) <;> simp [Allowed,permitted,hi]
  have w : Allowed a (writeScore a i) ∧ (writeScore a i).length = 3 := by
    unfold writeScore
    split <;> simp [Allowed,permitted,hi]
  unfold visit
  (repeat' split) <;> simp [allowJoin,c.1,w.1,w.2,show Allowed a [] by simp [Allowed]] <;> omega

theorem Scan.bounds {last : EndAt} {l : Tape} (h : Scan a i last l) :
    Allowed a l ∧ l.length ≤ 12*(a.validators-i)+2 := by
  induction h with
  | done => simp [Allowed,permitted]
  | fail lt _ =>
    obtain ⟨c,len⟩ := checkBounds lt
    obtain ⟨v,sz⟩ := visitBounds lt
    simp [allowHead,allowJoin,c,v,permitted,show Allowed a [] by simp [Allowed]]
    omega
  | more lt _ _ ih =>
    obtain ⟨c,len⟩ := checkBounds lt
    obtain ⟨v,sz⟩ := visitBounds lt
    simp [allowHead,allowJoin,c,v,ih.1,permitted]
    omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    Allowed a path ∧ path.length ≤ 12*a.validators+8 := by
  cases h with
  | go _ _ scan =>
    obtain ⟨ok,len⟩ := scan.bounds
    have b : Allowed a (setup a) ∧ (setup a).length ≤ 3 := by
      unfold setup
      (repeat' split) <;> simp [Allowed,permitted]
    simp [allowHead,allowJoin,b.1,permitted,ok]
    omega
  | _ => simp [Allowed,permitted] <;> omega

end Lantern.Proofs.ProcessInactivityUpdates
