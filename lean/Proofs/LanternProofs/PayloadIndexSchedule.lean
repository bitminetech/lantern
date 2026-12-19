import LanternProofs.PayloadIndexArithmetic

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


inductive Block where
  | room | fork | window | setup | load (j : Nat)
  | test (j k : Nat) | append (j k : Nat) | next (j k : Nat) | bump (j : Nat)
  | header | length | first (i : Nat) | second (i : Nat) | third (i : Nat) | rotate (i : Nat)
  | tail | short | invalid

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .load j => j < groups a.preset
  | .append j k => sufficient a ∧ available a ∧ j < groups a.preset ∧ k < bits a.preset ∧
      chosen a (pos a j k) = true
  | .header | .length => sufficient a ∧ available a
  | .first i | .second i | .third i => sufficient a ∧ available a ∧ i < 6
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]





inductive EndAt where
  | sort | invalid | short

def scan (a : Args) (j : Nat) : Nat → Nat → Tape
  | 0,_ => []
  | n+1,k => .test j k :: if chosen a (pos a j k) ≠ true then .next j k :: scan a j n (k+1)
      else .append j k :: .next j k :: scan a j n (k+1)

def collect (a : Args) : Nat → Nat → Tape
  | 0,_ => []
  | n+1,j => [.load j] ++ (scan a j (bits a.preset) 0 ++ (.bump j :: collect a n (j+1)))

def moveWords : Nat → Nat → Tape
  | 0,_ => []
  | n+1,i => .first i :: .second i :: .third i :: .rotate i :: moveWords n (i+1)

def successful (a : Args) : Tape := [.room,.fork,.window,.setup] ++
  (collect a (groups a.preset) 0 ++ ([.header,.length] ++ (moveWords 6 0 ++ [.tail])))

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | small (no : a.capacity < need a) : Schedule a .short [.room,.short]
  | early (en : sufficient a) (low : epoch a < a.forkEpoch) :
      Schedule a .invalid [.room,.fork,.invalid]
  | stale (en : sufficient a) (late : a.forkEpoch ≤ epoch a) (out : ¬rangeOk a) :
      Schedule a .invalid [.room,.fork,.window,.invalid]
  | sort (en : sufficient a) (hit : available a) : Schedule a .sort (successful a)

theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := by
  by_cases en : sufficient a
  · by_cases low : epoch a < a.forkEpoch
    · exact ⟨_,_,.early en low⟩
    by_cases ok : rangeOk a
    · exact ⟨_,_,.sort en ⟨Nat.le_of_not_lt low,ok⟩⟩
    exact ⟨_,_,.stale en (Nat.le_of_not_lt low) ok⟩
  exact ⟨_,_,.small (Nat.lt_of_not_ge en)⟩

theorem scanBounds (en : sufficient a) (hit : available a) (hj : j < groups a.preset)
    (fuel : k+n = bits a.preset) : Allowed a (scan a j n k) ∧ (scan a j n k).length ≤ 3*n := by
  induction n generalizing k with
  | zero => simp [scan,Allowed]
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (k:=k+1) (by omega)
    rw [scan]
    have hk : k < bits a.preset := by omega
    by_cases yes : chosen a (pos a j k) = true
    · rw [ite_eq_right (fun h => h yes)]
      simp only [allowHead,permitted,List.length_cons,true_and,ok,en,hit,hj,hk,yes]
      omega
    · rw [ite_eq_left yes]
      simp only [allowHead,permitted,List.length_cons,true_and,ok]
      omega

theorem collectBounds (en : sufficient a) (hit : available a)
    (fuel : j+n = groups a.preset) : Allowed a (collect a n j) ∧ (collect a n j).length ≤ 194*n := by
  induction n generalizing j with
  | zero => simp [collect,Allowed]
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (j:=j+1) (by omega)
    have hj : j < groups a.preset := by omega
    obtain ⟨valid,small⟩ := scanBounds en hit hj (k:=0) (n:=bits a.preset) (by omega)
    have := sizes a
    rw [collect]
    simp only [allowJoin,allowHead,permitted,List.length_append,List.length_cons,List.length_nil,
      ok,hj,valid,true_and]
    simp [Allowed]
    omega

theorem moveBounds (en : sufficient a) (hit : available a)
    (fuel : i+n = 6) : Allowed a (moveWords n i) ∧ (moveWords n i).length ≤ 4*n := by
  induction n generalizing i with
  | zero => simp [moveWords,Allowed]
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (i:=i+1) (by omega)
    rw [moveWords]
    simp only [allowHead,permitted,List.length_cons,ok,en,hit,true_and,show i < 6 by omega]
    omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    Allowed a path ∧ path.length ≤ 1600 := by
  cases h with
  | sort en hit =>
    obtain ⟨c,cl⟩ := collectBounds en hit (j:=0) (n:=groups a.preset) (by omega)
    obtain ⟨v,vl⟩ := moveBounds en hit (i:=0) (n:=6) rfl
    have := sizes a
    simp only [successful,allowJoin,allowHead,permitted,List.length_append,List.length_cons,List.length_nil,
      c,v,en,hit,true_and]
    simp [Allowed]
    omega
  | _ => simp [permitted,Allowed]

theorem posEnd (a : Args) (j : Nat) : pos a j (bits a.preset) = pos a (j+1) 0 := by
  simp [pos,Nat.succ_mul]

theorem posDone (a : Args) : pos a (groups a.preset) 0 = count a.preset := by
  have := sizes a
  unfold pos
  omega

end Lantern.Proofs.GetIndexedPayloadAttestation
