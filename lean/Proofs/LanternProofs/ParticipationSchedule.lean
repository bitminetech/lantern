import LanternProofs.ParticipationMemory

namespace Lantern.Proofs.GetUnslashedParticipatingIndices

open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Reference.ForkDataRoot (Wrote)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

variable {m b c d : Memory} {a : Args} {p i j k n : Nat} {xs : List UInt64}


inductive Block where
  | room | scratch | epoch | zero | previous | prev | cur | init | beginScan | test
  | activation (i : Nat) | exitCheck (i : Nat) | slashed (i : Nat) | flag (i : Nat)
  | emit (j : Nat) | bump | next | finish | done | short | invalid

abbrev Tape := List Block

def permitted (a : Args) : Block → Prop
  | .activation i | .exitCheck i | .slashed i | .flag i => i < a.validators
  | .emit j => extent a ≤ a.room ∧ j < a.validators
  | .init | .finish => extent a ≤ a.room
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ x ∈ l, permitted a x

theorem allowHead (a : Args) (x : Block) (l : Tape) :
    Allowed a (x::l) ↔ permitted a x ∧ Allowed a l := by simp [Allowed]

theorem allowJoin (a : Args) (l r : Tape) :
    Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by simp [Allowed,or_imp,forall_and]

def check (m : Memory) (a : Args) (i : Nat) : Tape :=
  [.activation i] ++ if a.epoch < activation m a i then [] else
    [.exitCheck i] ++ if exitAt m a i ≤ a.epoch then [] else
      [.slashed i] ++ if slashed m a i ≠ 0 then [] else [.flag i]

def picked (m : Memory) (a : Args) (i : Nat) := active m a i && eligible m a i

def scan (m : Memory) (a : Args) : Nat → Nat → Nat → Tape
  | 0, _, _ => [.test,.finish,.done]
  | n+1, i, j =>
    .test :: (check m a i ++ if picked m a i then
      .emit j :: .bump :: .next :: scan m a n (i+1) (j+1)
    else .next :: scan m a n (i+1) j)

theorem indicesStep : indices m a i (n+1) =
    if picked m a i then UInt64.ofNat i :: indices m a (i+1) n else indices m a (i+1) n := by
  unfold indices picked
  rw [List.range'_succ,List.filter_cons]
  cases active m a i <;> cases e : eligible m a i <;> simp [e]

theorem indicesBound : (indices m a i n).length ≤ n := by
  unfold indices
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) (by simp))

inductive EndAt where
  | done | short | invalid

inductive Schedule (m : Memory) (a : Args) : EndAt → Tape → Prop
  | roomFail (bad : a.room < extent a) : Schedule m a .short [.room,.short]
  | short (room : extent a ≤ a.room) (bad : a.capacity < need a) :
      Schedule m a .short [.room,.scratch,.short]
  | zero (en : enough a) (ne : a.epoch ≠ current a) (hz : current a = 0) :
      Schedule m a .invalid [.room,.scratch,.epoch,.zero,.invalid]
  | invalid (en : enough a) (ne : a.epoch ≠ current a) (nz : current a ≠ 0) (old : a.epoch ≠ current a-1) :
      Schedule m a .invalid [.room,.scratch,.epoch,.zero,.previous,.invalid]
  | cur (en : enough a) (yes : a.epoch = current a) :
      Schedule m a .done (.room :: .scratch :: .epoch :: .cur :: .init :: .beginScan :: scan m a a.validators 0 0)
  | prev (en : enough a) (ne : a.epoch ≠ current a) (nz : current a ≠ 0) (old : a.epoch = current a-1) :
      Schedule m a .done (.room :: .scratch :: .epoch :: .zero :: .previous :: .prev :: .init :: .beginScan ::
        scan m a a.validators 0 0)

theorem scheduleExists (m : Memory) (a : Args) : ∃ last path, Schedule m a last path := by
  by_cases room : extent a ≤ a.room
  · by_cases ready : need a ≤ a.capacity
    · have en : enough a := ⟨room,ready⟩
      by_cases yes : a.epoch = current a
      · exact ⟨_,_,.cur en yes⟩
      by_cases hz : current a = 0
      · exact ⟨_,_,.zero en yes hz⟩
      by_cases old : a.epoch = current a - 1
      · exact ⟨_,_,.prev en yes hz old⟩
      · exact ⟨_,_,.invalid en yes hz old⟩
    · exact ⟨_,_,.short room (Nat.lt_of_not_ge ready)⟩
  · exact ⟨_,_,.roomFail (Nat.lt_of_not_ge room)⟩

theorem scanBounds (room : extent a ≤ a.room) (hi : i+n = a.validators) (le : j ≤ i) :
    Allowed a (scan m a n i j) ∧ (scan m a n i j).length ≤ 8*n+3 := by
  induction n generalizing i j with
  | zero => simp [scan,Allowed,permitted,room]
  | succ n ih =>
    have lt : i < a.validators := by omega
    have hc : Allowed a (check m a i) ∧ (check m a i).length ≤ 4 := by
      unfold check
      by_cases h : a.epoch < activation m a i <;> by_cases x : exitAt m a i ≤ a.epoch <;>
        by_cases y : slashed m a i = 0 <;> simp [h,x,y,Allowed,permitted,lt]
    rw [scan]
    split
    · obtain ⟨ok,len⟩ := ih (i:=i+1) (j:=j+1) (by omega) (by omega)
      simp [allowHead,allowJoin,permitted,room,hc.1,ok]
      omega
    · obtain ⟨ok,len⟩ := ih (i:=i+1) (j:=j) (by omega) (by omega)
      simp [allowHead,allowJoin,permitted,hc.1,ok]
      omega

theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule m a last path) :
    Allowed a path ∧ path.length ≤ 8*a.validators+11 := by
  cases h with
  | cur en _ | prev en _ _ _ =>
    obtain ⟨ok,len⟩ := scanBounds (m:=m) en.1 (Nat.zero_add _) (Nat.le_refl 0)
    simp [allowHead,permitted,en.1,ok]
    omega
  | _ => simp [Allowed,permitted] <;> omega

end Lantern.Proofs.GetUnslashedParticipatingIndices
