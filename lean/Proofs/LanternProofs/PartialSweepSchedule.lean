import LanternProofs.PartialSweepTraversal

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

inductive EndAt where
  | short | invalid | bad | overflow | done

def terminal : Answer → EndAt
  | .ok _ => .done
  | .error (.accessor (.indexOutOfRange _)) => .bad
  | _ => .overflow

inductive Schedule (m : Memory) (a : Args) : EndAt → Tape → Prop
  | short (low : a.capacity < need a) : Schedule m a .short [.scratch,.short]
  | invalid (enough : need a ≤ a.capacity) (bad : limit a < a.used) :
      Schedule m a .invalid [.scratch,.limitCheck,.invalid]
  | run {r} {ans : Answer} (enough : need a ≤ a.capacity) (valid : a.used ≤ limit a)
      (main : Sweep m a (visits a) #[] (UInt64.ofNat a.first) 0 ans r) :
      Schedule m a (terminal ans) (.scratch :: .limitCheck :: .init :: .prep :: r)

theorem scheduleExists (m : Memory) (a : Args) : ∃ final path, Schedule m a final path := by
  by_cases enough : need a ≤ a.capacity
  · by_cases valid : a.used ≤ limit a
    · obtain ⟨_,_,s⟩ := sweepExists m a _ #[] (UInt64.ofNat a.first) 0
      exact ⟨_,_,.run enough valid s⟩
    · exact ⟨_,_,.invalid enough (Nat.lt_of_not_ge valid)⟩
  · exact ⟨_,_,.short (Nat.lt_of_not_ge enough)⟩

variable {path : Tape} {final : EndAt} {ans : Answer}

def permitted (a : Args) : Block → Prop
  | .key p j | .amount p j => j < (if p then a.used else limit a)
  | .due k | .valid k | .reduce k => k < a.queued
  | .balance idx | .exitTest idx | .effectiveTest idx => idx < a.validators
  | .pay pos => pos < limit a
  | .address0 idx pos | .address1 idx pos | .address2 idx pos =>
      idx < a.validators ∧ pos < limit a
  | _ => True

def Allowed (a : Args) (l : Tape) := ∀ q ∈ l, permitted a q

theorem allowJoin (a : Args) (l r : Tape) : Allowed a (l++r) ↔ Allowed a l ∧ Allowed a r := by
  exact ⟨fun h => ⟨fun q hq => h _ (List.mem_append_left _ hq),fun q hq => h _ (List.mem_append_right _ hq)⟩,
    fun h q hq => (List.mem_append.mp hq).elim (h.1 q) (h.2 q)⟩

theorem allowHead (a : Args) (q : Block) (l : Tape) :
    Allowed a (q::l) ↔ permitted a q ∧ Allowed a l := by simp [Allowed]

theorem allowEmpty (a : Args) : Allowed a [] := by simp [Allowed]

theorem Scan.bounds {p : Bool} {y : Option UInt64}
    (s : Scan p idx j xs sum y path) (h : j+xs.length ≤ if p then a.used else limit a) :
    Allowed a path ∧ path.length ≤ 4*xs.length+1 := by
  induction s with
  | stop => simp [Allowed,permitted]
  | skip _ _ ih | take _ _ _ ih =>
    simp only [List.length_cons] at h
    obtain ⟨allow,len⟩ := ih (by omega)
    simp [Allowed,permitted] at allow ⊢
    exact ⟨⟨by omega,allow⟩,by omega⟩
  | fail =>
    simp only [List.length_cons] at h
    simp [Allowed,permitted]
    omega

theorem Total.bounds {y : Option UInt64} (s : Total m a idx ws y path)
    (room : ws.size+a.used ≤ limit a) : Allowed a path ∧ path.length ≤ 64 := by
  have := params a
  cases s with
  | failed first =>
    obtain ⟨allow,len⟩ := first.bounds (a:=a) (by simp [priorSize])
    simp only [Array.length_toList,priorSize] at len
    exact ⟨allow,by omega⟩
  | both first second =>
    obtain ⟨l,hl⟩ := first.bounds (a:=a) (by simp [priorSize])
    obtain ⟨r,hr⟩ := second.bounds (a:=a) (by simp;omega)
    simp only [Array.length_toList,priorSize] at hl hr
    simp [allowJoin,allowHead,permitted]
    exact ⟨⟨l,r⟩,by omega⟩

set_option linter.unusedSimpArgs false in
theorem Turn.bounds {result : Choice} (s : Turn m a k idx ws next result path)
    (room : ws.size+a.used < limit a) (hi : idx < a.validators) (hk : k < a.queued) :
    Allowed a path ∧ path.length ≤ 82 := by
  cases s with
  | fail h =>
    obtain ⟨ok,le⟩ := h.bounds (Nat.le_of_lt room)
    exact ⟨ok,by omega⟩
  | ok h pick =>
    obtain ⟨ok,le⟩ := h.bounds (Nat.le_of_lt room)
    have space : ws.size < limit a := by omega
    cases pick with
    | extra _ _ _ _ send =>
      unfold transferPath
      split <;> cases send <;> simp [stores,allowJoin,allowHead,allowEmpty,permitted,hi,space,ok,hk] <;> omega
    | _ => simp [allowJoin,allowHead,allowEmpty,permitted,hi,ok] <;> omega

theorem Sweep.bounds (s : Sweep m a n ws next k ans path) (fuel : k+n = a.queued) :
    Allowed a path ∧ path.length ≤ 92*n+6 := by
  induction s with
  | done | portionFull | full => simp [Allowed,permitted]
  | future | bad => simp [Allowed,permitted] <;> omega
  | overflow room _ hi step =>
    obtain ⟨ok,le⟩ := step.bounds (by unfold bound at room;omega) hi (by omega)
    simp [entered,allowHead,allowEmpty,allowJoin,permitted,ok]
    omega
  | more room _ hi step _ ih =>
    obtain ⟨ok,le⟩ := step.bounds (by unfold bound at room;omega) hi (by omega)
    obtain ⟨ok',le'⟩ := ih (by omega)
    simp [entered,allowHead,allowJoin,permitted,ok,ok']
    omega

theorem Schedule.bounds (s : Schedule m a final path) :
    Allowed a path ∧ path.length ≤ 92*visits a+10 := by
  cases s with
  | short | invalid => simp [Allowed,permitted]
  | run _ _ main =>
    obtain ⟨ok,le⟩ := main.bounds (Nat.zero_add _)
    simp [allowHead,permitted,ok]
    omega

end Lantern.Proofs.GetPendingPartialWithdrawals
