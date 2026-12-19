import LanternProofs.ValidatorSweepTraversal

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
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
  | invalid (enough : need a ≤ a.capacity) (bad : limit a ≤ a.used) :
      Schedule m a .invalid [.scratch,.limitCheck,.invalid]
  | run {r} {ans : Answer} (enough : need a ≤ a.capacity) (valid : a.used < limit a)
      (main : Sweep m a (visits a) #[] (UInt64.ofNat a.first) a.start 0 ans r) :
      Schedule m a (terminal ans) (.scratch :: .limitCheck :: .init :: .prep :: r)

theorem scheduleExists (m : Memory) (a : Args) : ∃ final path, Schedule m a final path := by
  by_cases enough : need a ≤ a.capacity
  · by_cases valid : a.used < limit a
    · obtain ⟨_,_,s⟩ := sweepExists m a _ #[] (UInt64.ofNat a.first) a.start 0 (Nat.zero_add _)
      exact ⟨_,_,.run enough valid s⟩
    · exact ⟨_,_,.invalid enough (Nat.le_of_not_lt valid)⟩
  · exact ⟨_,_,.short (Nat.lt_of_not_ge enough)⟩

variable {path : Tape} {final : EndAt} {ans : Answer}

def permitted (a : Args) : Block → Prop
  | .key p j | .amount p j => j < (if p then a.used else limit a)
  | .due idx | .balance idx | .prefixTest idx | .cap idx | .effectiveTest idx => idx < a.validators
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
    (room : ws.size+a.used < limit a) : Allowed a path ∧ path.length ≤ 64 := by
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
theorem Turn.bounds {result : Choice} (s : Turn m a idx ws next result path)
    (room : ws.size+a.used < limit a) (hi : idx < a.validators) :
    Allowed a path ∧ path.length ≤ 82 := by
  cases s with
  | fail h =>
    obtain ⟨ok,le⟩ := h.bounds room
    exact ⟨ok,by omega⟩
  | ok h pick =>
    obtain ⟨ok,le⟩ := h.bounds room
    have space : ws.size < limit a := by omega
    have cr : Allowed a (credentials m a idx) ∧ (credentials m a idx).length ≤ 3 := by
      unfold credentials
      split <;> simp [Allowed,permitted,hi]
    have th : Allowed a (threshold m a idx) ∧ (threshold m a idx).length ≤ 7 := by
      unfold threshold
      split <;> simp [allowJoin,allowHead,allowEmpty,permitted,hi,cr.1] <;> omega
    cases pick with
    | full _ _ _ _ send | extra _ _ _ _ _ send =>
      cases send <;> simp [stores,allowJoin,allowHead,allowEmpty,permitted,hi,space,ok,cr.1,th.1] <;> omega
    | _ => simp [allowJoin,allowHead,allowEmpty,permitted,hi,space,ok,cr.1,th.1] <;> omega

theorem Sweep.bounds (s : Sweep m a n ws next idx k ans path) :
    Allowed a path ∧ path.length ≤ 90*n+5 := by
  induction s with
  | endMax | endCount | full | bad => simp [Allowed,permitted]
  | overflow room hi step =>
    obtain ⟨ok,le⟩ := step.bounds room hi
    simp [entered,allowHead,allowEmpty,allowJoin,permitted,ok]
    omega
  | more room hi step _ ih =>
    obtain ⟨ok,le⟩ := step.bounds room hi
    obtain ⟨ok',le'⟩ := ih
    unfold advanceSteps
    split <;> simp [entered,allowHead,allowJoin,permitted,ok,ok'] <;> omega

theorem Schedule.bounds (s : Schedule m a final path) :
    Allowed a path ∧ path.length ≤ 90*visits a+9 := by
  cases s with
  | short | invalid => simp [Allowed,permitted]
  | run _ _ main =>
    obtain ⟨ok,le⟩ := main.bounds
    simp [allowHead,permitted,ok]
    omega

end Lantern.Proofs.GetValidatorsSweepWithdrawals
