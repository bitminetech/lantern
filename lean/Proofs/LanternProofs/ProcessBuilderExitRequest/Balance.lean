import LanternProofs.ProcessBuilderExitRequest.Path

namespace Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open EthLib.Consensus (Builder BuilderPendingWithdrawal BuilderPendingPayment findBuilderByPubkey
  processBuilderExitRequest getBuilder isActiveBuilder getCurrentEpoch getPendingBalanceToWithdrawForBuilder
  initiateBuilderExit pendingBuilderTotal owedBy liftAccessor liftArith FAR_FUTURE_EPOCH)
open EthLib.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
variable {m b c : Memory} {a : Args} {i j k p q n acc : Nat}

def outcome (a : Args) (i owed : Nat) : Outcome :=
  if owed < cap then
    if owed = 0 then
      if deadline a < cap then .update i (deadline a) else .overflow
    else .unchanged
  else .overflow

theorem balanceEnd (hi : i < a.size) (lt : acc < cap) :
    Reaches a (outcome a i acc) (.balance i acc) 3 := by
  rw [outcome,ite_eq_left lt]
  apply before (n:=2)
  · exact ⟨hi,lt⟩
  rw [next]
  split
  · apply before (n:=1)
    · exact hi
    rw [next]
    split
    · rename_i le
      exact ⟨_,.step ⟨hi,le⟩ .stop,by simp⟩
    · exact invalid a
  · exact (valid a).weaken (by decide)

def phase (a : Args) (pay : Bool) (i j acc : Nat) : Block :=
  if pay then if j = length a then .balance i acc else .owner true i j acc
  else .queue i j acc

def tailSum (a : Args) (i : Nat) (pay : Bool) :=
  if pay then 0 else sum a i true 0 (length a)

theorem walkList {pay : Bool} {bound : Nat} (hi : i < a.size) (hacc : acc < cap)
    (fuel : j+n = limit a pay)
    (finish : ∀ t, t < cap → Reaches a (outcome a i (t+tailSum a i pay))
      (phase a pay i (limit a pay) t) bound) :
    Reaches a (outcome a i (acc+sum a i pay j n+tailSum a i pay))
      (phase a pay i j acc) (4*n+bound) := by
  induction n generalizing j acc with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst j
    simpa [sum] using finish acc hacc
  | succ n ih =>
    have enough : j < limit a pay := by omega
    have rest : ∀ t, t < cap →
        Reaches a (outcome a i (t+sum a i pay (j+1) n+tailSum a i pay))
          (.bump pay i j t) (4*n+bound+1) := by
      intro t ht
      apply before
      · exact ⟨hi,enough,ht⟩
      have go := ih (j:=j+1) ht (by omega)
      cases pay <;> simpa [next,phase] using go
    have owner : Reaches a (outcome a i (acc+sum a i pay j (n+1)+tailSum a i pay))
        (.owner pay i j acc) (4*n+bound+3) := by
      apply before (n:=4*n+bound+2)
      · exact ⟨hi,enough,hacc⟩
      rw [next,sumNext,amount]
      split
      · apply before
        · exact ⟨hi,enough,hacc⟩
        rw [next,← Nat.add_assoc acc]
        split
        · rename_i small
          exact rest _ small
        · rename_i large
          rw [outcome,ite_eq_right (by omega)]
          exact (invalid a).weaken (by omega)
      · rw [Nat.zero_add]
        exact (rest acc hacc).weaken (by omega)
    cases pay
    · have h : j < a.count := enough
      change Reaches a _ (.queue i j acc) _
      apply Reaches.weaken (n:=4*n+bound+3+1) _ (by omega)
      apply before
      · exact ⟨hi,Nat.le_of_lt h,hacc⟩
      rw [next,ite_eq_right (Nat.ne_of_lt h)]
      exact owner
    · have h : j < length a := enough
      rw [phase,ite_eq_left rfl,ite_eq_right (Nat.ne_of_lt h)]
      exact owner.weaken (by omega)

def feeBound (a : Args) := 4*a.count+4*length a+6
theorem beginList (hi : i < a.size) :
    Reaches a (outcome a i (total a i)) (.beginQueue i) (feeBound a) := by
  have zero : 0 < cap := by decide
  have endQueue : ∀ t, t < cap → Reaches a (outcome a i (t+tailSum a i false))
      (phase a false i (limit a false) t) (4*length a+5) := by
    intro t ht
    apply before (n:=4*length a+4) (show permitted a (.queue i a.count t) from ⟨hi,Nat.le_refl _,ht⟩)
    rw [next,ite_eq_left rfl]
    apply before (n:=4*length a+3)
    · exact ⟨hi,ht⟩
    have enough : 0 < length a := by unfold length cfg;cases a.preset <;> decide
    have pay := walkList (pay:=true) (j:=0) (n:=length a) (bound:=3)
      hi ht (by simp [limit]) (fun t small => by simpa [phase,limit,tailSum] using balanceEnd hi small)
    simpa [next,phase,tailSum,Nat.ne_of_lt enough] using pay
  unfold feeBound
  apply before (n:=4*a.count+4*length a+5)
  · exact hi
  have full := walkList (pay:=false) (j:=0) (n:=a.count) hi zero (by simp [limit]) endQueue
  simpa [next,phase,tailSum,total,Nat.add_assoc] using full

end Lantern.Proofs.ProcessBuilderExitRequest
