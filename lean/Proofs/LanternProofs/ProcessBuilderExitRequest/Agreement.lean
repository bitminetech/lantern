import LanternReference.ProcessBuilderExitRequest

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

def NoEarlier (a : Args) (i : Nat) :=
  ∀ j, j < i → (a.builder j).pubkey ≠ a.query.pubkey

def keyMatch (a : Args) (i : Nat) := (a.builder i).pubkey = a.query.pubkey

theorem sizeReg (a : Args) : (registry a).size = a.size := Array.size_ofFn

theorem readReg (a : Args) (i : Nat) (hi : i < (registry a).size) :
    (registry a)[i] = a.builder i := by simp [registry]

theorem absent (h : NoEarlier a a.size) : Agreement a .unchanged := by
  have eq : findBuilderByPubkey (initial a) (by decide) a.query.pubkey = none := by
    apply Array.findFinIdx?_eq_none_iff.mpr
    intro x hx
    change x ∈ registry a at hx
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hx
    rw [readReg,beq_iff_eq]
    exact h _ (by rwa [sizeReg] at hj)
  rw [Agreement,ref,processBuilderExitRequest,eq]
  rfl

theorem found (hi : i < (registry a).size) (h : NoEarlier a i) (ok : keyMatch a i) :
    findBuilderByPubkey (initial a) (by decide) a.query.pubkey = some ⟨i,hi⟩ := by
  apply Array.findFinIdx?_eq_some_iff.mpr
  constructor
  · change (((registry a)[i]'hi).pubkey == a.query.pubkey) = true
    rw [readReg,beq_iff_eq]
    exact ok
  · intro j hj
    change ¬(((registry a)[j.val]'(Nat.lt_trans hj hi)).pubkey == a.query.pubkey) = true
    rw [readReg,beq_iff_eq]
    exact h j hj

def amount (a : Args) (i : Nat) (pay : Bool) (j : Nat) :=
  if (item a pay j).builderIndex.toNat = i then (item a pay j).amount.toNat else 0
def sum (a : Args) (i : Nat) (pay : Bool) (j n : Nat) :=
  (List.ofFn fun t : Fin n => amount a i pay (j+t.val)).sum
def total (a : Args) (i : Nat) := sum a i false 0 a.count + sum a i true 0 (length a)

theorem sumNext (a : Args) (i : Nat) (pay : Bool) (j n : Nat) :
    sum a i pay j (n+1) = amount a i pay j + sum a i pay (j+1) n := by
  simp only [sum,List.ofFn_succ,List.sum_cons,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 3
  funext t
  rw [Nat.add_assoc,Nat.add_comm 1]

theorem totalEq (a : Args) (i : Nat) (hi : i < 2^64) :
    pendingBuilderTotal (initial a) (by decide) (UInt64.ofNatLT i hi) = total a i := by
  unfold pendingBuilderTotal owedBy
  have queue : ((initial a).builderPendingWithdrawals (by decide)).data.toList =
      List.ofFn (fun k : Fin a.count => a.queue k.val) := Array.toList_ofFn
  have pay : ((initial a).builderPendingPayments (by decide)).elements.toList =
      List.ofFn (fun k : Fin (length a) => a.payment k.val) := Vector.toList_ofFn
  rw [queue,pay,List.map_ofFn,List.map_ofFn,List.map_ofFn]
  have test (x : UInt64) : x = UInt64.ofNatLT i hi ↔ x.toNat = i :=
    ⟨fun e => e ▸ rfl,fun e => UInt64.toNat_inj.mp e⟩
  simp only [total,sum,amount,item,Function.comp_def,test,Nat.zero_add,ite_true,
    Bool.false_eq_true,ite_false]

def epoch (a : Args) := (getCurrentEpoch (initial a)).toNat
def deadline (a : Args) := epoch a + a.delay.toNat
def decision (a : Args) (i : Nat) : Outcome :=
  if (a.builder i).depositEpoch.toNat < a.finalized.toNat then
    if (a.builder i).withdrawableEpoch = FAR_FUTURE_EPOCH then
      if (a.builder i).executionAddress = a.query.sourceAddress then
        if total a i < 2^64 then
          if total a i = 0 then
            if deadline a < 2^64 then .update i (deadline a) else .overflow
          else .unchanged
        else .overflow
      else .unchanged
    else .unchanged
  else .unchanged

end Lantern.Proofs.ProcessBuilderExitRequest
