import LanternReference.AddValidatorToRegistry
import LanternProofs.GetValidatorFromDeposit

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Models Lantern.Contract
open EthLib.Serialization.Ssz
open EthLib.Consensus (getIndexForNewValidator addValidatorToRegistry
  addValidatorToRegistryAltair setOrAppendRooted setOrAppendList appendWithinLimit)

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {m : Memory} {a : Args}

theorem Entry.countLt (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ u64At_lt m (vh a+8)

theorem fitsRegistry (hs : sufficient a) (h : forkToEthLib a.fork < .glamsterdam) :
    a.count < (params a).VALIDATOR_REGISTRY_LIMIT.toNat := by
  have hl : (params a).VALIDATOR_REGISTRY_LIMIT.toNat = 2^40 := by
    unfold params; cases a.preset <;> decide
  have hn : a.fork ≠ .gloas := by intro e;rw [e] at h;revert h;decide
  rw [hl]
  simpa only [shift,hn,ite_false] using hs.1.1

theorem agrees (he : Entry m a) (hs : sufficient a) : Agrees m a := by
  intro s l
  let lim := (params a).VALIDATOR_REGISTRY_LIMIT.toNat
  let bound := forkLimit .glamsterdam (forkToEthLib a.fork) lim none
  have room {n : Nat} (h : n = a.count) : withinBound bound (n+1) = true := by
    rw [h];exact withinBound_forkLimit_none fun f => fitsRegistry hs f
  have idx : getIndexForNewValidator s = .ok (UInt64.ofNatLT a.count he.countLt) := by
    unfold getIndexForNewValidator EthLib.Base.Uint64.ofNatChecked EthLib.Base.Uint64.ofNat?
    rw [l.vals,dite_eq_left he.countLt]
    rfl
  have n : (UInt64.ofNatLT a.count he.countLt).toNat = a.count := rfl
  dsimp only
  unfold addValidatorToRegistry
  split
  · rename_i ha
    have ok : withinBound (forkLimit .glamsterdam (forkToEthLib a.fork)
        (params a).VALIDATOR_REGISTRY_LIMIT.toNat none) (a.count+1) = true := room rfl
    unfold addValidatorToRegistryAltair
    simp only [idx,bind,Except.bind,setOrAppendRooted,setOrAppendList,appendWithinLimit,
      n,l.vals,l.balances,l.previous ha,l.current ha,l.scores ha,
      ite_true,ok,dite_true,EthLib.Consensus.liftAccessor,Except.mapError,pure,Except.pure]
    exact ⟨_,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  · rename_i hn
    have pre : forkToEthLib a.fork < .glamsterdam := by
      revert hn;cases a.fork <;> decide
    have both : s.validators.data.size < lim ∧ s.balances.data.size < lim := by
      rw [l.vals,l.balances];exact ⟨fitsRegistry hs pre,fitsRegistry hs pre⟩
    rw [dite_eq_left both]
    exact ⟨_,rfl,rfl,rfl,fun h => (hn h).elim,fun h => (hn h).elim,fun h => (hn h).elim,rfl⟩

end Lantern.Reference.AddValidatorToRegistry
