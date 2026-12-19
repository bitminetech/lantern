import LanternProofs.PartialSweepSchedule

namespace Lantern.Proofs.GetPendingPartialWithdrawals

open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

structure Matching (m b : Memory) (a : Args) : Prop where
  priorEq : prior m a = prior b a
  exitEq : ∀ i, i < a.validators → exitAt m a i = exitAt b a i
  balEq : ∀ i, i < a.validators → balance m a i = balance b a i
  effEq : ∀ i, i < a.validators → effective m a i = effective b a i
  destEq : ∀ i, i < a.validators → recipient m a i = recipient b a i
  targetEq : ∀ i, i < a.queued → target m a i = target b a i
  requestEq : ∀ i, i < a.queued → requested m a i = requested b a i
  readyEq : ∀ i, i < a.queued → readyAt m a i = readyAt b a i

theorem matching (he : Entry m a) (same : ∀ p, Readable a p → m p = b p) : Matching m b a := by
  have read {p n : Nat} (h : Input a p n) : readLE m p n = readLE b p n :=
    GetMaxPayloadGasLimit.readLE_congr fun _ hi => same _ (h.rd _ (AddBuilderToRegistry.atByte h.fit hi))
  have addrEq {p : Nat} (h : Input a p 20) :
      WithdrawalAppend.addressAt m p = WithdrawalAppend.addressAt b p := by
    unfold WithdrawalAppend.addressAt
    apply congrArg
    funext i
    unfold byteAt
    rw [same _ (h.rd _ (AddBuilderToRegistry.atByte h.fit i.isLt))]
  constructor
  · unfold prior
    apply congrArg
    funext i
    have hi := i.isLt
    have ar {off n : Nat} (h : off+n ≤ 48) : Input a (a.prior+24+i.val*48+off) n := by
      have := he.priorFit
      refine ⟨by unfold Fits at *;omega,fun q hq => .inr (.inr (.inr (.inr (.inl ?_))))⟩
      unfold Within at *
      omega
    unfold WithdrawalAppend.withdrawalAt u64At
    have first := read (ar (off:=0) (n:=8) (by decide))
    simp only [Nat.add_zero] at first
    rw [first,read (ar (off:=8) (n:=8) (by decide)),
      addrEq (ar (off:=16) (by decide)),read (ar (off:=40) (n:=8) (by decide))]
  · exact fun _ hi => read (itemSpan he hi (off:=112) (n:=8) (by decide))
  · exact fun _ hi => read (accountSpan he hi).toInput
  · exact fun _ hi => read (itemSpan he hi (off:=80) (n:=8) (by decide))
  · exact fun _ hi => addrEq (itemSpan he hi (off:=60) (n:=20) (by decide))
  · exact fun _ hi => read (pendingSpan he hi (off:=0) (by decide) (by decide)).toInput
  · exact fun _ hi => read (pendingSpan he hi (off:=8) (by decide) (by decide)).toInput
  · exact fun _ hi => read (pendingSpan he hi (off:=16) (by decide) (by decide)).toInput

variable {result : Choice} {path : Tape} {ans : Answer} {final : EndAt}

theorem Send.transfer (h : Send m a idx ws next amount result path) (t : Matching m b a)
    (hi : idx < a.validators) : Send b a idx ws next amount result path := by
  cases h with
  | fail last => exact .fail last
  | make fit =>
    rw [show pay m a idx next amount = pay b a idx next amount by unfold pay;rw [t.destEq idx hi]]
    exact .make fit

theorem Select.transfer (h : Select m a k idx ws next sum result path) (t : Matching m b a)
    (hi : idx < a.validators) (hk : k < a.queued) : Select b a k idx ws next sum result path := by
  have ex := t.exitEq idx hi
  have bal := t.balEq idx hi
  have eff := t.effEq idx hi
  have val : net m a idx sum = net b a idx sum := by unfold net;rw [bal]
  cases h with
  | under bad => exact .under (bal ▸ bad)
  | gone safe off => exact .gone (bal ▸ safe) (ex ▸ off)
  | short safe live low => exact .short (bal ▸ safe) (ex ▸ live) (eff ▸ low)
  | low safe live ok small => exact .low (bal ▸ safe) (ex ▸ live) (eff ▸ ok) (val ▸ small)
  | extra safe live ok more send =>
    have te := send.transfer t hi
    unfold take at te
    unfold transferPath
    rw [val,t.requestEq k hk] at te ⊢
    exact .extra (bal ▸ safe) (ex ▸ live) (eff ▸ ok) (val ▸ more) te

theorem Total.transfer {r : Option UInt64} (h : Total m a idx ws r path) (t : Matching m b a) :
    Total b a idx ws r path := by
  cases h with
  | failed first => rw [t.priorEq] at first;exact .failed first
  | both first second => rw [t.priorEq] at first;exact .both first second

theorem Turn.transfer (h : Turn m a k idx ws next result path) (t : Matching m b a)
    (hi : idx < a.validators) (hk : k < a.queued) : Turn b a k idx ws next result path := by
  cases h with
  | fail bad => exact .fail (bad.transfer t)
  | ok ok pick => exact .ok (ok.transfer t) (pick.transfer t hi hk)

theorem Sweep.transfer (h : Sweep m a n ws next k ans path) (t : Matching m b a) (fuel : k+n=a.queued) :
    Sweep b a n ws next k ans path := by
  induction h with
  | done => exact .done
  | portionFull stop => exact .portionFull stop
  | full lt stop => exact .full lt stop
  | future room early => rw [t.readyEq _ (by omega)] at early;exact .future room early
  | bad room time bad =>
    rw [t.readyEq _ (by omega)] at time
    rw [t.targetEq _ (by omega)] at bad ⊢
    exact .bad room time bad
  | overflow room time hi step =>
    have st := step.transfer t hi (by omega)
    rw [t.readyEq _ (by omega)] at time
    rw [t.targetEq _ (by omega)] at hi st
    exact .overflow room time hi st
  | more room time hi step _ ih =>
    have st := step.transfer t hi (by omega)
    rw [t.readyEq _ (by omega)] at time
    rw [t.targetEq _ (by omega)] at hi st
    exact .more room time hi st (ih (by omega))

theorem Schedule.transfer (h : Schedule m a final path) (t : Matching m b a) :
    Schedule b a final path := by
  cases h with
  | short low => exact .short low
  | invalid enough bad => exact .invalid enough bad
  | run enough valid main => exact .run enough valid (main.transfer t (Nat.zero_add _))

end Lantern.Proofs.GetPendingPartialWithdrawals
