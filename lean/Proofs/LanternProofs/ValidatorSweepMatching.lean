import LanternProofs.ValidatorSweepSchedule

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}

theorem prefixRead (m : Memory) (a : Args) (idx : Nat) : readLE m (source a idx+48) 1 = prefixByte m a idx := by
  rw [AddBuilderToRegistry.lowByte]
  change (m (addr (source a idx+48))).toNat = _
  rw [show addr (source a idx+48) = addr (source a idx) + addr 48 from BitVec.ofNat_add _ _]
  rfl

structure Matching (m b : Memory) (a : Args) : Prop where
  priorEq : prior m a = prior b a
  dueEq : ∀ i, i < a.validators → due m a i = due b a i
  balEq : ∀ i, i < a.validators → balance m a i = balance b a i
  effEq : ∀ i, i < a.validators → effective m a i = effective b a i
  flagEq : ∀ i, i < a.validators → prefixByte m a i = prefixByte b a i
  destEq : ∀ i, i < a.validators → recipient m a i = recipient b a i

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
  · exact fun _ hi => read (itemSpan he hi (off:=120) (n:=8) (by decide))
  · exact fun _ hi => read (accountSpan he hi).toInput
  · exact fun _ hi => read (itemSpan he hi (off:=80) (n:=8) (by decide))
  · intro i hi
    have f := itemSpan he hi (off:=48) (n:=1) (by decide)
    unfold prefixByte
    have eq := read f
    rwa [prefixRead,prefixRead] at eq
  · exact fun _ hi => addrEq (itemSpan he hi (off:=60) (n:=20) (by decide))

variable {result : Choice} {path : Tape} {ans : Answer} {final : EndAt}

theorem Send.transfer (h : Send m a idx ws next amount result path) (t : Matching m b a)
    (hi : idx < a.validators) : Send b a idx ws next amount result path := by
  cases h with
  | fail last => exact .fail last
  | make fit =>
    rw [show pay m a idx next amount = pay b a idx next amount by unfold pay;rw [t.destEq idx hi]]
    exact .make fit

theorem Select.transfer (h : Select m a idx ws next sum result path) (t : Matching m b a)
    (hi : idx < a.validators) : Select b a idx ws next sum result path := by
  have due := t.dueEq idx hi
  have bal := t.balEq idx hi
  have flag := t.flagEq idx hi
  have eff := t.effEq idx hi
  have cred : credentials m a idx = credentials b a idx := by unfold credentials;rw [flag]
  have th : threshold m a idx = threshold b a idx := by unfold threshold;rw [cred,flag]
  have legal : accepts m a idx = accepts b a idx := by unfold accepts;rw [flag]
  have cap : ceilingAt m a idx = ceilingAt b a idx := by unfold ceilingAt;rw [flag]
  have val : net m a idx sum = net b a idx sum := by unfold net;rw [bal]
  cases h with
  | under bad => exact .under (bal ▸ bad)
  | reject safe no =>
    rw [cred]
    exact .reject (bal ▸ safe) (legal ▸ no)
  | empty safe yes now low =>
    rw [cred]
    exact .empty (bal ▸ safe) (legal ▸ yes) (due ▸ now) (val ▸ low)
  | full safe yes now pos send =>
    rw [cred]
    exact .full (bal ▸ safe) (legal ▸ yes) (due ▸ now) (val ▸ pos) (val ▸ send.transfer t hi)
  | different safe yes early off =>
    rw [th]
    rw [eff,cap] at off
    exact .different (bal ▸ safe) (legal ▸ yes) (due ▸ early) off
  | low safe yes early eq small =>
    rw [th]
    rw [eff,cap] at eq
    rw [val,cap] at small
    exact .low (bal ▸ safe) (legal ▸ yes) (due ▸ early) eq small
  | extra safe yes early eq more send =>
    rw [th]
    rw [eff,cap] at eq
    rw [val,cap] at more send
    exact .extra (bal ▸ safe) (legal ▸ yes) (due ▸ early) eq more (send.transfer t hi)

theorem Total.transfer {r : Option UInt64} (h : Total m a idx ws r path) (t : Matching m b a) :
    Total b a idx ws r path := by
  cases h with
  | failed first => rw [t.priorEq] at first;exact .failed first
  | both first second => rw [t.priorEq] at first;exact .both first second

theorem Turn.transfer (h : Turn m a idx ws next result path) (t : Matching m b a)
    (hi : idx < a.validators) : Turn b a idx ws next result path := by
  cases h with
  | fail bad => exact .fail (bad.transfer t)
  | ok ok pick => exact .ok (ok.transfer t) (pick.transfer t hi)

theorem Sweep.transfer (h : Sweep m a n ws next idx k ans path) (t : Matching m b a) :
    Sweep b a n ws next idx k ans path := by
  induction h with
  | endMax fin => exact .endMax fin
  | endCount lt fin => exact .endCount lt fin
  | full stop => exact .full stop
  | bad room bad => exact .bad room bad
  | overflow room hi step => exact .overflow room hi (step.transfer t hi)
  | more room hi step _ ih => exact .more room hi (step.transfer t hi) ih

theorem Schedule.transfer (h : Schedule m a final path) (t : Matching m b a) :
    Schedule b a final path := by
  cases h with
  | short low => exact .short low
  | invalid enough bad => exact .invalid enough bad
  | run enough valid main => exact .run enough valid (main.transfer t)

end Lantern.Proofs.GetValidatorsSweepWithdrawals
