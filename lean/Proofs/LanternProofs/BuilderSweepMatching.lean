import LanternProofs.BuilderSweepSchedule

namespace Lantern.Proofs.GetBuildersSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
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
  dueEq : ∀ i, i < a.builders → due m a i = due b a i
  balEq : ∀ i, i < a.builders → balance m a i = balance b a i
  destEq : ∀ i, i < a.builders → recipient m a i = recipient b a i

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
  · exact fun _ hi => read (itemSpan he hi (off:=88) (n:=8) (by decide))
  · exact fun _ hi => read (itemSpan he hi (off:=72) (n:=8) (by decide))
  · exact fun _ hi => addrEq (itemSpan he hi (off:=49) (n:=20) (by decide))

variable {result : Choice} {path : Tape} {ans : Answer} {final : EndAt}

theorem Select.transfer (h : Select m a idx ws next sum result path) (t : Matching m b a)
    (hi : idx < a.builders) : Select b a idx ws next sum result path := by
  have due := t.dueEq idx hi
  have bal := t.balEq idx hi
  cases h with
  | later early => exact .later (by omega)
  | empty now low => exact .empty (by omega) (by omega)
  | fail now pos last => exact .fail (by omega) (by omega) last
  | make now pos fit =>
    unfold pay remaining
    rw [t.destEq idx hi,bal]
    exact .make (by omega) (by omega) fit

theorem Total.transfer {r : Option UInt64} (h : Total m a idx ws r path) (t : Matching m b a) :
    Total b a idx ws r path := by
  cases h with
  | failed first => rw [t.priorEq] at first;exact .failed first
  | both first second => rw [t.priorEq] at first;exact .both first second

theorem Turn.transfer (h : Turn m a idx ws next result path) (t : Matching m b a)
    (hi : idx < a.builders) : Turn b a idx ws next result path := by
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

end Lantern.Proofs.GetBuildersSweepWithdrawals
