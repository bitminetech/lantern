import LanternProofs.AddBuilderToRegistry
import LanternProofs.ProcessBuilderExitRequest.Access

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

open Lantern.Reference.ForkDataRoot (Wrote)

def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Unchanged.push {v : Nat} (h : Unchanged m a b) (span : Output a p)
    (wr : Wrote b c p 8 v) : Unchanged m a c :=
  fun q nw => (wr.frame _ (fun w => nw (span.wr q w))).trans (h q nw)

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega



theorem preserveState (he : Entry m a) (wr : Wrote b c a.out 8 k)
    (q : Reference.Address) (hq : Within a.state a.extent q) : c q = b q := by
  apply wr.frame
  have := he.stateOut
  unfold Apart Within at *
  omega

theorem unchanged (he : Entry m a) (wr : Wrote m b a.out 8 0) :
    Unchanged m a b ∧ Stored a m b .unchanged :=
  ⟨Unchanged.push (fun _ _ => rfl) (outSpan he) wr,⟨by decide,wr.value⟩,preserveState he wr⟩

theorem overflow (he : Entry m a) (wr : Wrote m b a.out 8 4) :
    Unchanged m a b ∧ Stored a m b .overflow :=
  ⟨Unchanged.push (fun _ _ => rfl) (outSpan he) wr,⟨by decide,wr.value⟩,preserveState he wr⟩

theorem updateState (he : Entry m a) (hp : permitted a (.write i))
    (w : Wrote m b (record a i+88) 8 (deadline a)) (wr : Wrote b c a.out 8 0) :
    Unchanged m a c ∧ Stored a m c (.update i (deadline a)) := by
  obtain ⟨hi,small⟩ := hp
  have span := exitSpan he hi
  have same := Unchanged.push (m:=m) (fun _ _ => rfl) span w
  have sep : Apart (record a i+88) 8 a.out 8 := by
    have := he.stateOut
    have := bounds he
    unfold record Apart at *
    omega
  exact ⟨same.push (outSpan he) wr,⟨by change 0 < 2^64;decide,wr.value⟩,hi,⟨small,(keep wr span.fit sep).trans w.value⟩,
    fun q hq hn => (preserveState he wr q hq).trans (w.frame q hn)⟩

theorem allowHead (a : Args) (x : Block) (xs : Tape) :
    Allowed a (x :: xs) ↔ permitted a x ∧ Allowed a xs := by
  simp [Allowed]

end Lantern.Proofs.ProcessBuilderExitRequest
