import LanternProofs.SlashingPenaltySpan

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)

structure Progress (m : Memory) (a : Args) (b : Memory) (xs : Array UInt64) : Prop where
  stored : Stored a xs b
  same : ∀ q, ¬Within (cell a 0) (8*a.validators) q → b q = m q

def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem begin (he : Entry m a) : Progress m a m a.balances :=
  ⟨⟨he.size,he.balances⟩,fun _ _ => rfl⟩

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega


theorem Progress.put (he : Entry m a) (h : Progress m a b xs) (hi : i < a.validators)
    (wr : Wrote b c (cell a i) 8 k) :
    Progress m a c (xs.setIfInBounds i (UInt64.ofNat k)) := by
  refine ⟨⟨by simp [h.stored.1],fun j hj => ?_⟩,fun q hq => (wr.frame q ?_).trans (h.same q hq)⟩
  · by_cases eq : i = j
    · subst j
      have lt : i < xs.size := by rw [h.stored.1];exact hi
      have small : k < 2^64 := wr.value ▸ GetTotalActiveBalance.u64At_lt c _
      simp [bal,lt,UInt64.toNat_ofNat_of_lt' small]
      exact wr.value
    · rw [keep wr (cellSpan he hj).fit (by unfold cell Apart;omega),h.stored.2 j hj]
      simp [bal,eq]
  · unfold Within cell at *
    omega


theorem Progress.read (he : Entry m a) (h : Progress m a b xs) (hi : i < a.validators)
    {off : Nat} (lo : off+8 ≤ 128) (al : off%8 = 0) :
    u64At b (record a i+off) = u64At m (record a i+off) := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte (itemSpan he hi lo al).fit hl
  have := he.afterRows
  apply h.same
  unfold Within cell record at *
  omega

def Settled (_m : Memory) (a : Args) (i : Nat) (xs : Array UInt64) (c : Memory) :=
  ∃ ys err, Pass a i xs ys err ∧ HoldsU64 c a.out err ∧ Stored a ys c

theorem publishResult (he : Entry m a) (h : Progress m a b xs) (wr : Wrote b c a.out 8 err) :
    Unchanged m a c ∧ HoldsU64 c a.out err ∧ Stored a xs c := by
  refine ⟨fun q hq => (wr.frame q (fun w => hq (.inl w))).trans
    (h.same q (fun w => hq (.inr w))),⟨?_,wr.value⟩,h.stored.1,fun j hj => ?_⟩
  · rw [← wr.value];exact GetTotalActiveBalance.u64At_lt ..
  · have := he.stateOut
    have := he.fits
    rw [keep wr (cellSpan he hj).fit (by unfold Apart cell at *;omega)]
    exact h.stored.2 j hj

theorem Settled.skip (hi : i < a.validators) (no : selected a i = false)
    (h : Settled m a (i+1) xs c) : Settled m a i xs c := by
  obtain ⟨ys,err,pass,tail⟩ := h
  exact ⟨ys,err,.skip hi no pass,tail⟩

theorem Settled.charge (hi : i < a.validators) (yes : selected a i = true)
    (ok : valid a i) (h : Settled m a (i+1) (debit a i xs) c) : Settled m a i xs c := by
  obtain ⟨ys,err,pass,tail⟩ := h
  exact ⟨ys,err,.charge hi yes ok pass,tail⟩

theorem Settled.result (he : Entry m a) (en : sufficient a) (ok : safe a)
    (h : Settled m a 0 a.balances c) : Result m a 0 c := by
  obtain ⟨ys,err,pass,out,stored⟩ := h
  rw [Result,ite_eq_left en]
  exact ⟨rfl,ys,err,.inl ⟨ok,pass⟩,out,stored,agreement he (.inl ⟨ok,pass⟩)⟩

theorem overflow (he : Entry m a) (en : sufficient a) (bad : ¬safe a)
    (wr : Wrote m c a.out 8 4) : Unchanged m a c ∧ Result m a 0 c := by
  obtain ⟨fr,out,stored⟩ := publishResult he (begin he) wr
  rw [Result,ite_eq_left en]
  exact ⟨fr,rfl,_,_,.inr ⟨bad,rfl,rfl⟩,out,stored,agreement he (.inr ⟨bad,rfl,rfl⟩)⟩

end Lantern.Proofs.ProcessSlashings
