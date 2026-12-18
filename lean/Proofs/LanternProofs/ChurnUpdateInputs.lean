import LanternProofs.ChurnUpdate
namespace Lantern.Proofs.ChurnUpdate

open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Models
open ChurnQueue (Input)

variable {k : Kind} {m n b : Memory} {a : Args} {q : Address} {tmp : Nat}

def limitKind (a : Args) : BalanceChurn.Kind := if a.fork = .gloas then .exit else .balance

theorem childExit (e : Entry .exit m a) : BalanceChurn.Entry (limitKind a) m a.toLimit := e.limit

theorem active (e : Entry k m a) : GetTotalActiveBalance.entry m a.toBalance := by
  have he := e.limit
  cases k
  · exact (childExit e).balance
  · simp only [limitEntry,GetConsolidationChurnLimit.Entry] at he
    split at he <;> exact he.balance

theorem cfgFit (e : Entry k m a) : Fits a.config BalanceChurn.configBytes := by
  have he := e.limit
  cases k
  · exact (childExit e).cfg
  · simp only [limitEntry,GetConsolidationChurnLimit.Entry] at he
    split at he <;> exact he.cfg

theorem outConfig (e : Entry k m a) : Apart a.out 8 a.config BalanceChurn.configBytes := by
  have he := e.limit
  cases k
  · exact (childExit e).separate
  · simp only [limitEntry,GetConsolidationChurnLimit.Entry] at he
    split at he <;> exact he.separate

theorem layout (e : Entry k m a) : GetTotalActiveBalance.layout m a.toBalance :=
  (active e).2.2.2.2.2.2.2.2.2.2.2.2.2

theorem stateFit (e : Entry k m a) : Fits a.state a.stateBytes := (layout e).2.1
theorem outFit (e : Entry k m a) : Fits a.out 8 := (active e).2.2.2.2.2.2.2.1
theorem outState (e : Entry k m a) : Apart a.out 8 a.state a.stateBytes :=
  (layout e).2.2.2.2.2.2.2.2.1
theorem scratchFit (e : Entry k m a) : Fits a.scratch a.scratchBytes := by
  rw [(layout e).2.2.2.2.2.2.2.1]
  exact (active e).2.2.2.2.2.1.2.2
theorem scratchHeader (e : Entry k m a) : 8 ≤ a.scratchBytes := by
  rw [(layout e).2.2.2.2.2.2.2.1]
  exact (active e).2.2.2.2.2.1.2.1

theorem minState (e : Entry k m a) :
    GetTotalActiveBalance.beaconStateMinBytes a.preset ≤ a.stateBytes := by
  have lo := (active e).2.2.1
  have hi := (layout e).2.2.2.2.1
  have endV := (layout e).2.2.2.2.2.2.1
  omega

theorem fixed (e : Entry k m a) :
    GetTotalActiveBalance.beaconStateFixedBytes a.preset a.fork ≤ a.stateBytes := by
  have lo := (layout e).2.2.1
  have hi := (layout e).2.2.2.2.1
  have endV := (layout e).2.2.2.2.2.2.1
  omega

theorem activeRead (e : Entry k m a) (r : GetTotalActiveBalance.readable m a.toBalance q) :
    readable a q := by
  rcases r with st|vals|scr
  · exact .inl ⟨st.1,Nat.lt_of_lt_of_le st.2 (Nat.add_le_add_left (minState e) _)⟩
  · have hi := (layout e).2.2.2.2.1
    have endV := (layout e).2.2.2.2.2.2.1
    left
    unfold Within at *
    omega
  · exact .inr (.inl scr)

theorem cfgRead {off : Nat} (h : off ≤ 1920) (r : Within (a.config+off) 8 q) :
    readable a q := by
  right;right;left
  unfold Within BalanceChurn.configBytes at *
  omega

theorem exitRead (e : Entry .exit m a)
    (r : ActivationChurn.readable (limitKind a) m a.toLimit q) : readable a q := by
  rcases r with (st|d|low)|cap
  · exact activeRead e st
  · exact cfgRead (off := BalanceChurn.divisorOffset (limitKind a)) (by cases limitKind a <;> decide) d
  · exact cfgRead (off := 176) (by decide) low
  · exact cfgRead (off := ActivationChurn.capOffset (limitKind a)) (by cases limitKind a <;> decide) cap

theorem queueInside (e : Entry k m a) : queue k a + 16 ≤ a.state + a.stateBytes := by
  have h : queueOffset k a.preset a.fork + 16 ≤ GetTotalActiveBalance.beaconStateFixedBytes a.preset a.fork := by
    rcases e.forks with g|g|g <;> rw [g] <;> cases a.toLimit.toBalance.preset <;> cases k <;> decide
  have := fixed e
  unfold queue
  omega

theorem queueStart (k : Kind) (a : Args) : a.state ≤ queue k a := Nat.le_add_right _ _
theorem queueFit (e : Entry k m a) : Fits (queue k a) 16 :=
  Nat.le_trans (queueInside e) (stateFit e)
theorem queueIn (e : Entry k m a) (r : Within (queue k a) 16 q) : Within a.state a.stateBytes q :=
  ⟨Nat.le_trans (queueStart _ _) r.1,Nat.lt_of_lt_of_le r.2 (queueInside e)⟩

theorem slotInside (e : Entry k m a) : 56 ≤ a.stateBytes := by
  have h : 56 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset := by
    cases a.toLimit.toBalance.preset <;> decide
  exact Nat.le_trans h (minState e)

theorem slotRead (e : Entry k m a) (h : Within (a.state+48) 8 q) : readable a q := by
  have := slotInside e
  left;unfold Within at *;omega

theorem argument (e : Entry k m a) (h : readable a q) : argumentByte a q := by
  rcases h with st|scr|cfg|amt
  · exact .inl (.inl (.inl st))
  · have hb := scratchHeader e
    exact .inl (.inl (.inr (.inl ⟨scr.1,Nat.lt_of_lt_of_le scr.2 (Nat.add_le_add_left hb _)⟩)))
  · exact .inl (.inr cfg)
  · exact .inr (.inl amt)

theorem writtenArg (e : Entry k m a) (h : writable k a q) : argumentByte a q := by
  rcases h with st|out|verdict
  · exact .inl (.inl (.inl (queueIn e st)))
  · exact .inl (.inl (.inr (.inr out)))
  · exact .inr (.inr verdict)

end Lantern.Proofs.ChurnUpdate
