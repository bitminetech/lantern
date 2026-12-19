import LanternProofs.AddValidatorToRegistry.Bank
import LanternProofs.ForkDataRoot
import LanternProofs.AddBuilderToRegistry

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Contract Lantern.Models
open ForkDataRoot (Wrote)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {m b c f : Memory} {a : Args} {i j k p n q : Nat}

open Lantern.Proofs.AddBuilderToRegistry (atByte byteEq)
open GetMaxPayloadGasLimit (readLE_congr)

theorem touches (he : Entry m a) (hs : sufficient a) (x : Active a j) (q : Address)
    (h : Within (pos a j) (width j) q) : Mutated a q ∧
    ¬GetValidatorFromDeposit.Writable a.deposit q ∧
    ¬Within (vh a) 8 q ∧ ¬Within (vh a+16) 8 q ∧
    (flags a → ¬Within (ph a) 8 q ∧ ¬Within (ph a+16) 8 q ∧ ¬Within (ph a+160) 8 q) := by
  have := bounds he
  have := hs.1.2
  constructor
  · rcases splitNine j x.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact Or.inl h
      | exact Or.inr (.inl h)
      | exact Or.inr (.inr (.inr (.inl h)))
      | refine Or.inr (.inr (.inr (.inr ⟨x.2 (by decide),?_⟩)))
    all_goals unfold ExtraBytes;repeat' first | exact h | left;exact h | right
  · by_cases hf : flags a
    · have := extraBounds he hf
      have := extraRoom hs hf
      rcases splitNine j x.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [pos,width,Within,previousEnd,currentEnd,scoreEnd,bhEnd,
          GetValidatorFromDeposit.Writable,Args.deposit,vhEnd] at h ⊢ <;> omega
    · have := mt x.2 hf
      have : j = 6 ∨ j = 7 ∨ j = 8 := by have := x.1;omega
      rcases this with rfl|rfl|rfl <;>
        simp [pos,width,Within,bhEnd,GetValidatorFromDeposit.Writable,Args.deposit,vhEnd,hf] at h ⊢ <;> omega

theorem Bank.amount (h : Bank m a i b) (he : Entry m a) :
    u64At b a.amount = u64At m a.amount :=
  readLE_congr fun _ z => h.input he _ (.inr (.inr (atByte he.amountFit z)))

theorem Bank.headers (h : Bank m a i b) (he : Entry m a) :
    u64At b (vh a) = a.val ∧ u64At b (vh a+16) = a.bal ∧
    (flags a → u64At b (ph a) = a.prev ∧ u64At b (ph a+16) = a.curr ∧
      u64At b (ph a+160) = a.scores) := by
  refine ⟨Eq.trans ?_ he.valEq,Eq.trans ?_ he.balEq,fun hf =>
    ⟨Eq.trans ?_ he.prevEq,Eq.trans ?_ (he.extra hf).currEq,Eq.trans ?_ (he.extra hf).scoresEq⟩⟩
  · apply readLE_congr
    intro j hj
    exact h.outside _ (fun _ _ x w => ((touches he h.ok x _ w).2.2.1) (atByte (valLoc he).fit hj))
  · apply readLE_congr
    intro j hj
    exact h.outside _ (fun _ _ x w => ((touches he h.ok x _ w).2.2.2.1) (atByte (balLoc he).fit hj))
  · apply readLE_congr
    intro j hj
    exact h.outside _ (fun _ _ x w => ((touches he h.ok x _ w).2.2.2.2 hf |>.1) (atByte (prevLoc he).fit hj))
  · apply readLE_congr
    intro j hj
    exact h.outside _ (fun _ _ x w => ((touches he h.ok x _ w).2.2.2.2 hf |>.2.1) (atByte (currLoc he hf).fit hj))
  · apply readLE_congr
    intro j hj
    exact h.outside _ (fun _ _ x w => ((touches he h.ok x _ w).2.2.2.2 hf |>.2.2) (atByte (scoreLoc he hf).fit hj))

theorem Bank.finish (h : Bank m a 9 b) (he : Entry m a) (status : Nat)
    (post : GetValidatorFromDeposit.Post b a.deposit status f) :
    status = 0 ∧ Success m a f := by
  have last (j : Nat) (x : Active a j) : readLE f (pos a j) (width j) = data m a j :=
    Eq.trans (readLE_congr fun _ z => post.2 _ (touches he h.ok x _
      (atByte (activePlace he h.ok x).fit z)).2.1) (h.cells j x.1 x)
  have cnt : a.count+1 < 2^64 := by have := bounds he;omega
  refine ⟨post.1.1,⟨⟨rfl,post.1.2.1.trans (h.refEq he),post.1.2.2⟩,
    ⟨u64At_lt ..,last 6 (by unfold Active;omega)⟩,⟨cnt,last 8 (by unfold Active;omega)⟩,
    ⟨cnt,last 7 (by unfold Active;omega)⟩,?_,?_,agrees he h.ok⟩⟩
  · intro hf
    exact ⟨byteEq (last 0 ⟨by decide,fun _ => hf⟩),byteEq (last 2 ⟨by decide,fun _ => hf⟩),
      ⟨by decide,last 4 ⟨by decide,fun _ => hf⟩⟩,⟨cnt,last 1 ⟨by decide,fun _ => hf⟩⟩,
      ⟨cnt,last 3 ⟨by decide,fun _ => hf⟩⟩,⟨cnt,last 5 ⟨by decide,fun _ => hf⟩⟩⟩
  · intro q nq
    exact (post.2 q (fun z => nq (.inr (.inr (.inl z))))).trans
      (h.outside q fun _ _ x w => nq (touches he h.ok x q w).1)

end Lantern.Reference.AddValidatorToRegistry
