import LanternReference.GetDomain
import LanternProofs.ComputeDomain

namespace Lantern.Reference.GetDomain
open Lantern.Contract Lantern.Models EthLib.Consensus
variable {a : Args} {m b t : Memory} {k : Nat} {q : Address}

theorem bounds (m : Memory) (a : Args) :
    a.state+56 ≤ selected m a ∧ selected m a ≤ a.state+60 := by
  unfold selected
  split <;> omega

theorem Entry.childEntry (h : Entry m a) : ComputeDomain.Entry m (child m a) := by
  refine ⟨h.kindFit,h.kindAlign,h.workKind,h.outKind,?_,?_,h.workFit,h.outFit,?_,?_,
    h.workAlign,h.outAlign,?_,?_,h.workOut,?_,?_,h.header,h.count⟩
  all_goals
    have hs := h.stateFit
    have hp := h.minSize
    have ha := h.stateAlign
    have hw := h.workState
    have ho := h.outState
    simp only [child, Fits, Apart, selected] at *
    try split
    all_goals omega

theorem Entry.forkFit (h : Entry m a) : Fits (a.state+64) 8 := by
  have hs := h.stateFit
  have hp := h.minSize
  unfold Fits at *
  omega

theorem Entry.forkReadable (h : Entry m a) (hq : Within (a.state+64) 8 q) : Readable a q := by
  left
  have := h.minSize
  unfold Within at *
  omega

theorem Entry.readChild (h : Entry m a) (hq : ComputeDomain.Readable (child m a) q) :
    Readable a q := by
  rcases hq with g|g|g|g
  · exact .inr (.inr (.inl g))
  · left
    have := h.minSize
    have hb := bounds m a
    simp only [Within, child] at *
    omega
  · left
    have := h.minSize
    simp only [Within, child] at *
    omega
  · exact .inr (.inr (.inr g))

theorem publicChild (h : Entry m a)
    (pub : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p) :
    child m a = child b a := by
  have he : u64At m a.epoch = u64At b a.epoch := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro i hi
    have hw := ComputeDomain.inside h.epochFit hi
    exact pub _ (.inr (.inl hw)) (fun n => n (.inl hw))
  have hf : u64At m (a.state+64) = u64At b (a.state+64) := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro i hi
    have hw := ComputeDomain.inside h.forkFit hi
    exact pub _ (h.forkReadable hw) (fun n => n (.inr (.inl hw)))
  unfold child selected
  rw [he,hf]

theorem fromChild (g : ComputeDomain.result m (child m a) k t) : result m a k t := by
  unfold ComputeDomain.result at g
  change (if required ≤ a.capacity then _ else _) at g
  unfold result
  by_cases space : required ≤ a.capacity
  · rw [ite_eq_left space] at g ⊢
    obtain ⟨hk,d,hd,hw⟩ := g
    refine ⟨hk,d,?_,hw⟩
    intro cfg p f s hs
    have hv : (versions m a).versionAt (UInt64.ofNat (u64At m a.epoch)) =
        ForkDataRoot.versionAt m (ComputeDomain.fork (child m a) a.out) := by
      simp only [ForkVersions.versionAt,versions,UInt64.lt_iff_toNat_lt,
        UInt64.toNat_ofNat_of_lt' (GetCurrentEpoch.u64At_lt _ _),ForkDataRoot.versionAt,
        ComputeDomain.fork,child,selected]
      split <;> rfl
    unfold getDomain
    rw [hs.1,hs.2,Option.getD_some,hv]
    change (ComputeDomain.domain cfg m (child m a)).mapError AccessorError.ssz = _
    rw [hd cfg]
    rfl
  · rw [ite_eq_right space] at g ⊢
    exact g

end Lantern.Reference.GetDomain
