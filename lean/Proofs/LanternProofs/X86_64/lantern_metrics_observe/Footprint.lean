import LanternProofs.X86_64.lantern_metrics_observe.Path

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

theorem windowFits {base total p bytes : Nat} (h : Fits base total)
    (hsub : p + bytes ≤ base + total) : Fits p bytes := by
  unfold Fits at *
  omega

theorem windowWithin {base total p bytes : Nat} {q : Lantern.Reference.Address}
    (hbase : base ≤ p) (hend : p + bytes ≤ base + total) (h : Within p bytes q) :
    Within base total q := by
  unfold Within at *
  omega

theorem descriptorWindow (a : Args) (offset : Nat) (ho : offset ≤ 8) :
    a.descriptors ≤ descriptor a + offset ∧
    descriptor a + offset + 4 ≤ a.descriptors + descriptorBytes := by
  have hd := descriptors_fit a.boundSet
  unfold descriptor
  omega

theorem limitWindow (a : Args) (i : Nat) (hi : i < a.boundSet.count) :
    a.limits ≤ limit a i ∧ limit a i + 8 ≤ a.limits + limitsBytes := by
  have ht := limits_fit a.boundSet hi
  unfold limit
  omega

theorem histogramWindow (a : Args) (offset : Nat) (h : offset + 8 ≤ histogramBytes) :
    a.histogram ≤ a.histogram + offset ∧ a.histogram + offset + 8 ≤ a.histogram + histogramBytes :=
  ⟨by omega, by omega⟩

theorem ofAddresses {p n : Nat} {w : Bool} (hf : Fits p n) {q : Lantern.Reference.Address}
    (hq : q ∈ (DataAccess.mk w (addr p) n).addresses) : Within p n q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [← BitVec.ofNat_add]
  exact byte_within hf (List.mem_range.mp hi)

private def permits (e : Env) (m : Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ p ∈ x.addresses,
    (if x.write then MetricsObserve.writable m a p else MetricsObserve.readable m a p) ∨ stack e p

private theorem histAccess {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    {offset : Nat} (h : offset + 8 ≤ histogramBytes) (w : Bool) :
    permits e m a ⟨w, addr (a.histogram + offset), 8⟩ := by
  obtain ⟨hl, hr⟩ := histogramWindow a offset h
  intro p hp
  have ht := windowWithin hl hr (ofAddresses (windowFits he.histogramFits hr) hp)
  left
  cases w
  · exact Or.inl ht
  · exact ht

private theorem descriptorAccess {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (offset : Nat) (h : offset ≤ 8) :
    permits e m a (readAccess (addr (descriptor a + offset)) 4) := by
  obtain ⟨hl, hr⟩ := descriptorWindow a offset h
  intro p hp
  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
    (windowWithin hl hr (ofAddresses (windowFits he.descriptorsFit hr) hp))))))

private theorem edgeAccess {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (i : Nat) (hi : i < a.boundSet.count) :
    permits e m a (readAccess (addr (limit a i))) := by
  obtain ⟨hl, hr⟩ := limitWindow a i hi
  intro p hp
  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
    (windowWithin hl hr (ofAddresses (windowFits he.limitsFit hr) hp))))))

theorem footprintPermitted (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (hbound : e.bound = 8) {x : DataAccess} (hx : x ∈ footprint e m a) :
    permits e m a x := by
  simp only [footprint, List.mem_append] at hx
  rcases hx with (h | h) | h
  · have hcount : 0 + 8 ≤ histogramBytes := by decide
    have hsum : 8 + 8 ≤ histogramBytes := by decide
    simp only [preFootprint, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun p hp => Or.inl (Or.inr (Or.inl (ofAddresses he.selectorFits hp)))
    · exact fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (ofAddresses he.valueFits hp))))
    · exact histAccess (offset := 0) he hcount false
    · exact histAccess (offset := 0) he hcount true
    · exact histAccess (offset := 8) he hsum false
    · exact histAccess (offset := 8) he hsum true
    · exact descriptorAccess he 0 (by decide)
    · exact descriptorAccess he 8 (by decide)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    apply edgeAccess he i
    have hcount : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
    have hi' := List.mem_range.mp hi
    by_cases hk : chosen m a = a.boundSet.count
    · simpa [hk] using hi'
    · simp [hk] at hi'
      omega
  · have hk := bucket_fits (bucket_lt a.boundSet (sample m a))
    simp only [finishFootprint, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact histAccess he hk false
    · exact histAccess he hk true
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact Or.inr (returnSlot hbound (List.mem_range.mp hi))

theorem projectedAccess (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (hbound : e.bound = 8) {obs : List (Cpu × Instr)} (hraw : accessList obs = footprint e m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w obs) :
    if w then MetricsObserve.writable m a p else MetricsObserve.readable m a p := by
  unfold dataBytes at hp
  rw [hraw] at hp
  obtain ⟨hm, hvisible⟩ := List.mem_filter.mp hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨hx, hw⟩ := List.mem_filter.mp hx
  have hw' : x.write = w := of_decide_eq_true hw
  have hp' := footprintPermitted e m a he hbound hx p hp
  rw [hw'] at hp'
  refine hp'.resolve_right ?_
  intro hs
  simp [hs] at hvisible

end Lantern.Proofs.X86_64.lantern_metrics_observe
