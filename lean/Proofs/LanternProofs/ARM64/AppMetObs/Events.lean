import LanternProofs.ARM64.AppMetObs.Start

namespace Lantern.ARM64.AppObservationEvents

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.lantern_metrics_observe

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def AccessSafe (m : RMemory) (a : Args) (x : DataAccess) : Prop :=
  ∀ p ∈ x.addresses, if x.write then MetricsObserve.writable m a p else MetricsObserve.readable m a p

private theorem withinAccess {p n : Nat} {w : Bool} (hf : Fits p n) {q : Lantern.Reference.Address}
    (hq : q ∈ (DataAccess.mk w (addr p) n).addresses) : Within p n q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [addrPlus]
  exact byte_within hf (List.mem_range.mp hi)

private theorem histSafe {m : RMemory} {a : Args} (he : Entry m a)
    {offset : Nat} (h : offset + 8 ≤ histogramBytes) (w : Bool) :
    AccessSafe m a ⟨w, addr (a.histogram + offset), 8⟩ := by
  have hf : Fits (a.histogram + offset) 8 := windowFits he.histogramFits (by omega)
  intro p hp
  have hw := partialWrite (m := m) h (withinAccess hf hp)
  cases w
  · exact Or.inl hw
  · exact hw

private theorem descriptorSafe {m : RMemory} {a : Args} (he : Entry m a)
    (off : Nat) (ho : off ≤ 8) : AccessSafe m a (read (addr (descriptor a + off)) 4) := by
  obtain ⟨hl, hr⟩ := descriptorWindow a off ho
  intro p hp
  exact Or.inr (Or.inr (Or.inr (Or.inl
    (disjointSlice hl hr (withinAccess (windowFits he.descriptorsFit hr) hp)))))

private theorem edgeSafe {m : RMemory} {a : Args} (he : Entry m a)
    (i : Nat) (hi : i < a.boundSet.count) : AccessSafe m a (read (addr (limit a i))) := by
  obtain ⟨hl, hr⟩ := limitsWindow a i hi
  intro p hp
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (disjointSlice hl hr (withinAccess (windowFits he.limitsFit hr) hp)))))

def eventAccesses (l : List Event) : List DataAccess := l.flatMap Event.accesses

theorem pathAccess {e : Env} {m : RMemory} {a : Args} (he : Entry m a)
    {x : DataAccess} (hx : x ∈ eventAccesses (path e m a)) : AccessSafe m a x := by
  have hc : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  simp only [path, eventAccesses, List.flatMap_append, List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · simp only [startTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.cons_append, event, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ hp => Or.inr (Or.inl (withinAccess he.selectorFits hp))
    · exact fun _ hp => Or.inr (Or.inr (Or.inl (withinAccess he.valueFits hp)))
    · exact histSafe (offset := 0) he (by decide) false
    · exact histSafe (offset := 8) he (by decide) false
    · exact histSafe (offset := 0) he (by decide) true
    · exact histSafe (offset := 8) he (by decide) true
  · simp only [setupTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.cons_append, event, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact descriptorSafe he 0 (by decide)
    · exact descriptorSafe he 8 (by decide)
  · obtain ⟨ev, hev, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, hev⟩ := List.mem_flatMap.mp hev
    have hj' := List.mem_range.mp hj
    have hx' := List.mem_flatMap.mpr ⟨ev, hev, hx⟩
    simp only [scanTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.cons_append, event, List.mem_cons, List.not_mem_nil, or_false] at hx'
    subst x
    exact edgeSafe he j (by omega)
  · by_cases ht : chosen m a = a.boundSet.count
    · simp [stopTrace, event, ht] at h
    · simp only [stopTrace, ht, ite_false, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, event, List.mem_cons, List.not_mem_nil, or_false] at h
      subst x
      exact edgeSafe he _ (by omega)
  · simp only [finishTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.cons_append, event, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact histSafe he (bucket_fits (bucket_lt _ _)) false
    · exact histSafe he (bucket_fits (bucket_lt _ _)) true

theorem bounds (e : Env) (m : RMemory) (a : Args) :
    (path e m a).length ≤ Lantern.Proofs.ARM64.lantern_metrics_observe.stepBound m a := by
  have hn : chosen m a ≤ 11 := Nat.le_trans (bucket_le_length _ _) (maxCount _)
  have hscan (l : List Nat) : (l.flatMap fun i => scanTrace e a i).length = 8 * l.length := by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 8 + 8 * ks.length = 8 * (ks.length + 1)
      omega
  have hstop : (stopTrace e m a).length ≤ 5 := by
    by_cases h : chosen m a = a.boundSet.count <;> simp [stopTrace, h]
  unfold path Lantern.Proofs.ARM64.lantern_metrics_observe.stepBound
  simp only [List.length_append, hscan, List.length_range]
  change 6 + 9 + 8 * chosen m a + _ + 6 ≤ 15 + 8 * 11 + 5 + 6
  omega

theorem eventShape {e : Env} {m : RMemory} {a : Args} {x : Event} (hx : x ∈ path e m a) :
    x.low = e.state.sp ∧ x.target = none ∧ ∃ j : Fin 29, x.pc = e.base + addr (4*j.val) := by
  simp only [path, List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · simp only [startTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl,rfl,⟨0,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨1,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨2,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨3,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨4,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨5,by decide⟩,rfl⟩
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl,rfl,⟨6,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨7,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨8,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨9,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨10,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨11,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨12,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨13,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨14,by decide⟩,rfl⟩
  · obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp h
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl,rfl,⟨15,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨16,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨17,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨18,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨19,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨20,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨21,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨22,by decide⟩,rfl⟩
  · by_cases hstop : chosen m a = a.boundSet.count <;>
      simp only [stopTrace, hstop, ite_true, ite_false, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl
      · exact ⟨rfl,rfl,⟨15,by decide⟩,rfl⟩
      · exact ⟨rfl,rfl,⟨16,by decide⟩,rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl,rfl,⟨15,by decide⟩,rfl⟩
      · exact ⟨rfl,rfl,⟨16,by decide⟩,rfl⟩
      · exact ⟨rfl,rfl,⟨17,by decide⟩,rfl⟩
      · exact ⟨rfl,rfl,⟨18,by decide⟩,rfl⟩
      · exact ⟨rfl,rfl,⟨19,by decide⟩,rfl⟩
  · simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl,rfl,⟨23,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨24,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨25,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨26,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨27,by decide⟩,rfl⟩
    · exact ⟨rfl,rfl,⟨28,by decide⟩,rfl⟩

theorem chosenPublic {m₁ m₂ : RMemory} {a : Args} (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    chosen m₁ a = chosen m₂ a := by
  have hword : u64At m₁ a.value = u64At m₂ a.value := by
    apply readLE_same
    intro j hj
    have hv := byte_within he.valueFits hj
    exact h _ (Or.inr (Or.inr (Or.inl hv))) (fun hw => disjoint he.apartValue hw hv)
  unfold chosen sample
  rw [decode_nat, decode_nat, hword]

theorem pathPublic {e₁ e₂ : Env} {m₁ m₂ : RMemory} {a : Args}
    (hpub : SamePublic e₁ e₂) (hk : chosen m₁ a = chosen m₂ a) :
    path e₁ m₁ a = path e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := hpub
  simp only [path, startTrace, setupTrace, scanTrace, stopTrace, finishTrace, event, hb, hsp, hk]

end Lantern.ARM64.AppObservationEvents
