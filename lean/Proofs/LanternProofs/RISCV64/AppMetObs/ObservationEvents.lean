import LanternProofs.RISCV64.AppMetObs.Walk

noncomputable section

namespace Lantern.Proofs.RISCV64.ObservationEvents
open Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def AccessSafe (m : Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ p ∈ x.addresses, if x.write then MetricsObserve.writable m a p else MetricsObserve.readable m a p

theorem withinAccess {p n : Nat} {w : Bool} (hf : Fits p n) {q : Lantern.Reference.Address}
    (hq : q ∈ (DataAccess.mk w (addr p) n).addresses) : Within p n q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [addAt]
  exact byte_within hf (List.mem_range.mp hi)

theorem histSafe {m : Memory} {a : Args} (he : Entry m a)
    {offset : Nat} (h : offset + 8 ≤ histogramBytes) (w : Bool) :
    AccessSafe m a ⟨w, addr (a.histogram + offset), 8⟩ := by
  have hf : Fits (a.histogram + offset) 8 := Nat.le_trans (by omega : a.histogram + offset + 8 ≤ a.histogram + histogramBytes) he.histogramFits
  intro p hp
  have hw := partialWrite (m := m) h (withinAccess hf hp)
  cases w
  · exact Or.inl hw
  · exact hw

theorem descriptorSafe {m : Memory} {a : Args} (he : Entry m a)
    (off : Nat) (ho : off ≤ 8) : AccessSafe m a (readEvent (addr (descriptor a + off)) 4) := by
  intro p hp
  exact descriptorReadable off ho p (withinAccess (descriptorFits he off ho) hp)

theorem edgeSafe {m : Memory} {a : Args} (he : Entry m a)
    (i : Nat) (hi : i < a.boundSet.count) : AccessSafe m a (readEvent (addr (limit a i))) := by
  intro p hp
  exact limitsReadable hi p (withinAccess (he.limitFit hi) hp)

def eventAccesses (l : List Event) : List DataAccess := l.flatMap Event.accesses

theorem pathAccess {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    {x : DataAccess} (hx : x ∈ eventAccesses (events e m a)) : AccessSafe m a x := by
  have hc : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  simp only [events, eventAccesses, List.flatMap_append, List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · simp only [initTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.cons_append, event, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ hp => Or.inr (Or.inl (withinAccess he.selectorFits hp))
    · exact fun _ hp => Or.inr (Or.inr (Or.inl (withinAccess he.valueFits hp)))
    · exact histSafe (offset := 0) he (by decide) false
    · exact histSafe (offset := 0) he (by decide) true
    · exact histSafe (offset := 8) he (by decide) false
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

theorem bounds (e : Env) (m : Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  have hn : chosen m a ≤ 11 := Nat.le_trans (bucket_le_length _ _) (maxCount _)
  have hscan (l : List Nat) : (l.flatMap fun i => scanTrace e a i).length = 6 * l.length := by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 6 + 6 * ks.length = 6 * (ks.length + 1)
      omega
  have hstop : (stopTrace e m a).length ≤ 3 := by
    unfold stopTrace
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> decide
  unfold events stepBound
  simp only [List.length_append, hscan, List.length_range]
  change 8 + 11 + 6 * chosen m a + _ + 7 ≤ 19 + 6 * 11 + 3 + 7
  omega

theorem eventShape {e : Env} {m : Memory} {a : Args} {x : Event} (hx : x ∈ events e m a) :
    x.sp = e.cpu.reg 2 ∧ x.target = none := by
  simp only [events, List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · simp only [initTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp h
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · unfold stopTrace at h
    split at h <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst x; exact ⟨rfl, rfl⟩
    · rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem chosenPublic {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    chosen m₁ a = chosen m₂ a := by
  have hword : u64At m₁ a.value = u64At m₂ a.value := by
    apply readLE_same
    intro j hj
    have hv := byte_within he.valueFits hj
    exact h _ (Or.inr (Or.inr (Or.inl hv))) (fun hw => disjoint he.apartValue hw hv)
  unfold chosen sample
  rw [decode_nat, decode_nat, hword]

end Lantern.Proofs.RISCV64.ObservationEvents
