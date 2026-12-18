import LanternReference.AppMetObs

namespace Lantern.Reference.AppMetObs

open MetricsObserve (descriptor limit decode byte_within decode_congr)

variable {m b : Memory} {a : Args}

private theorem field {p n : Nat} (h : ∀ i < n, b (addr (p+i)) = m (addr (p+i))) :
    readLE b p n = readLE m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [readLE,readLE,ih (p := p+1)]
    · have eq := h 0 (by omega)
      simp only [Nat.add_zero] at eq
      simp only [byteAt,eq]
    · intro i hi
      rw [show p+1+i = p+(i+1) by omega]
      exact h _ (by omega)

theorem borrow (he : Entry m a) (same : ∀ q, Readable a q → b q = m q) :
    MetricsObserve.Entry b a.plan := by
  have desc (k : Nat) (hk : k ≤ 8) :
      u32At b (descriptor a.plan+k) = u32At m (descriptor a.plan+k) := by
    apply field
    intro i hi
    have hd := MetricsObserve.descriptors_fit a.plan.boundSet
    apply same
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold descriptor
    rw [Nat.add_assoc,Nat.add_assoc]
    exact byte_within he.descriptorsFit (by omega)
  refine {he with selector := ?_, tables := ⟨(desc 0 (by decide)).trans he.tables.count,
    (desc 4 (by decide)).trans he.tables.unit,(desc 8 (by decide)).trans he.tables.first,?_⟩}
  · refine Eq.trans ?_ he.selector
    apply field
    exact fun _ hj => same _ (Or.inr (Or.inl (byte_within he.selectorFits hj)))
  · intro i hi
    refine Eq.trans ?_ (he.tables.edge i hi)
    apply field
    intro j hj
    apply same
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    unfold limit
    rw [Nat.add_assoc]
    have := MetricsObserve.limits_fit a.plan.boundSet hi
    exact byte_within he.limitsFit (by omega)

theorem valueEq (he : Entry m a) (same : ∀ q, Readable a q → b q = m q) :
    decode b a.plan.value = decode m a.plan.value :=
  decode_congr fun _ hi => same _ (Or.inr (Or.inr (Or.inl (byte_within he.valueFits hi))))

theorem chosenEq (he : Entry m a) (same : ∀ q, Readable a q → b q = m q) :
    MetricsObserve.chosen b a.plan = MetricsObserve.chosen m a.plan := by
  rw [MetricsObserve.chosen, MetricsObserve.sample, valueEq he same];rfl

theorem returns {v : Nat} {after : Memory} (he : Entry m a)
    (same : ∀ q, Readable a q → b q = m q) (h : MetricsObserve.result b a.plan v after) :
    result m a v after := by
  have word (off : Nat) (ho : off + 8 ≤ 112) :
      decode b (a.plan.histogram+off) = decode m (a.plan.histogram+off) := by
    apply decode_congr
    intro j hj
    apply same
    apply Or.inl
    rw [Nat.add_assoc]
    apply byte_within he.histogramFits
    change off + j < 112
    omega
  have hist : MetricsObserve.readHistogram b a.plan = MetricsObserve.readHistogram m a.plan := by
    apply MetricsObserve.Histogram.eq_of_fields
    · exact word 0 (by decide)
    · exact word 8 (by decide)
    · funext i
      exact word _ (MetricsObserve.bucket_fits i.isLt)
  refine ⟨h.1,?_⟩
  rw [h.2,hist,valueEq he same]

end Lantern.Reference.AppMetObs
