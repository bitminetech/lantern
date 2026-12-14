import LanternReference.SeenSize

/-! The portable Histogram layout and microsecond bound sets from
docs/reference/metrics.md and include/metrics{,_table}.inc. -/

namespace Lantern.Reference.MetricsObserve

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxHeartbeats 2000000

inductive BoundSet where
  | default | kzg | delay | work
  deriving DecidableEq, Repr

def BoundSet.selector : BoundSet → Nat
  | .default => 0
  | .kzg => 1
  | .delay => 2
  | .work => 4

def BoundSet.first : BoundSet → Nat
  | .default => 0
  | .kzg => 11
  | .delay => 21
  | .work => 41

/-- The entries with microsecond units. Selector 3 instead addresses tick indices
that require the separate Profile table and is outside this function's interface. -/
def BoundSet.limits : BoundSet → List Nat
  | .default => [5000, 10000, 25000, 50000, 100000, 250000, 500000, 1000000,
      2500000, 5000000, 10000000]
  | .kzg => [2000, 4000, 8000, 16000, 32000, 64000, 128000, 256000, 512000, 1024000]
  | .delay => [500000, 1000000, 2000000, 3000000, 4000000, 6000000, 8000000,
      12000000, 24000000]
  | .work => [10, 100, 500, 1000, 5000, 10000, 50000, 100000, 500000, 1000000, 5000000]

abbrev bucketCount := 12
abbrev histogramBytes := 112
abbrev descriptorBytes := 80
abbrev limitsBytes := 832

def BoundSet.count (b : BoundSet) : Nat := b.limits.length

def bucketOffset (i : Nat) := 16 + 8 * i

/-- The first threshold at least the sample, or one past the last threshold. -/
def bucket (sample : Nat) : List Nat → Nat
  | [] => 0
  | edge :: rest => if sample ≤ edge then 0 else 1 + bucket sample rest

theorem bucket_le_length (v : Nat) (edges : List Nat) :
    bucket v edges ≤ edges.length := by
  induction edges with
  | nil => simp [bucket]
  | cons edge rest ih => unfold bucket; split <;> simp only [List.length_cons] <;> omega

theorem before_bucket (v : Nat) (edges : List Nat) {i : Nat}
    (hi : i < bucket v edges) :
    ∃ h : i < edges.length, edges[i] < v := by
  induction edges generalizing i with
  | nil => simp [bucket] at hi
  | cons e rest ih =>
    change i < (if v ≤ e then 0 else 1 + bucket v rest) at hi
    split at hi
    · omega
    · rename_i he
      cases i with
      | zero => exact ⟨by simp, by simpa using Nat.lt_of_not_ge he⟩
      | succ i =>
        obtain ⟨h, hb⟩ := ih (by omega : i < bucket v rest)
        exact ⟨by simpa using Nat.succ_lt_succ h, by simpa using hb⟩

theorem at_bucket (v : Nat) (edges : List Nat) (h : bucket v edges < edges.length) :
    v ≤ edges[bucket v edges] := by
  induction edges with
  | nil => simp at h
  | cons e rest ih =>
    by_cases he : v ≤ e
    · simp [bucket, he]
    · have hr : bucket v rest < rest.length := by
        simp only [bucket, he, ite_false, List.length_cons] at h
        omega
      simpa [bucket, he, Nat.add_comm 1] using ih hr

theorem bucket_lt (b : BoundSet) (v : Nat) : bucket v b.limits < bucketCount := by
  have hb := bucket_le_length v b.limits
  have hc : b.limits.length < bucketCount := by cases b <;> decide
  omega

theorem descriptors_fit (b : BoundSet) : 16 * b.selector + 12 ≤ descriptorBytes := by
  cases b <;> decide

theorem limits_fit (b : BoundSet) {i : Nat} (hi : i < b.count) :
    16 * (b.first + i) + 8 ≤ limitsBytes := by
  have hb : b.first + b.count ≤ 52 := by cases b <;> decide
  change 16 * (b.first + i) + 8 ≤ 832
  omega

theorem bucket_fits {i : Nat} (hi : i < bucketCount) :
    bucketOffset i + 8 ≤ histogramBytes := by
  change i < 12 at hi
  change 16 + 8 * i + 8 ≤ 112
  omega

theorem bucket_align (i : Nat) : bucketOffset i % 8 = 0 := by unfold bucketOffset; omega

structure Args where
  preset : Preset
  histogram : Nat
  selector : Nat
  value : Nat
  /-- These are the linked read-only data addresses, outside the argument register list. -/
  descriptors : Nat
  limits : Nat
  boundSet : BoundSet
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.histogram, a.selector, a.value]

def descriptor (a : Args) : Nat := a.descriptors + 16 * a.boundSet.selector
def limit (a : Args) (i : Nat) : Nat := a.limits + 16 * (a.boundSet.first + i)
def bucketAddress (a : Args) (i : Nat) : Nat := a.histogram + bucketOffset i

/-- Binding the loaded numeric words. The artifact checker also compares padding,
unit codes, and text metadata in both complete read-only tables. -/
structure TablesLoaded (m : Memory) (a : Args) : Prop where
  count : u32At m (descriptor a) = a.boundSet.count
  unit : u32At m (descriptor a + 4) = 0
  first : u32At m (descriptor a + 8) = a.boundSet.first
  edge : ∀ i (hi : i < a.boundSet.count), u64At m (limit a i) = a.boundSet.limits[i]

structure Entry (m : Memory) (a : Args) : Prop where
  histogramAlign : a.histogram % 8 = 0
  histogramFits : Fits a.histogram histogramBytes
  selectorAlign : a.selector % 8 = 0
  selectorFits : Fits a.selector 8
  valueAlign : a.value % 8 = 0
  valueFits : Fits a.value 8
  descriptorsAlign : a.descriptors % 8 = 0
  descriptorsFit : Fits a.descriptors descriptorBytes
  limitsAlign : a.limits % 8 = 0
  limitsFit : Fits a.limits limitsBytes
  apartSelector : Apart a.histogram histogramBytes a.selector 8
  apartValue : Apart a.histogram histogramBytes a.value 8
  apartDescriptors : Apart a.histogram histogramBytes a.descriptors descriptorBytes
  apartLimits : Apart a.histogram histogramBytes a.limits limitsBytes
  selector : u64At m a.selector = a.boundSet.selector
  tables : TablesLoaded m a

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.histogram histogramBytes p

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  writable m a p ∨ Within a.selector 8 p ∨ Within a.value 8 p ∨
    Within a.descriptors descriptorBytes p ∨ Within a.limits limitsBytes p

def decode (m : Memory) (p : Nat) : UInt64 := UInt64.ofNat (SeenSize.ethRead m p 8)

theorem decode_nat (m : Memory) (p : Nat) : (decode m p).toNat = u64At m p := by
  rw [decode, SeenSize.ethRead_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

/-- Metrics accumulate modulo 2^64, including on EthLib's checked overflow case. -/
def wrapAdd (x y : UInt64) : UInt64 :=
  match Uint64.addChecked x y with
  | .ok z => z
  | .error _ => UInt64.ofNat (x.toNat + y.toNat)

theorem wrapAdd_eq (x y : UInt64) : wrapAdd x y = x + y := by
  unfold wrapAdd Uint64.addChecked
  by_cases h : x.toNat + y.toNat < 2 ^ 64 <;> simp [h] <;> rfl

theorem wrap_checked (x y z : UInt64) (h : Uint64.addChecked x y = .ok z) :
    wrapAdd x y = z := by
  simp [wrapAdd, h]

def sample (m : Memory) (a : Args) : Nat := (decode m a.value).toNat
def chosen (m : Memory) (a : Args) : Nat := bucket (sample m a) a.boundSet.limits

structure Histogram where
  count : UInt64
  sum : UInt64
  buckets : Fin bucketCount → UInt64

theorem Histogram.eq_of_fields (x y : Histogram) (hc : x.count = y.count)
    (hs : x.sum = y.sum) (hb : x.buckets = y.buckets) : x = y := by
  cases x
  cases y
  cases hc
  cases hs
  cases hb
  rfl

def readHistogram (m : Memory) (a : Args) : Histogram :=
  ⟨decode m a.histogram, decode m (a.histogram + 8),
    fun i => decode m (bucketAddress a i.val)⟩

def observe (b : BoundSet) (v : UInt64) (h : Histogram) : Histogram :=
  ⟨wrapAdd h.count 1, wrapAdd h.sum v,
    fun i => if i.val = bucket v.toNat b.limits then wrapAdd (h.buckets i) 1 else h.buckets i⟩

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
    readHistogram m' a = observe a.boundSet (decode m a.value) (readHistogram m a)

def spec : Spec Args where
  name := "lantern_metrics_observe"
  entry := Entry
  readable := readable
  writable := writable
  state := writable
  result := result
  sufficient := fun _ _ => True
  secret := writable
  callees := []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  change result m a s m' at h
  rw [h.1]
  decide

theorem byte_within {p n i : Nat} (hf : Fits p n) (hi : i < n) :
    Within p n (addr (p + i)) := by
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem disjoint {p n q k : Nat} {address : Address} (h : Apart p n q k)
    (hp : Within p n address) (hq : Within q k address) : False := by
  unfold Within at hp hq
  rcases h with h | h <;> omega

/-- At the actual app helper boundary, every permitted offset is one whole
histogram in the 9200-byte AppMetrics layout, with the units indicated here. -/
inductive AppSite : Nat → BoundSet → Prop where
  | work (i : Fin 44) : AppSite (1424 + 112 * i.val) .work
  | epoch : AppSite 6712 .work
  | gossip (i : Fin 18) : AppSite (6824 + 112 * i.val) .work
  | step : AppSite 8840 .work
  | verification : AppSite 0 .default
  | reconstruction : AppSite 112 .default
  | computation : AppSite 224 .default
  | kzgBatch : AppSite 336 .kzg
  | attestation : AppSite 448 .delay
  | block : AppSite 560 .delay
  | anchor : AppSite 9088 .default

theorem AppSite.fits {offset : Nat} {b : BoundSet} (h : AppSite offset b) :
    offset + histogramBytes ≤ 9200 := by
  cases h with
  | work i => have hi := i.isLt; change 1424 + 112 * i.val + 112 ≤ 9200; omega
  | gossip i => have hi := i.isLt; change 6824 + 112 * i.val + 112 ≤ 9200; omega
  | _ => decide

theorem AppSite.aligned {offset : Nat} {b : BoundSet} (h : AppSite offset b) :
    offset % 8 = 0 := by
  cases h <;> omega

/-- The app helper passes an owned subspan and two initialized words from its frame. -/
structure AppCall (m : Memory) (a : Args) (appMetrics offset frame : Nat) (v : UInt64) : Prop where
  site : AppSite offset a.boundSet
  appAlign : appMetrics % 8 = 0
  appFits : Fits appMetrics 9200
  frameAlign : frame % 8 = 0
  frameFits : Fits frame 16
  appFrame : Apart appMetrics 9200 frame 16
  appDescriptors : Apart appMetrics 9200 a.descriptors descriptorBytes
  appLimits : Apart appMetrics 9200 a.limits limitsBytes
  histogram : a.histogram = appMetrics + offset
  selector : a.selector = frame
  value : a.value = frame + 8
  selectorStore : u64At m frame = a.boundSet.selector
  valueStore : u64At m (frame + 8) = v.toNat
  descriptorsAlign : a.descriptors % 8 = 0
  descriptorsFit : Fits a.descriptors descriptorBytes
  limitsAlign : a.limits % 8 = 0
  limitsFit : Fits a.limits limitsBytes
  tables : TablesLoaded m a

theorem AppCall.entry {a : Args} {m : Memory} {appMetrics offset frame : Nat} {v : UInt64}
    (h : AppCall m a appMetrics offset frame v) : Entry m a := by
  have hf := h.site.fits
  have ha := h.site.aligned
  have ham := h.appAlign
  have hm := h.appFits
  have hs := h.frameAlign
  have hsf := h.frameFits
  unfold Fits at hm hsf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.descriptorsAlign, h.descriptorsFit, h.limitsAlign, h.limitsFit,
    ?_, ?_, ?_, ?_, ?_, h.tables⟩
  · rw [h.histogram]; omega
  · unfold Fits; rw [h.histogram]; omega
  · rwa [h.selector]
  · unfold Fits; rw [h.selector]; omega
  · rw [h.value]; omega
  · unfold Fits; rw [h.value]; omega
  · rw [h.histogram, h.selector]
    rcases h.appFrame with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [h.histogram, h.value]
    rcases h.appFrame with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [h.histogram]
    rcases h.appDescriptors with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [h.histogram]
    rcases h.appLimits with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [h.selector]
    exact h.selectorStore

theorem AppCall.sample_eq {a : Args} {m : Memory} {appMetrics offset frame : Nat} {v : UInt64}
    (h : AppCall m a appMetrics offset frame v) : sample m a = v.toNat := by
  rw [sample, decode_nat, h.value, h.valueStore]

theorem decode_congr {m m' : Memory} {p : Nat}
    (h : ∀ i, i < 8 → m' (addr (p + i)) = m (addr (p + i))) :
    decode m' p = decode m p := by
  unfold decode SeenSize.ethRead
  congr 2
  ext i hi
  simp only [Vector.getElem_ofFn, byteAt, h i hi]

/-- A full little-endian word store and its byte frame. -/
structure WordWrite (m m' : Memory) (p : Nat) (v : UInt64) : Prop where
  word : u64At m' p = v.toNat
  outside : ∀ q, ¬Within p 8 q → m' q = m q

theorem WordWrite.decode {m m' : Memory} {p : Nat} {v : UInt64}
    (h : WordWrite m m' p v) : MetricsObserve.decode m' p = v := by
  apply UInt64.toNat_inj.mp
  rw [decode_nat, h.word]

theorem WordWrite.other {m m' : Memory} {p q : Nat} {v : UInt64}
    (h : WordWrite m m' p v) (hq : Fits q 8) (hpq : Apart p 8 q 8) :
    MetricsObserve.decode m' q = MetricsObserve.decode m q := by
  apply decode_congr
  intro i hi
  exact h.outside _ (fun hp => disjoint hpq hp (byte_within hq hi))

theorem Entry.bucketFit {m : Memory} {a : Args} (h : Entry m a)
    {i : Nat} (hi : i < bucketCount) : Fits (bucketAddress a i) 8 := by
  have hf := h.histogramFits
  have hb := bucket_fits hi
  unfold Fits at hf ⊢
  unfold bucketAddress
  omega

theorem Entry.descriptorFit {m : Memory} {a : Args} (h : Entry m a) :
    Fits (descriptor a) 12 := by
  have hf := h.descriptorsFit
  have hd := descriptors_fit a.boundSet
  unfold Fits at hf ⊢
  unfold descriptor
  omega

theorem Entry.limitFit {m : Memory} {a : Args} (h : Entry m a)
    {i : Nat} (hi : i < a.boundSet.count) : Fits (limit a i) 8 := by
  have hf := h.limitsFit
  have hl := limits_fit a.boundSet hi
  unfold Fits at hf ⊢
  unfold limit
  omega

theorem bucketApart (a : Args) {i j : Nat} (hne : i ≠ j) :
    Apart (bucketAddress a i) 8 (bucketAddress a j) 8 := by
  unfold bucketAddress bucketOffset
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

set_option maxHeartbeats 400000 in
theorem histogram_result {m m₁ m₂ m' : Memory} {a : Args} (he : Entry m a)
    (hcount : WordWrite m m₁ a.histogram (wrapAdd (decode m a.histogram) 1))
    (hsum : WordWrite m₁ m₂ (a.histogram + 8) (wrapAdd (decode m (a.histogram + 8)) (decode m a.value)))
    (hb : WordWrite m₂ m' (bucketAddress a (chosen m a)) (wrapAdd (decode m (bucketAddress a (chosen m a))) 1)) :
    result m a 0 m' := by
  have hc : Fits a.histogram 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  have hs : Fits (a.histogram + 8) 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  have apartCount (i : Nat) : Apart (bucketAddress a i) 8 a.histogram 8 := by
    unfold bucketAddress bucketOffset
    exact Or.inr (by omega)
  have apartSum (i : Nat) : Apart (bucketAddress a i) 8 (a.histogram + 8) 8 := by
    unfold bucketAddress bucketOffset
    exact Or.inr (by omega)
  unfold result
  refine ⟨rfl, Histogram.eq_of_fields (readHistogram m' a)
    (observe a.boundSet (decode m a.value) (readHistogram m a)) ?_ ?_ ?_⟩
  all_goals simp only [readHistogram, observe]
  · change decode m' a.histogram = wrapAdd (decode m a.histogram) 1
    rw [hb.other hc (apartCount _), hsum.other hc (Or.inr (by omega)), hcount.decode]
  · change decode m' (a.histogram + 8) = wrapAdd (decode m (a.histogram + 8)) (decode m a.value)
    rw [hb.other hs (apartSum _), hsum.decode]
  · funext i
    change decode m' (bucketAddress a i.val) =
      if i.val = chosen m a then wrapAdd (decode m (bucketAddress a i.val)) 1
      else decode m (bucketAddress a i.val)
    by_cases hi : i.val = chosen m a
    · rw [ite_eq_left hi, hi, hb.decode]
    · have hfit := he.bucketFit i.isLt
      have hsc : Apart (a.histogram + 8) 8 (bucketAddress a i.val) 8 := by
        unfold bucketAddress bucketOffset
        exact Or.inl (by omega)
      have hcc : Apart a.histogram 8 (bucketAddress a i.val) 8 := by
        unfold bucketAddress bucketOffset
        exact Or.inl (by omega)
      rw [ite_eq_right hi, hb.other hfit (bucketApart a (Ne.symm hi)), hsum.other hfit hsc, hcount.other hfit hcc]

end Lantern.Reference.MetricsObserve
