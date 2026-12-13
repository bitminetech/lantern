import LanternProofs.ARM64.lantern_committee_cache_init.Replay
import LanternProofs.ARM64.lantern_committee_cache_init.Witness
import LanternProofs.CommitteeCacheInitWrites

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r BytesRelation spFrame frameMem frameWrite wordAddr frameSlots)

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def fit (m : Lantern.Reference.Memory) (a : Args) : Prop := ok m a ∧ required m a ≤ a.extent
instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (fit m a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem foldMarkerBytes (mem : Arm64.Memory) (a : Args) (n : Nat) (is : List Nat)
    (h : ∀ i ∈ is, Fits (cursor a n i) 8) :
    (is.foldl (fun mem k => mem.write64 (addr (cursor a n k)) 0) mem).read8 =
      is.foldl (fun before k => writeWord before (cursor a n k) 0) mem.read8 := by
  induction is generalizing mem with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))]
    have hh := wordBytes mem (cursor a n i) 0 (h i (List.mem_cons_self))
    change (is.foldl (fun before k => writeWord before (cursor a n k) 0)
      (mem.write64 (addr (cursor a n i)) (addr 0)).read8) = _
    rw [hh]

private theorem headerBytes (mem : Arm64.Memory) (a : Args) (n : Nat)
    (h1 : Fits (a.cache + 8) 8) (h2 : Fits (a.cache + 16) 8) :
    (headerMem mem a n).read8 =
      writeWord (writeWord mem.read8 (a.cache + 8) n) (a.cache + 16) 0 := by
  unfold headerMem
  have h := wordBytes (mem.write64 (addr (a.cache + 8)) (addr n)) (a.cache + 16) 0 h2
  change ((mem.write64 (addr (a.cache + 8)) (addr n)).write64 (addr (a.cache + 16)) (addr 0)).read8 = _
  rw [h, wordBytes mem _ _ h1]

private theorem initializedBytes (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (hcap : required m a ≤ a.extent) :
    (markersMem (headerMem mem a (count m a)) a (count m a) 0 4).read8 =
      applyWrites mem.read8 a (count m a) := by
  let n := count m a
  have hw (w : Nat × Nat) (hh : w ∈ writes a n) : Fits w.1 8 := by
    have h := (writeRange m a hcap w hh).2.1
    have hf := he.2.2.2.2.1
    unfold Fits at *
    omega
  have h1 := hw (a.cache + 8, n) (by simp [writes, n])
  have h2 := hw (a.cache + 16, 0) (by simp [writes])
  have hi (i : Nat) (hm : i ∈ List.range 4) : Fits (cursor a n i) 8 :=
    cursorFits m a hcap he (Nat.le_of_lt (List.mem_range.mp hm))
  unfold markersMem
  simp only [Nat.zero_add, show (List.range 4).map (fun i => i) = List.range 4 by decide]
  change ((List.range 4).foldl (fun mem k => mem.write64 (addr (cursor a n k)) 0) (headerMem mem a n)).read8 = _
  rw [foldMarkerBytes _ _ _ _ hi, headerBytes _ _ _ h1 h2, applyWrites_expanded]
  simp only [show List.range 4 = [0, 1, 2, 3] by decide, List.foldl_cons, List.foldl_nil, cursor, n]

private theorem byteInitial {m₁ m₂ : Lantern.Reference.Memory} (a : Args) (n : Nat)
    (p : Lantern.Reference.Address) (h : m₁ p = m₂ p) :
    applyWrites m₁ a n p = applyWrites m₂ a n p := by
  unfold applyWrites
  generalize writes a n = ws
  induction ws generalizing m₁ m₂ with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    obtain ⟨b, v⟩ := w
    change writeWord m₁ b v p = writeWord m₂ b v p
    unfold writeWord
    split <;> simp_all

private theorem outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (rr : Replay e m a) (he : entry m a) (ha : admitted e m a) :
    result m a (rr.final.readReg64 (r 0)).toNat rr.final.mem.read8 := by
  have original (p : Lantern.Reference.Address) (hp : writable m a p) : (frameMem e.state).read8 p = m p :=
    ((frameWrite ha.2.stackBytes ha.2.stackRoom).outside p (fun hs => (ha.2.stackApart p hs).2.2 hp)).trans
      (ha.2.memory p)
  unfold result
  rw [rr.status, rr.mem]
  by_cases hf : ok m a
  · have eq := evaluate_fits a.preset (count m a) a.extent hf
    change evaluate a.preset (count m a) a.extent =
      (if required m a ≤ a.extent then Status.OK else Status.BUFFER_TOO_SMALL) at eq
    by_cases hc : required m a ≤ a.extent
    · rw [eq, ite_eq_left hc]
      simp only [expectedMem, hf, hc, true_and, ite_true]
      change (0 = Status.OK) ∧ _
      refine ⟨rfl, fun p hp => ?_⟩
      rw [initializedBytes _ _ _ he hc, ite_eq_left (show (addr Status.OK).toNat = Status.OK by decide)]
      exact byteInitial a (count m a) p (original p hp)
    · rw [eq, ite_eq_right hc]
      simp only [expectedMem, hc, and_false, ite_false]
      change (1 = Status.BUFFER_TOO_SMALL) ∧ _
      exact ⟨rfl, fun p hp => original p hp⟩
  · have ho : CommitteeCacheSize.maxValidators a.preset < count m a := Nat.lt_of_not_ge hf
    rw [evaluate_overflow _ _ _ ho]
    simp only [expectedMem, hf, false_and, ite_false]
    change (4 = Status.INVALID_OVERFLOW) ∧ _
    exact ⟨rfl, fun p hp => original p hp⟩

private def observedAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨true, spFrame e.state, 8⟩, ⟨true, spFrame e.state + 8, 8⟩, ⟨false, addr a.validators, 8⟩] ++
    (if ok m a then [⟨false, addr a.cache, 8⟩] else []) ++
    (if fit m a then (writes a (count m a)).map (fun p => ⟨true, addr p.1, 8⟩) else []) ++
    [⟨false, spFrame e.state, 8⟩, ⟨false, spFrame e.state + 8, 8⟩]

private theorem accessesExact (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses = observedAccess e m a := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [events, observedAccess, prefixEvents, capacityEvents, headerEvents, markersEvents,
      markerEvents, successEvent, closeEvents, fit, hf, hc, List.range_succ, writes, cursor,
      CommitteeCacheSize.cacheEntries]

private def visible (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private theorem accessWord {b : Nat} {q : Lantern.Reference.Address} {w : Bool}
    (hf : Fits b 8) (hq : q ∈ (DataAccess.addresses ⟨w, addr b, 8⟩)) :
    Within b 8 q := by
  change q ∈ (List.range 8).map (fun i => addr b + addr i) at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact wordAddr hf (List.mem_range.mp hi)

private theorem slotFiltered (e : Env) (b : BitVec 64) (w : Bool)
    (hf : Fits b.toNat 8) (hs : ∀ q, Within b.toNat 8 q → stack e q) :
    ((DataAccess.addresses ⟨w, b, 8⟩).filter (visible e)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro q hq
  have he : addr b.toNat = b := by simp
  have ht : q ∈ DataAccess.addresses ⟨w, addr b.toNat, 8⟩ := by rwa [he]
  simp [visible, hs q (accessWord hf ht)]

private theorem filterNothing {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons h t ih => simpa only [List.filter_cons, Bool.false_eq_true, ite_false] using ih

private theorem filterEverything {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [List.filter_cons, ite_true, ih]

private theorem observedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) : dataBytes e false (events e m a) =
      (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter (visible e) ++
      if ok m a then (DataAccess.addresses ⟨false, addr a.cache, 8⟩).filter (visible e) else [] := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots ha.2.stackBytes ha.2.stackRoom
  rw [dataBytes, accessesExact]
  change List.filter (visible e) _ = _
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [observedAccess, fit, hf, hc, List.filter_append, List.flatMap_append,
      List.filter_map, filterNothing, slotFiltered e _ false h0 hs0, slotFiltered e _ false h1 hs1,
      Function.comp_def]

private theorem observedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) : dataBytes e true (events e m a) =
      if fit m a then
        (((writes a (count m a)).map (fun w => DataAccess.mk true (addr w.1) 8)).flatMap DataAccess.addresses).filter
          (visible e)
      else [] := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots ha.2.stackBytes ha.2.stackRoom
  rw [dataBytes, accessesExact]
  change List.filter (visible e) _ = _
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [observedAccess, fit, hf, hc, List.filter_append, List.flatMap_append,
      List.filter_map, filterEverything, slotFiltered e _ true h0 hs0, slotFiltered e _ true h1 hs1, Function.comp_def]

private theorem observedCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (events e m a) = [] := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [calls, events, prefixEvents, capacityEvents, headerEvents, markerEvents, markersEvents,
      closeEvents, successEvent, hf, hc, List.range_succ]

private theorem observedStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (events e m a) ≤ 32 := by
  have hs : e.state.sp - spFrame e.state = 32 := by unfold spFrame; bv_omega
  apply stackUse_le_of_all
  intro ev hev
  have hAll : (events e m a).all (fun ev => (ev.low == spFrame e.state) || (ev.low == e.state.sp)) = true := by
    by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
      simp [events, prefixEvents, capacityEvents, headerEvents, markerEvents, markersEvents, closeEvents,
       successEvent, hf, hc, List.range_succ]
  have h := List.all_eq_true.mp hAll ev hev
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> simp [h, hs]

private theorem observedSteps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [events, prefixEvents, capacityEvents, headerEvents, markerEvents, markersEvents, closeEvents,
      successEvent, hf, hc, List.range_succ, stepBound]

theorem sameEvents (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hb : e₁.base = e₂.base) (hs : e₁.state.sp = e₂.state.sp)
    (hn : count m₁ a = count m₂ a) : events e₁ m₁ a = events e₂ m₂ a := by
  unfold events ok required
  change u64At m₁ a.validators = u64At m₂ a.validators at hn
  simp [prefixEvents, capacityEvents, headerEvents, markerEvents, markersEvents, closeEvents, successEvent,
    spFrame, count, hb, hs, hn]

private theorem execution_eq (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (rr : Replay e m a) {f : State} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = rr.final ∧ run = project e rr.final (events e m a) := by
  obtain ⟨trace, walked, projected⟩ := h
  obtain ⟨rfl, rfl⟩ := walked.unique rr.walked
  exact ⟨rfl, projected⟩

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (rr : Replay e m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e rr.final (events e m a)) := by
  constructor
  · exact outcome e m a rr he ha
  · intro q hq
    change q ∈ dataBytes e true (events e m a) at hq
    rw [observedWrites e m a ha] at hq
    by_cases hfit : fit m a
    · rw [ite_eq_left hfit] at hq
      obtain ⟨d, hde, hd⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hde
      have hr := writeRange m a hfit.2 w hw
      have hb := he.2.2.2.2.1
      have hf : Fits w.1 8 := by unfold Fits at *; omega
      have hs := accessWord hf hd
      have hwritable : writable m a q := by
        change Within a.cache a.extent q
        unfold Within at hs ⊢
        exact ⟨by have hlow := hr.1; omega, by have hhigh := hr.2.1; omega⟩
      exact Or.inl hwritable
    · simp [hfit] at hq
  · intro q hq
    change q ∈ dataBytes e false (events e m a) at hq
    rw [observedReads e m a ha, List.mem_append] at hq
    apply Or.inl
    rcases hq with h | h
    · exact Or.inl (accessWord he.2.1 (List.mem_filter.mp h).1)
    · by_cases ho : ok m a
      · rw [ite_eq_left ho] at h
        have hm := he.2.2.2.1
        have hf := he.2.2.2.2.1
        have hb : Fits a.cache 8 := by unfold Fits at *; omega
        exact Or.inr (accessWord hb (List.mem_filter.mp h).1)
      · simp [ho] at h
  · intro q hq _ hs
    exact (rr.footprint.outside q hq).trans
      (((frameWrite ha.2.stackBytes ha.2.stackRoom).outside q hs).trans (ha.2.memory q))
  · intro _ _ h
    exact h.elim
  · intro _
    change ([] : List Lantern.Models.OS.BoundaryCall) = []
    rfl
  · intro c hc
    simp only [project] at hc
    rw [observedCalls] at hc
    exact (List.not_mem_nil hc).elim
  · simpa only [project, spec] using observedStack e m a
  · simpa only [project] using observedSteps e m a
  · simp only [project, spec]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨rr⟩ := replay e m a ha he
  let projected := project e rr.final (events e m a)
  have hex : Exec e rr.final projected := ⟨_, rr.walked, rfl⟩
  refine ⟨⟨rr.final, projected, hex⟩, ?_⟩
  intro f run hx
  change State at f
  obtain ⟨hf, hr⟩ := execution_eq e m a rr hx
  rw [hf, hr]
  exact ⟨projectedGuarantees e m a he ha rr, rr.returned⟩

theorem controlTrace (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : State) (events₁ events₂ : List Event)
    (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ha₁ : admitted e₁ m₁ a) (ha₂ : admitted e₂ m₂ a)
    (hp : SamePublic e₁ e₂)
    (hm : ∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (h₁ : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ events₁)
    (h₂ : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ events₂) :
    events₁ = events₂ := by
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hE₁⟩ := h₁.unique r₁.walked
  obtain ⟨_, hE₂⟩ := h₂.unique r₂.walked
  rcases hp with ⟨hb, _, _, _, _, hsp, _⟩
  rw [hE₁, hE₂]
  exact sameEvents e₁ e₂ m₁ m₂ a hb hsp (publicCount m₁ m₂ a he₁ (fun p h => hm p h (fun hn => hn h)))

private def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Event, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

/-- Equal public inputs produce the same sequence of retired instruction addresses. -/
def ControlTrace : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    entry m₁ a → entry m₂ a → admitted e₁ m₁ a → admitted e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem pcTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  obtain ⟨t₁, h₁, rfl⟩ := hx₁
  obtain ⟨t₂, h₂, rfl⟩ := hx₂
  exact congrArg (List.map Event.pc) (controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hp hm h₁ h₂)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, ht₁⟩ := execution_eq e₁ m₁ a r₁ hx₁
  obtain ⟨_, ht₂⟩ := execution_eq e₂ m₂ a r₂ hx₂
  rcases hpub with ⟨hb, ht, _, hz, _, hs, _⟩
  have hn := publicCount m₁ m₂ a he₁ (fun p h => hmem p h (fun hn => hn h))
  have hE := sameEvents e₁ e₂ m₁ m₂ a hb hs hn
  have hv : visible e₁ = visible e₂ := by
    funext p
    have hstack : stack e₁ p ↔ stack e₂ p := by unfold stack; rw [hz, hs]
    have himage : image e₁ p ↔ image e₂ p := by unfold image; rw [hb, ht]
    unfold visible
    rw [decide_eq_decide.mpr hstack, decide_eq_decide.mpr himage]
  have hbytes (b : Bool) :
      dataBytes e₁ b (events e₁ m₁ a) = dataBytes e₂ b (events e₂ m₂ a) := by
    unfold dataBytes
    change List.filter (visible e₁) _ = List.filter (visible e₂) _
    rw [hE, hv]
  rw [ht₁, ht₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simpa only [project] using hbytes false
  · simpa only [project] using hbytes true
  · simpa only [project] using (observedCalls e₁ m₁ a).trans (observedCalls e₂ m₂ a).symm
  · simpa only [project] using congrArg List.length hE

end Lantern.Proofs.ARM64.lantern_committee_cache_init

namespace Lantern.ARM64.lantern_committee_cache_init

abbrev machine := Lantern.Proofs.ARM64.lantern_committee_cache_init.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_committee_cache_init.stepBound

theorem equal : Lantern.Reference.CommitteeCacheInit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_committee_cache_init.equal

theorem publicTrace : Lantern.Reference.CommitteeCacheInit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_committee_cache_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_committee_cache_init.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_committee_cache_init.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_committee_cache_init.pcTrace

end Lantern.ARM64.lantern_committee_cache_init
