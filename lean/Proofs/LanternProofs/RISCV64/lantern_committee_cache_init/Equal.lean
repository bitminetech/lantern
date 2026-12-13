import LanternProofs.RISCV64.lantern_committee_cache_init.Replay
import LanternProofs.RISCV64.lantern_committee_cache_init.Witness

namespace Lantern.RISCV64.lantern_committee_cache_init

open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def fit (m : Memory) (a : Args) : Prop := ok m a ∧ required m a ≤ a.extent
instance (m : Memory) (a : Args) : Decidable (fit m a) := inferInstanceAs (Decidable (ok m a ∧ required m a ≤ a.extent))

private theorem statusWord (p : Preset) (n extent : Nat) :
    (addr (evaluate p n extent)).toNat = evaluate p n extent := by
  by_cases hf : n ≤ CommitteeCacheSize.maxValidators p
  · rw [evaluate_fits _ _ _ hf]
    split <;> rfl
  · rw [evaluate_overflow _ _ _ (by omega)]
    rfl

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

private theorem outcome (e : Env) (m : Memory) (a : Args) (rr : Replay e m a)
    (ha : admitted e m a) : result m a (rr.final.cpu.reg 10#5).toNat rr.final.cpu.mem := by
  have original (p : Address) (hp : writable m a p) : frameMem e p = m p :=
    (frameOutside ha.1 p (fun hs => (ha.1.stackApart p hs).2.2 hp)).trans (ha.1.memory p)
  unfold result
  rw [rr.status, statusWord, rr.mem]
  refine ⟨rfl, ?_⟩
  intro q hq
  by_cases h : evaluate a.preset (count m a) a.extent = Status.OK
  · rw [ite_eq_left h, ite_eq_left h]
    exact byteInitial a (count m a) q (original q hq)
  · rw [ite_eq_right h, ite_eq_right h]
    exact original q hq

private theorem outside (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (rr : Replay e m a) (p : Address) (hw : ¬writable m a p) (hs : ¬stack e p) :
    rr.final.cpu.mem p = m p := by
  rw [rr.mem]
  have frame := (frameOutside ha.1 p hs).trans (ha.1.memory p)
  by_cases hf : ok m a
  · have eq := evaluate_fits a.preset (count m a) a.extent hf
    change evaluate a.preset (count m a) a.extent =
      (if required m a ≤ a.extent then Status.OK else Status.BUFFER_TOO_SMALL) at eq
    by_cases hc : required m a ≤ a.extent
    · rw [eq, ite_eq_left hc, ite_eq_left rfl, writesOutside m a hc _ p hw]
      exact frame
    · rw [eq, ite_eq_right hc, ite_eq_right (by decide)]
      exact frame
  · rw [evaluate_overflow _ _ _ (Nat.lt_of_not_ge hf), ite_eq_right (by decide)]
    exact frame

private def observedAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨true, frameSlot e, 8⟩, ⟨false, addr a.validators, 8⟩] ++
    (if ok m a then [⟨false, addr a.cache, 8⟩] else []) ++
    (if fit m a then (writes a (count m a)).map (fun p => ⟨true, addr p.1, 8⟩) else []) ++
    [⟨false, frameSlot e, 8⟩]

private theorem accessesExact (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses = observedAccess e m a := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [events, observedAccess, prefixEvents, frameEvents, guardEvents, capacityEvents, headerEvents, marksEvents,
      markerEvents, successEvent, exitEvents, fit, hf, hc, List.range_succ, writes, cursor,
      CommitteeCacheSize.cacheEntries]

private def visible (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private theorem accessWord {b : Nat} {q : Lantern.Reference.Address} {w : Bool}
    (hf : Fits b 8) (hq : q ∈ (DataAccess.addresses ⟨w, addr b, 8⟩)) :
    Within b 8 q := by
  change q ∈ (List.range 8).map (fun i => addr b + addr i) at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact fitWord hf (List.mem_range.mp hi)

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
  obtain ⟨hw, _, hs⟩ := frameProps ha.1
  rw [dataBytes, accessesExact]
  change List.filter (visible e) _ = _
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [observedAccess, fit, hf, hc, List.filter_append, List.flatMap_append,
      List.filter_map, filterNothing, slotFiltered e _ false hw.noWrap hs,
      Function.comp_def]

private theorem observedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) : dataBytes e true (events e m a) =
      if fit m a then
        (((writes a (count m a)).map (fun w => DataAccess.mk true (addr w.1) 8)).flatMap DataAccess.addresses).filter
          (visible e)
      else [] := by
  obtain ⟨hw, _, hs⟩ := frameProps ha.1
  rw [dataBytes, accessesExact]
  change List.filter (visible e) _ = _
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [observedAccess, fit, hf, hc, List.filter_append, List.flatMap_append,
      List.filter_map, filterEverything, slotFiltered e _ true hw.noWrap hs, Function.comp_def]

private theorem observedCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (events e m a) = [] := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [calls, events, prefixEvents, frameEvents, guardEvents, capacityEvents, headerEvents, markerEvents, marksEvents,
      exitEvents, successEvent, hf, hc, List.range_succ]

private theorem observedStack (e : Env) (m : Memory) (a : Args) :
    stackUse e (events e m a) ≤ 32 := by
  have hsp : e.cpu.reg 2#5 - frameSP e = 32#64 := by
    unfold frameSP lantern_committee_cache_size.frameSP
    bv_omega
  have ht : (e.cpu.reg 2#5 - frameSP e).toNat = 32 := congrArg BitVec.toNat hsp
  have hz : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have ht' : (e.cpu.reg 2 - frameSP e).toNat = 32 := ht
  have hz' : (e.cpu.reg 2 - e.cpu.reg 2#5).toNat = 0 := hz
  unfold stackUse
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp only [events, prefixEvents, frameEvents, guardEvents, capacityEvents, headerEvents,
      marksEvents, markerEvents, successEvent, exitEvents, hf, hc, ↓reduceIte, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, ht', hz',
      Nat.max_self, Nat.zero_le, Nat.max_eq_left] <;> decide

private theorem observedSteps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  by_cases hf : ok m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp [events, prefixEvents, frameEvents, guardEvents, capacityEvents, headerEvents, markerEvents, marksEvents, exitEvents,
      successEvent, hf, hc, List.range_succ, stepBound]

theorem sameEvents (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hb : e₁.base = e₂.base) (hs : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5)
    (hn : count m₁ a = count m₂ a) : events e₁ m₁ a = events e₂ m₂ a := by
  unfold events ok required
  change u64At m₁ a.validators = u64At m₂ a.validators at hn
  simp [prefixEvents, frameEvents, guardEvents, marksEvents, frameEvents, guardEvents, capacityEvents, headerEvents, markerEvents, marksEvents, exitEvents, successEvent,
    frameSP, frameSlot, lantern_committee_cache_size.frameSP, lantern_committee_cache_size.frameSlot, count, hb, hs, hn]

private theorem execution_eq (e : Env) (m : Memory) (a : Args)
    (rr : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (h : exec e f run) :
    f = rr.final ∧ run = project e rr.final.cpu (events e m a) := by
  obtain ⟨trace, walked, projected⟩ := h
  obtain ⟨hm, hs, he⟩ := walked.unique rr.walked
  have stateEq : f = rr.final := by
    calc
      f = Final.mk f.sail f.cpu := rfl
      _ = Final.mk rr.final.sail rr.final.cpu := by rw [hm, hs]
      _ = rr.final := rfl
  exact ⟨stateEq, by simpa only [hs, he] using projected⟩

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (rr : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e rr.final.cpu (events e m a)) := by
  constructor
  · exact outcome e m a rr ha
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
    exact outside e m a ha rr q hq hs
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

private theorem scalarEqual : spec.Equal .riscv64 stepBound scalarMachine := by
  intro e m a he ha
  change Env at e
  obtain ⟨rr⟩ := replay e m a ha he
  let projected := project e rr.final.cpu (events e m a)
  have hex : exec e rr.final projected := ⟨_, rr.walked, rfl⟩
  refine ⟨⟨rr.final, projected, hex⟩, ?_⟩
  intro f run hx
  change Final at f
  obtain ⟨hf, hr⟩ := execution_eq e m a rr hx
  rw [hf, hr]
  exact ⟨projectedGuarantees e m a he ha rr, rr.returned⟩

theorem eventTrace (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (events₁ events₂ : List Event)
    (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ha₁ : admitted e₁ m₁ a) (ha₂ : admitted e₂ m₂ a)
    (hp : SamePublic e₁ e₂)
    (hm : ∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (h₁ : SailWalk e₁.sail e₁.cpu f₁.sail f₁.cpu events₁)
    (h₂ : SailWalk e₂.sail e₂.cpu f₂.sail f₂.cpu events₂) :
    events₁ = events₂ := by
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, _, hE₁⟩ := h₁.unique r₁.walked
  obtain ⟨_, _, hE₂⟩ := h₂.unique r₂.walked
  rcases hp with ⟨hb, _, _, _, _, _, hsp, _⟩
  rw [hE₁, hE₂]
  exact sameEvents e₁ e₂ m₁ m₂ a hb hsp (publicCount m₁ m₂ a he₁ (fun p h => hm p h (fun hn => hn h)))

private def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Address) : Prop :=
  ∃ trace : List Event, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- Equal public inputs produce the same sequence of retired instruction addresses. -/
theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Address) (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a) (hp : machine.samePublic e₁ e₂)
    (hm : ∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hx₁ : controlExecution e₁ f₁ pcs₁) (hx₂ : controlExecution e₂ f₂ pcs₂) : pcs₁ = pcs₂ := by
  obtain ⟨t₁, h₁, rfl⟩ := hx₁
  obtain ⟨t₂, h₂, rfl⟩ := hx₂
  exact congrArg (List.map Event.pc) (eventTrace e₁.raw e₂.raw m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hp hm h₁ h₂)

private theorem scalarPublicTrace : spec.PublicTrace scalarMachine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, ht₁⟩ := execution_eq e₁ m₁ a r₁ hx₁
  obtain ⟨_, ht₂⟩ := execution_eq e₂ m₂ a r₂ hx₂
  rcases hpub with ⟨hb, ht, _, hz, _, _, hs, _⟩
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

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  exact scalarEqual e.raw m a he ha

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  exact scalarPublicTrace e₁.raw e₂.raw m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂

end Lantern.RISCV64.lantern_committee_cache_init
