import LanternProofs.ARM64.lantern_metrics_observe.Finish

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Replay (e : Env) (m : RMemory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (path e m a)
  result : MetricsObserve.result m a (val final 0).toNat final.mem.read8
  abi : Returned e final ∧ floatingState final = floatingState e.state
  frame : ∀ q, ¬MetricsObserve.writable m a q → final.mem.read8 q = m q

theorem replay (e : Env) (m : RMemory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨r, hm⟩ := ha.1
  obtain ⟨s⟩ := start e m a he ha
  obtain ⟨t⟩ := select e m a he hm ha.2.running s
  have ht := s.preserved.trans t.preserved
  have hh : Head e m a t.state 0 :=
    ⟨t.pc, t.mem.symm ▸ s.code, ht.sp, ht.status.trans ha.2.running, t.hist, t.value,
      t.count, t.ptr, t.index, t.edge, t.edgeRead⟩
  obtain ⟨u, wu, hu, memu, presu⟩ := scanMany hm hh (chosen m a) (Nat.le_refl _)
  obtain ⟨v, wv, hv, fv⟩ := scanStop hm hu
  have mem : v.mem = s.state.mem := fv.mem.trans (memu.trans t.mem)
  have hpres := (ht.trans presu).trans fv.preserved
  obtain ⟨f⟩ := finish e m a he ha hm s hv hpres mem (fv.hist.trans hu.hist) (fv.index.trans hu.index)
  have hbucket := f.bucketWrite
  rw [mem] at hbucket
  have hresult := histogram_result he s.countWrite s.sumWrite hbucket
  rw [← f.status] at hresult
  have w := (((s.walked.append t.walked).append wu).append wv).extend f.walked
  exact ⟨⟨f.state, w, hresult, f.abi, f.frame⟩⟩

private def AccessSafe (m : RMemory) (a : Args) (x : DataAccess) : Prop :=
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

private def eventAccesses (l : List Event) : List DataAccess := l.flatMap Event.accesses

private theorem pathAccess {e : Env} {m : RMemory} {a : Args} (he : Entry m a)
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

private theorem projectedAccess (e : Env) (m : RMemory) (a : Args) (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (path e m a)) :
    if w then MetricsObserve.writable m a p else MetricsObserve.readable m a p := by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  have hw : x.write = w := beq_iff_eq.mp (List.mem_filter.mp hx).2
  simpa only [hw] using pathAccess he (List.mem_filter.mp hx).1 p hp

private theorem bounds (e : Env) (m : RMemory) (a : Args) :
    (path e m a).length ≤ stepBound m a := by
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
  unfold path stepBound
  simp only [List.length_append, hscan, List.length_range]
  change 6 + 9 + 8 * chosen m a + _ + 6 ≤ 15 + 8 * 11 + 5 + 6
  omega

private theorem eventShape {e : Env} {m : RMemory} {a : Args} {x : Event} (hx : x ∈ path e m a) :
    x.low = e.state.sp ∧ x.target = none := by
  simp only [path, List.mem_append] at hx
  rcases hx with ((((h | h) | h) | h) | h)
  · simp only [startTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp h
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · by_cases hstop : chosen m a = a.boundSet.count <;>
      simp only [stopTrace, hstop, ite_true, ite_false, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem pathCalls (e : Env) (m : RMemory) (a : Args) : calls e (path e m a) = [] := by
  unfold calls
  apply List.filterMap_eq_nil_iff.mpr
  intro x hx
  rw [(eventShape hx).2]
  rfl

private theorem pathStack (e : Env) (m : RMemory) (a : Args) : stackUse e (path e m a) = 0 := by
  have h (xs : List Event) (hs : ∀ x ∈ xs, x.low = e.state.sp) : stackUse e xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := hs x (by simp)
      have htail : ∀ y ∈ xs, y.low = e.state.sp := fun y hy => hs y (List.mem_cons_of_mem _ hy)
      unfold stackUse at *
      simp only [List.map_cons, List.foldl_cons, hx, BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact ih htail
  apply h
  exact fun x hx => (eventShape hx).1

private theorem guaranteesOf (e : Env) (m : RMemory) (a : Args) (run : Lantern.Contract.Run)
    (hresult : MetricsObserve.result m a run.status run.after)
    (hreads : ∀ p ∈ run.reads, MetricsObserve.readable m a p)
    (hwrites : ∀ p ∈ run.writes, MetricsObserve.writable m a p)
    (hframe : ∀ p, ¬MetricsObserve.writable m a p → run.after p = m p)
    (hstack : run.stack ≤ 0) (hsteps : run.steps ≤ stepBound m a)
    (hcalls : run.calls = []) (heffects : run.effects = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a run := by
  refine ⟨hresult, fun p hp => Or.inl (hwrites p hp), fun p hp => Or.inl (hreads p hp),
    fun p hp _ _ => hframe p hp, fun h _ _ => (h hresult.1).elim,
    fun _ => heffects, ?_, hstack, hsteps, heffects⟩
  intro c hc
  rw [hcalls] at hc
  exact (List.not_mem_nil hc).elim

private theorem guaranteesTrace (e : Env) (m : RMemory) (a : Args) (f : State) (tr : List Event)
    (hresult : MetricsObserve.result m a (val f 0).toNat f.mem.read8)
    (hframe : ∀ p, ¬MetricsObserve.writable m a p → f.mem.read8 p = m p)
    (hreads : ∀ p ∈ dataBytes e false tr, MetricsObserve.readable m a p)
    (hwrites : ∀ p ∈ dataBytes e true tr, MetricsObserve.writable m a p)
    (hstack : stackUse e tr ≤ 0) (hsteps : tr.length ≤ stepBound m a)
    (hcalls : calls e tr = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f tr) :=
  guaranteesOf e m a (project e f tr) hresult hreads hwrites hframe hstack hsteps hcalls rfl

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a he ha
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, rfl⟩⟩, ?_⟩
  intro f rn hr
  obtain ⟨tr, hw, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := hw.unique r.walked
  have hg := guaranteesTrace e m a r.final (path e m a) r.result r.frame
    (projectedAccess e m a he false) (projectedAccess e m a he true)
    (Nat.le_of_eq (pathStack e m a)) (bounds e m a) (pathCalls e m a)
  exact ⟨hg, r.abi⟩

private theorem chosenPublic {m₁ m₂ : RMemory} {a : Args} (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    chosen m₁ a = chosen m₂ a := by
  have hword : u64At m₁ a.value = u64At m₂ a.value := by
    apply readLE_same
    intro j hj
    have hv := byte_within he.valueFits hj
    exact h _ (Or.inr (Or.inr (Or.inl hv))) (fun hw => disjoint he.apartValue hw hv)
  unfold chosen sample
  rw [decode_nat, decode_nat, hword]

private theorem pathPublic {e₁ e₂ : Env} {m₁ m₂ : RMemory} {a : Args}
    (hpub : SamePublic e₁ e₂) (hk : chosen m₁ a = chosen m₂ a) :
    path e₁ m₁ a = path e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := hpub
  simp only [path, startTrace, setupTrace, scanTrace, stopTrace, finishTrace, event, hb, hsp, hk]

private theorem dataPublic {e₁ e₂ : Env} {evs : List Event}
    (w : Bool) (hpub : SamePublic e₁ e₂) : dataBytes e₁ w evs = dataBytes e₂ w evs := by
  obtain ⟨hb, hs, _, hbnd, _, hsp, _⟩ := hpub
  have hi : ∀ p, image e₁ p = image e₂ p := by intro p; simp only [image, hb, hs]
  have ht : ∀ p, stack e₁ p = stack e₂ p := by intro p; simp only [stack, hsp, hbnd]
  simp only [dataBytes, hi, ht]

private theorem actualRun {e : Env} {m : RMemory} {a : Args} (r : Replay e m a)
    {f : State} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e m a) := by
  obtain ⟨es, w, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := w.unique r.walked
  exact ⟨rfl, rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨_, hr₁⟩ := actualRun r₁ ex₁
  obtain ⟨_, hr₂⟩ := actualRun r₂ ex₂
  have htrace := pathPublic hpub (chosenPublic he₁ hmem)
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, (pathCalls e₁ m₁ a).trans (pathCalls e₂ m₂ a).symm, rfl, congrArg List.length htrace⟩
  · rw [htrace]; exact dataPublic false hpub
  · rw [htrace]; exact dataPublic true hpub

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ es, DWalk e.prog e.mkEvent 0 e.state f es ∧ pcs = es.map Event.pc

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : RMemory) (a : Args) (f₁ f₂ : State) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨es₁, w₁, rfl⟩ := ex₁
  obtain ⟨es₂, w₂, rfl⟩ := ex₂
  rw [(w₁.unique r₁.walked).2, (w₂.unique r₂.walked).2, pathPublic hpub (chosenPublic he₁ hmem)]

end Lantern.Proofs.ARM64.lantern_metrics_observe
