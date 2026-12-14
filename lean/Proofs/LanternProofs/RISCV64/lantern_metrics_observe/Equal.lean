import LanternProofs.RISCV64.lantern_metrics_observe.Finish

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  result : MetricsObserve.result m a (final.cpu.reg 10).toNat final.cpu.mem
  abi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  frame : ∀ q, ¬writable m a q → final.cpu.mem q = m q

theorem replay (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨⟨r, hm⟩, h⟩ := ha
  obtain ⟨s⟩ := start e m a he hm h
  obtain ⟨sel⟩ := select e m a he hm h s
  obtain ⟨c, w, hc⟩ := scanMany he hm h sel.head (chosen m a) (Nat.le_refl _)
  obtain ⟨d, wd, hd⟩ := scanStop he hm h hc
  have hmem := hd.mem.trans hc.mem
  have hhist := (hd.reg 10 (by decide)).trans hc.hist
  have hidx := (hd.reg 29 (by decide)).trans hc.index
  obtain ⟨f⟩ := finish e m a he hm h s hmem (hd.keep hc.preserved) hhist hidx
  have hw := histogram_result he s.countWrite s.sumWrite f.word
  rw [← f.status] at hw
  have wp := ((s.walk.append sel.walk).append w).append wd
  have allWalk := wp.extend f.walk
  have hsys := wp.system.trans f.system
  rw [s.entryCpu, s.entrySail] at allWalk
  rw [s.entrySail] at hsys
  exact ⟨⟨f.final, allWalk, hw, ⟨f.abi, hsys⟩, f.frame⟩⟩

private def AccessSafe (m : Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ p ∈ x.addresses, if x.write then MetricsObserve.writable m a p else MetricsObserve.readable m a p

private theorem withinAccess {p n : Nat} {w : Bool} (hf : Fits p n) {q : Lantern.Reference.Address}
    (hq : q ∈ (DataAccess.mk w (addr p) n).addresses) : Within p n q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [addAt]
  exact byte_within hf (List.mem_range.mp hi)

private theorem histSafe {m : Memory} {a : Args} (he : Entry m a)
    {offset : Nat} (h : offset + 8 ≤ histogramBytes) (w : Bool) :
    AccessSafe m a ⟨w, addr (a.histogram + offset), 8⟩ := by
  have hf : Fits (a.histogram + offset) 8 := Nat.le_trans (by omega : a.histogram + offset + 8 ≤ a.histogram + histogramBytes) he.histogramFits
  intro p hp
  have hw := partialWrite (m := m) h (withinAccess hf hp)
  cases w
  · exact Or.inl hw
  · exact hw

private theorem descriptorSafe {m : Memory} {a : Args} (he : Entry m a)
    (off : Nat) (ho : off ≤ 8) : AccessSafe m a (readEvent (addr (descriptor a + off)) 4) := by
  intro p hp
  exact descriptorReadable off ho p (withinAccess (descriptorFits he off ho) hp)

private theorem edgeSafe {m : Memory} {a : Args} (he : Entry m a)
    (i : Nat) (hi : i < a.boundSet.count) : AccessSafe m a (readEvent (addr (limit a i))) := by
  intro p hp
  exact limitsReadable hi p (withinAccess (he.limitFit hi) hp)

private def eventAccesses (l : List Event) : List DataAccess := l.flatMap Event.accesses

private theorem pathAccess {e : Env} {m : Memory} {a : Args} (he : Entry m a)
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

private theorem projectedAccess (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e m a)) :
    if w then MetricsObserve.writable m a p else MetricsObserve.readable m a p := by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  have hw : x.write = w := beq_iff_eq.mp (List.mem_filter.mp hx).2
  simpa only [hw] using pathAccess he (List.mem_filter.mp hx).1 p hp

private theorem bounds (e : Env) (m : Memory) (a : Args) :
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

private theorem eventShape {e : Env} {m : Memory} {a : Args} {x : Event} (hx : x ∈ events e m a) :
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

private theorem pathCalls (e : Env) (m : Memory) (a : Args) : calls e (events e m a) = [] := by
  unfold calls
  apply List.filterMap_eq_nil_iff.mpr
  intro x hx
  rw [(eventShape hx).2]
  rfl

private theorem pathStack (e : Env) (m : Memory) (a : Args) : stackUse e (events e m a) = 0 := by
  have h (xs : List Event) (hs : ∀ x ∈ xs, x.sp = e.cpu.reg 2) : stackUse e xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := hs x (by simp)
      have htail : ∀ y ∈ xs, y.sp = e.cpu.reg 2 := fun y hy => hs y (List.mem_cons_of_mem _ hy)
      unfold stackUse at *
      simp only [List.map_cons, List.foldl_cons, hx, BitVec.sub_self, BitVec.toNat_zero, Nat.max_self]
      exact ih htail
  apply h
  exact fun x hx => (eventShape hx).1

private theorem guaranteesOf (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (hresult : MetricsObserve.result m a run.status run.after)
    (hreads : ∀ p ∈ run.reads, MetricsObserve.readable m a p)
    (hwrites : ∀ p ∈ run.writes, MetricsObserve.writable m a p)
    (hframe : ∀ p, ¬MetricsObserve.writable m a p → run.after p = m p)
    (hstack : run.stack ≤ 0) (hsteps : run.steps ≤ stepBound m a)
    (hcalls : run.calls = []) (heffects : run.effects = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
  refine ⟨hresult, fun p hp => Or.inl (hwrites p hp), fun p hp => Or.inl (hreads p hp),
    fun p hp _ _ => hframe p hp, fun h _ _ => (h hresult.1).elim,
    fun _ => heffects, ?_, hstack, hsteps, heffects⟩
  intro c hc
  rw [hcalls] at hc
  exact (List.not_mem_nil hc).elim

private theorem finalEq {f g : Final} (hs : f.sail = g.sail) (hc : f.cpu = g.cpu) : f = g := by
  cases f
  cases g
  cases hs
  cases hc
  rfl

private theorem actualWalk {e : Env} {m : Memory} {a : Args} (h : admitted e m a)
    (r : Replay e m a) {f : Final} {es : List Event} (w : e.execRun e.sail e.cpu f.sail f.cpu es) :
    f = r.final ∧ es = events e m a := by
  obtain ⟨_, hm⟩ := h.1
  rw [hm.walk] at w
  obtain ⟨h₁, h₂, h₃⟩ := w.unique r.walked
  exact ⟨finalEq h₁ h₂, h₃⟩

private theorem actualRun {e : Env} {m : Memory} {a : Args} (h : admitted e m a) (r : Replay e m a)
    {f : Final} {run : Lantern.Contract.Run} (hex : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e m a) := by
  obtain ⟨es, w, rfl⟩ := hex
  obtain ⟨rfl, rfl⟩ := actualWalk h r w
  exact ⟨rfl, rfl⟩

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e m a)) := by
  have hs : stackUse e (events e m a) ≤ 0 := by rw [pathStack]; exact Nat.le_refl 0
  have hd : (events e m a).length ≤ stepBound m a := bounds e m a
  have hc : calls e (events e m a) = [] := pathCalls e m a
  let run := project e r.final.cpu (events e m a)
  apply guaranteesOf e m a run
  · exact r.result
  · exact projectedAccess e m a he false
  · exact projectedAccess e m a he true
  · exact r.frame
  · dsimp only [run, project]
    exact hs
  · dsimp only [run, project]
    exact hd
  · dsimp only [run, project]
    exact hc
  · rfl

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a he ha
  let es := events e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    obtain ⟨_, hm⟩ := ha.1
    rw [hm.walk]
    exact r.walked
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hr⟩ := actualRun ha r hx
  exact ⟨hr.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.abi⟩

private theorem chosenPublic {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    chosen m₁ a = chosen m₂ a := by
  have hword : u64At m₁ a.value = u64At m₂ a.value := by
    apply readLE_same
    intro j hj
    have hv := byte_within he.valueFits hj
    exact h _ (Or.inr (Or.inr (Or.inl hv))) (fun hw => disjoint he.apartValue hw hv)
  unfold chosen sample
  rw [decode_nat, decode_nat, hword]

private theorem eventsPublic {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hpub : SamePublic e₁ e₂) (hk : chosen m₁ a = chosen m₂ a) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, _, hsp, _⟩ := hpub
  simp only [events, initTrace, setupTrace, scanTrace, stopTrace, finishTrace, event, hb, hsp, hk]

private theorem dataPublic {e₁ e₂ : Env} {evs : List Event}
    (w : Bool) (hpub : SamePublic e₁ e₂) : dataBytes e₁ w evs = dataBytes e₂ w evs := by
  obtain ⟨hb, hs, _, hbnd, _, _, hsp, _⟩ := hpub
  have hi : ∀ p, image e₁ p = image e₂ p := by intro p; simp only [image, hb, hs]
  have ht : ∀ p, stack e₁ p = stack e₂ p := by intro p; simp only [stack, hsp, hbnd]
  simp only [dataBytes, hi, ht]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨_, hr₁⟩ := actualRun ha₁ r₁ ex₁
  obtain ⟨_, hr₂⟩ := actualRun ha₂ r₂ ex₂
  have htrace := eventsPublic hpub (chosenPublic he₁ hmem)
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, (pathCalls e₁ m₁ a).trans (pathCalls e₂ m₂ a).symm, rfl, congrArg List.length htrace⟩
  · rw [htrace]; exact dataPublic false hpub
  · rw [htrace]; exact dataPublic true hpub

private def controlExecution (e : Env) (f : Final) (pcs : List Address) : Prop :=
  ∃ es, e.execRun e.sail e.cpu f.sail f.cpu es ∧ pcs = es.map Event.pc

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Final) (pcs₁ pcs₂ : List Address),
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
  rw [(actualWalk ha₁ r₁ w₁).2, (actualWalk ha₂ r₂ w₂).2, eventsPublic hpub (chosenPublic he₁ hmem)]

end Lantern.Proofs.RISCV64.lantern_metrics_observe
