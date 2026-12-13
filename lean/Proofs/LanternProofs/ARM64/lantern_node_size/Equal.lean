import LanternProofs.ARM64.lantern_node_size.Placement
import LanternProofs.ARM64.lantern_node_size.Value
import LanternProofs.ARM64.lantern_node_size.Facts
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 3900000
set_option linter.unusedSimpArgs false

private def keep (e : Env) (p : Lantern.Reference.Address) :=
  !decide (stack e p) && !decide (image e p)

private theorem realReplay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    let p := plan (decodeRoom m a.room)
    Nonempty (Completed e a (fullPath p) (runStatus p.value) (runMemory e a p.value)) := by
  simpa only [Conforms, fullPath, List.nil_append] using replay ha he

attribute [local irreducible] NodeSize.result NodeSize.accepts NodeSize.decodeRoom

private theorem resultFromMemory (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : State) (p : RunPlan)
    (hValue : p.value = machineSize (decodeRoom m a.room))
    (status : value f 0 = runStatus p.value) (memory : f.mem = runMemory e a p.value) :
    result m a (value f 0).toNat f.mem.read8 := by
  rw [result_iff]
  have outcome := hValue.trans (machineSize_eq (decodeRoom m a.room))
  by_cases h : accepts (decodeRoom m a.room)
  · have bound : exactSize (decodeRoom m a.room) < 2^64 := by
      unfold accepts at h
      exact h.2
    have which := outcome.trans (ite_eq_left h)
    have hs : value f 0 = 0 := status.trans (congrArg runStatus which)
    have hm := memory.trans (congrArg (runMemory e a) which)
    rw [ite_eq_left h, hs, hm]
    refine ⟨rfl, bound, ?_⟩
    unfold runMemory
    rw [readLE_write64 _ _ _ he.2.2.2.1, addr_exact bound]
  · have which := outcome.trans (ite_eq_right h)
    have hs : value f 0 = 4 := status.trans (congrArg runStatus which)
    have hm := memory.trans (congrArg (runMemory e a) which)
    rw [ite_eq_right h, hs, hm]
    exact ⟨rfl, fun j _ => ha.2.memory (addr (a.size + j))⟩

private theorem frameMemory (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : State) (p : RunPlan)
    (hm : f.mem = runMemory e a p.value)
    (x : Lantern.Reference.Address) (hx : ¬writable m a x) : f.mem.read8 x = m x := by
  rw [hm, ← ha.2.memory x]
  cases h : p.value
  · rfl
  · exact read8_write64_outside _ _ he.2.2.2.1 _ _ hx

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 136)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a run := by
  have out : spec.result m a run.status run.after := by simpa only [spec] using status
  have wr : ∀ p ∈ run.writes, spec.writable m a p ∨ spec.resourceFootprint m a p :=
    fun p hp => Or.inl (writes p hp)
  have re : ∀ p ∈ run.reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p :=
    fun p hp => Or.inl (reads p hp)
  have same : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → run.after p = m p := fun p hp _ _ => fixed p hp
  have rb : run.status ≠ 0 → ∀ p, spec.state m a p → run.after p = m p :=
    fun _ _ h => False.elim h
  have callsOk : ∀ c ∈ run.calls, c ∈ spec.callees := by
    intro c hc
    rw [called] at hc
    exact (List.not_mem_nil hc).elim
  have stackOk : run.stack ≤ spec.stackBound .arm64 m a := stacked
  have stepsOk : run.steps ≤ stepBound m a := bounded
  have effectsOk : spec.effects m a run.status run.effects := effects
  exact ⟨out, wr, re, same, rb, fun _ => effects, callsOk, stackOk, stepsOk, effectsOk⟩

private theorem dataBytesCongr (e₁ e₂ : Env) (w : Bool) (es : List Event)
    (hk : keep e₁ = keep e₂) : dataBytes e₁ w es = dataBytes e₂ w es := by
  change (List.filter (keep e₁) _) = List.filter (keep e₂) _
  rw [hk]

attribute [local irreducible] events

private theorem observedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : State) (es : List Event) (r : Lantern.Contract.Run) (hr : r = project e f es)
    (status : result m a (f.readReg64 (argReg 0)).toNat f.mem.read8)
    (reads : ∀ p ∈ dataBytes e false es, readable m a p)
    (writes : ∀ p ∈ dataBytes e true es, writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem.read8 p = m p)
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 136) (called : calls e es = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a r := by
  subst r
  apply assemble e m a (project e f es)
  · simpa only [project] using status
  · exact reads
  · exact writes
  · exact fixed
  · exact Nat.le_of_eq stacked
  · exact bounded
  · exact called
  · rfl

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (p : RunPlan) (hp : p = plan (decodeRoom m a.room))
    (r : Completed e a (fullPath p) (runStatus p.value) (runMemory e a p.value)) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e a (fullPath p))) := by
  apply observedGuarantees e m a r.final (events e a (fullPath p)) _ rfl
  · have hsize := (congrArg RunPlan.value hp).trans (planValue (decodeRoom m a.room))
    exact resultFromMemory e m a he ha r.final p hsize r.statusEq r.memory
  · exact allowedAccess e m a he false _
  · exact allowedAccess e m a he true _
  · exact frameMemory e m a he ha r.final p r.memory
  · exact stackZero e a _
  · have h : (fullPath p).length ≤ 136 := hp.symm ▸ fullLength (decodeRoom m a.room)
    simpa only [events, List.length_map] using h
  · exact callsNil e a _

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := realReplay e m a he ha
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨es, hw, hrun⟩ := hx
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha _ rfl r, r.returnAbi⟩

private theorem offsetsEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args} (he : entry m₁ a)
    (hm : ∀ x, spec.readable m₁ a x → ¬spec.secret m₁ a x → m₁ x = m₂ x) :
    fullPath (plan (decodeRoom m₁ a.room)) = fullPath (plan (decodeRoom m₂ a.room)) := by
  have room : decodeRoom m₁ a.room = decodeRoom m₂ a.room := by
    funext f
    apply UInt64.toNat_inj.1
    rw [decodeField, decodeField]
    apply SaturatingSub.u64At_of_sameBytes
    intro j h
    rw [Nat.add_assoc]
    exact hm _ (inRoom (j := f.offset + j) he.2.1 (by have := fieldFits f; omega)) not_false
  rw [room]

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : State) (es₁ es₂ : List Event)
    (hev : es₁ = es₂) (hkeep : keep e₁ = keep e₂)
    (hc₁ : calls e₁ es₁ = []) (hc₂ : calls e₂ es₂ = []) :
    sameObservations (project e₁ f₁ es₁) (project e₂ f₂ es₂) := by
  cases hev
  exact ⟨dataBytesCongr e₁ e₂ false _ hkeep, dataBytesCongr e₁ e₂ true _ hkeep,
    hc₁.trans hc₂.symm, rfl, rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change sameObservations r₁ r₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨rep₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨rep₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  rcases ex₁ with ⟨es₁, hw₁, hr₁⟩
  rcases ex₂ with ⟨es₂, hw₂, hr₂⟩
  have h₁ := (DWalk.unique hw₁ rep₁.walked).2
  have h₂ := (DWalk.unique hw₂ rep₂.walked).2
  rw [hr₁, hr₂, h₁, h₂]
  have hout := offsetsEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, hp, _⟩ := hpub
  have hev : events e₁ a (fullPath (plan (decodeRoom m₂ a.room))) = events e₂ a (fullPath (plan (decodeRoom m₂ a.room))) := by
    unfold events
    apply List.map_congr_left
    intro off _
    simp only [atOffset, hb, hp]
  have hkeep : keep e₁ = keep e₂ := by
    funext p
    simp [keep, stack, image, hb, ht, hk, hp]
  rw [hout]
  apply observedTrace e₁ e₂ _ _ _ _ hev hkeep
  · exact callsNil e₁ a _
  · exact callsNil e₂ a _


private def controlExecution (e : Env) (f : State)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : State) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  have h₁ := (DWalk.unique hw₁ r₁.walked).2
  have h₂ := (DWalk.unique hw₂ r₂.walked).2
  rw [h₁, h₂, offsetsEq he₁ hmem]
  obtain ⟨hb, _, _, _, _, hp, _⟩ := hpub
  rw [show events e₁ a (fullPath (plan (decodeRoom m₂ a.room))) = events e₂ a (fullPath (plan (decodeRoom m₂ a.room))) by
    unfold events
    apply List.map_congr_left
    intro off _
    simp only [atOffset, hb, hp]]

end Lantern.Proofs.ARM64.lantern_node_size

namespace Lantern.ARM64.lantern_node_size

abbrev machine := Lantern.Proofs.ARM64.lantern_node_size.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_node_size.stepBound

theorem equal : Lantern.Reference.NodeSize.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_node_size.equal

theorem publicTrace : Lantern.Reference.NodeSize.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_node_size.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_node_size.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_node_size.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_node_size.controlTrace

end Lantern.ARM64.lantern_node_size
