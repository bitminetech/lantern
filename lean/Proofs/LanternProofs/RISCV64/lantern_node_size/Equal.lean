import LanternProofs.RISCV64.lantern_node_size.Placement
import LanternProofs.RISCV64.lantern_node_size.Value
import LanternProofs.RISCV64.lantern_node_size.Facts
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 16000
set_option maxHeartbeats 3900000
set_option linter.unusedSimpArgs false

private def keep (e : Env) (p : Lantern.Reference.Address) :=
  !decide (stack e p) && !decide (image e p)

private theorem realReplay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    let p := plan e a (decodeRoom m a.room)
    Nonempty (Completed e (fullPath e a p) (runStatus p.value) (runMemory e a p.value)) := by
  simpa only [Conforms, fullPath, List.nil_append] using replay ha he

attribute [local irreducible] NodeSize.result NodeSize.accepts NodeSize.decodeRoom

private theorem resultFromMemory (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : CPU) (p : RunPlan)
    (hValue : p.value = machineSize (decodeRoom m a.room))
    (status : f.reg 10 = runStatus p.value) (memory : f.mem = runMemory e a p.value) :
    result m a (f.reg 10).toNat f.mem := by
  rw [result_iff]
  have outcome := hValue.trans (machineSize_eq (decodeRoom m a.room))
  by_cases h : accepts (decodeRoom m a.room)
  · have bound : exactSize (decodeRoom m a.room) < 2^64 := by
      unfold accepts at h
      exact h.2
    have which := outcome.trans (ite_eq_left h)
    have hs : f.reg 10 = 0 := status.trans (congrArg runStatus which)
    have hm := memory.trans (congrArg (runMemory e a) which)
    rw [ite_eq_left h, hs, hm]
    refine ⟨rfl, bound, ?_⟩
    unfold runMemory
    rw [u64At_store64Mem _ _ _ he.2.2.2.1, addr_exact bound]
  · have which := outcome.trans (ite_eq_right h)
    have hs : f.reg 10 = 4 := status.trans (congrArg runStatus which)
    have hm := memory.trans (congrArg (runMemory e a) which)
    rw [ite_eq_right h, hs, hm]
    exact ⟨rfl, fun j _ => ha.2.memory (addr (a.size + j))⟩

private theorem frameMemory (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (f : CPU) (p : RunPlan)
    (hm : f.mem = runMemory e a p.value)
    (x : Lantern.Reference.Address) (hx : ¬writable m a x) : f.mem x = m x := by
  rw [hm, ← ha.2.memory x]
  cases h : p.value
  · rfl
  · exact store64Mem_outside _ _ _ he.2.2.2.1 _ hx

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ instructions.length)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a run := by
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
  have stackOk : run.stack ≤ spec.stackBound .riscv64 m a := stacked
  have stepsOk : run.steps ≤ stepBound m a := bounded
  have effectsOk : spec.effects m a run.status run.effects := effects
  exact ⟨out, wr, re, same, rb, fun _ => effects, callsOk, stackOk, stepsOk, effectsOk⟩

private theorem dataBytesCongr (e₁ e₂ : Env) (w : Bool) (es : List Event)
    (hk : keep e₁ = keep e₂) : dataBytes e₁ w es = dataBytes e₂ w es := by
  change (List.filter (keep e₁) _) = List.filter (keep e₂) _
  rw [hk]

attribute [local irreducible] events

private theorem observedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (es : List Event) (r : Lantern.Contract.Run) (hr : r = project e f es)
    (status : result m a (f.reg 10).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false es, readable m a p)
    (writes : ∀ p ∈ dataBytes e true es, writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem p = m p)
    (stacked : stackUse e es = 0) (bounded : es.length ≤ instructions.length) (called : calls e es = []) :
    spec.Guarantees .riscv64 stepBound (stack e) m a r := by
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

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (p : RunPlan) (hp : p = plan e a (decodeRoom m a.room))
    (r : Completed e (fullPath e a p) (runStatus p.value) (runMemory e a p.value)) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (fullPath e a p)) := by
  have hs : PathEvents e a (fullPath e a p) := hp.symm ▸ fullEvents e a (decodeRoom m a.room)
  apply observedGuarantees e m a r.final.cpu (fullPath e a p) _ rfl
  · have hsize := (congrArg RunPlan.value hp).trans (planValue e a (decodeRoom m a.room))
    exact resultFromMemory e m a he ha r.final.cpu p hsize r.status r.memoryEq
  · exact allowedAccess e m a he false _ hs
  · exact allowedAccess e m a he true _ hs
  · exact frameMemory e m a he ha r.final.cpu p r.memoryEq
  · exact stackZero e a _ hs
  · exact hp.symm ▸ fullLength e a (decodeRoom m a.room)
  · exact callsNil e a _ hs

private theorem expectedRun (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (p : RunPlan)
    (r : Completed e (fullPath e a p) (runStatus p.value) (runMemory e a p.value))
    {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (fullPath e a p) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := realReplay e m a he ha
  let p := plan e a (decodeRoom m a.room)
  let es := fullPath e a p
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha p r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha p rfl r, hf.symm ▸ r.returnAbi⟩

private theorem roomEq {m₁ m₂ : Memory} {a : Args} (he : entry m₁ a)
    (hm : ∀ x, spec.readable m₁ a x → ¬spec.secret m₁ a x → m₁ x = m₂ x) :
    decodeRoom m₁ a.room = decodeRoom m₂ a.room := by
  funext f
  apply UInt64.toNat_inj.1
  rw [decodeField, decodeField]
  apply SaturatingSub.u64At_of_sameBytes
  intro j h
  rw [Nat.add_assoc]
  exact hm _ (inRoom (j := f.offset + j) he.2.1 (by have := fieldFits f; omega)) not_false

private theorem samePath {e₁ e₂ : Env} (a : Args) (r : Room)
    (hb : e₁.base = e₂.base) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    fullPath e₁ a (plan e₁ a r) = fullPath e₂ a (plan e₂ a r) := by
  have ht : atOffset e₁ a = atOffset e₂ a := by
    funext off
    simp only [atOffset, hb, hsp]
  have p : plan e₁ a r = plan e₂ a r := by
    simp only [plan, widthPlan, variablePlan, addPlan, countPlan, afterCounts, afterLists, productPlan,
      bytesPlan, rootsPlan, fixedPlan, productPath, productGuard, productSum, sumPath, bytesPrefix,
      bytesMiddle, widthPath, variablePath, events, ht]
  rw [p]
  unfold fullPath
  congr 1
  cases (plan e₂ a r).value <;> simp only [exitPath, events, ht]

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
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
  obtain ⟨rep₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨rep₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  let p₁ := plan e₁ a (decodeRoom m₁ a.room)
  let p₂ := plan e₂ a (decodeRoom m₂ a.room)
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ p₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ p₂ rep₂ ex₂
  rw [hr₁, hr₂]
  have hroom := roomEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hev : fullPath e₁ a p₁ = fullPath e₂ a p₂ := by
    change fullPath e₁ a (plan e₁ a (decodeRoom m₁ a.room)) =
      fullPath e₂ a (plan e₂ a (decodeRoom m₂ a.room))
    rw [hroom, samePath a _ hb hp]
  have hkeep : keep e₁ = keep e₂ := by
    funext p
    simp only [keep, stack, image, hb, ht, hk, hp]
  exact observedTrace e₁ e₂ _ _ _ _ hev hkeep
    (callsNil e₁ a _ (fullEvents e₁ a _)) (callsNil e₂ a _ (fullEvents e₂ a _))

private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨es₁, hw₁, rfl⟩ := ex₁
  obtain ⟨es₂, hw₂, rfl⟩ := ex₂
  obtain ⟨rep₁⟩ := realReplay e₁ m₁ a he₁ ha₁
  obtain ⟨rep₂⟩ := realReplay e₂ m₂ a he₂ ha₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have ht₁ := (GenericSailWalk.unique hw₁ rep₁.walk).2.2
  have ht₂ := (GenericSailWalk.unique hw₂ rep₂.walk).2.2
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  rw [ht₁, ht₂, roomEq he₁ hmem, samePath a _ hb hp]

end Lantern.Proofs.RISCV64.lantern_node_size

namespace Lantern.RISCV64.lantern_node_size

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_size.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_size.stepBound

theorem equal : Lantern.Reference.NodeSize.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_size.equal

theorem publicTrace : Lantern.Reference.NodeSize.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_size.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_size.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_node_size.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_node_size.controlTrace

end Lantern.RISCV64.lantern_node_size
