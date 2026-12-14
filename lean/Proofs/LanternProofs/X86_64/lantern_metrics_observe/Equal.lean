import LanternProofs.X86_64.lantern_metrics_observe.Replay

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem actualRun {e : Env} {m : Memory} {a : Args} (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e m a) := by
  obtain ⟨tr, hwalk, hclose, hrun⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hwalk hclose r.walk.ran (pathCloses e m a)
  exact ⟨rfl, hrun⟩

private theorem guaranteesOf (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (hresult : MetricsObserve.result m a run.status run.after)
    (hreads : ∀ p ∈ run.reads, MetricsObserve.readable m a p)
    (hwrites : ∀ p ∈ run.writes, MetricsObserve.writable m a p)
    (hframe : ∀ p, ¬MetricsObserve.writable m a p → run.after p = m p)
    (hstack : run.stack ≤ 8) (hsteps : run.steps ≤ stepBound m a)
    (hcalls : run.calls = []) (heffects : run.effects = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a run := by
  refine ⟨hresult, fun p hp => Or.inl (hwrites p hp), fun p hp => Or.inl (hreads p hp),
    fun p hp _ _ => hframe p hp, fun h _ _ => (h hresult.1).elim,
    fun _ => heffects, ?_, hstack, hsteps, heffects⟩
  intro c hc
  rw [hcalls] at hc
  exact (List.not_mem_nil hc).elim

private theorem guaranteesTrace (e : Env) (m : Memory) (a : Args) (f : Cpu) (tr : List (Val × Instr))
    (hresult : MetricsObserve.result m a (f.regs.get .rax).toNat f.mem.read)
    (hframe : ∀ p, ¬MetricsObserve.writable m a p → f.mem.read p = m p)
    (hreads : ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), MetricsObserve.readable m a p)
    (hwrites : ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), MetricsObserve.writable m a p)
    (hstack : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8)
    (hsteps : tr.length ≤ stepBound m a)
    (hcalls : calls e (observe e.cpu (tr.map Prod.snd)) = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
  guaranteesOf e m a (project e f tr) hresult hreads hwrites hframe hstack hsteps hcalls rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a he ha
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walk.ran, pathCloses e m a, rfl⟩⟩, ?_⟩
  intro f run hr
  obtain ⟨hf, hh⟩ := actualRun r hr
  have hg : spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e m a)) :=
    guaranteesTrace e m a r.final (path e m a) r.result r.frame
      (projectedAccess e m a he ha.1.bound r.walk.access false)
      (projectedAccess e m a he ha.1.bound r.walk.access true)
      (pathStack (e := e) (m := m) (a := a) r.walk) (pathLength e m a) (pathNoCalls e m a)
  exact ⟨hh.symm ▸ hg, hf.symm ▸ r.abi⟩

private theorem dataPublic {e₁ e₂ : Env} {obs₁ obs₂ : List (Cpu × Instr)} (w : Bool)
    (hpublic : SamePublic e₁ e₂) (hacc : accessList obs₁ = accessList obs₂) :
    dataBytes e₁ w obs₁ = dataBytes e₂ w obs₂ := by
  rcases hpublic with ⟨hbase, hsize, _, hbound, _, hsp, _⟩
  have hcode : ∀ p, code e₁ p = code e₂ p := by intro p; simp only [code, hbase, hsize]
  have hstack : ∀ p, stack e₁ p = stack e₂ p := by intro p; simp only [stack, stackLow, hsp, hbound]
  unfold dataBytes
  rw [hacc]
  simp only [hcode, hstack]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨x₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨x₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨_, hr₁⟩ := actualRun x₁ ex₁
  obtain ⟨_, hr₂⟩ := actualRun x₂ ex₂
  have hk := chosenPublic he₁ hmem
  have hf := footprintPublic hpub.2.2.2.2.2.1 hk
  have htrace := pathPublic hpub.1 hk
  have hacc := x₁.walk.access.trans (hf.trans x₂.walk.access.symm)
  rw [hr₁, hr₂]
  exact ⟨dataPublic false hpub hacc, dataPublic true hpub hacc,
    (pathNoCalls e₁ m₁ a).trans (pathNoCalls e₂ m₂ a).symm, rfl, congrArg List.length htrace⟩

private def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Val × Instr), Run e.fetch e.cpu trace f ∧
    closes 0 trace = true ∧ pcs = trace.map Prod.fst

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu)
    (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, hc₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, hc₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  have h₁ := (closes_unique hw₁ hc₁ r₁.walk.ran (pathCloses e₁ m₁ a)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.walk.ran (pathCloses e₂ m₂ a)).1
  exact congrArg (List.map Prod.fst) (h₁.trans ((pathPublic hpub.1 (chosenPublic he₁ hmem)).trans h₂.symm))

end Lantern.Proofs.X86_64.lantern_metrics_observe
