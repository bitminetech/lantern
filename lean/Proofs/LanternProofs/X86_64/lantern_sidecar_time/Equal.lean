import LanternProofs.X86_64.lantern_sidecar_time.Replay
import LanternProofs.X86_64.lantern_sidecar_time.Witness

namespace Lantern.Proofs.X86_64.lantern_sidecar_time
open Lantern.Proofs.SidecarTime

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_sidecar_time
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev events (e : Env) := observe e.cpu ((path e).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (stack e p)) && !(decide (code e p))

private theorem returnSlotFiltered (e : Env) (hb : e.bound = 8) :
    (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hj8 : j < 8 := List.mem_range.mp hj
  have hs : stack e (e.cpu.regs.get .rsp + addr j) := by
    unfold stack stackLow
    rw [hb]
    have h : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 8) = addr j := by
      bv_omega
    rw [h, exactWord (by omega)]
    exact hj8
  change ¬(visible e (e.cpu.regs.get .rsp + addr j) = true)
  simp [visible, hs]


private def accessedBytes (e : Env) (w : Bool) (ac : List DataAccess) :
    List Lantern.Reference.Address :=
  ((ac.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

private theorem accessesToBytes (e : Env) (w : Bool) (obs : List (Cpu × Instr)) :
    dataBytes e w obs = accessedBytes e w (accessList obs) := rfl


private def roomReads (a : Args) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr (a.view + 0), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 8), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 16), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 24), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 32), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 40), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 48), 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 0), 8⟩

private theorem footprintReads (e : Env) (a : Args) (hb : e.bound = 8) :
    accessedBytes e false (footprint e a) = (roomReads a).filter (visible e) := by
  let ret := DataAccess.mk false (e.cpu.regs.get .rsp) 8
  have h : accessedBytes e false (footprint e a) =
      (roomReads a ++ ret.addresses).filter (visible e) := by
    rfl
  rw [h, List.filter_append, show ret.addresses.filter (visible e) = [] from returnSlotFiltered e hb,
    List.append_nil]

attribute [local irreducible] result

private theorem footprintWrites (e : Env) (a : Args) :
    accessedBytes e true (footprint e a) =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (visible e) := by
  rfl

private theorem readBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) (hb : e.bound = 8) :
    dataBytes e false (events e) = (roomReads a).filter (visible e) := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintReads e a hb

private theorem writeBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    dataBytes e true (events e) =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (visible e) := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintWrites e a

private theorem noCalls (e : Env) : calls e (events e) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e).map Prod.snd).all (fun i => !isCall i) = true := by
    rfl
  have hi := List.all_eq_true.mp hall x.2 (observe_mem_snd hx)
  simpa using hi

private theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.runPrefix.walked (pathCloses e)
  exact ⟨rfl, hp⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by

  rw [r.status, r.memory]
  unfold result
  refine ⟨rfl,bound m a,?_⟩
  rw [u64At,Mem.writeSize,show Size.q.bytes = 8 from rfl,readLE_write8 _ _ _ he.outFits,
    exactWord (bound m a)]

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ viewBytes) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < viewBytes := by
    change off + 8 ≤ 56 at hoff
    change off + j < 56
    omega
  change Within a.view viewBytes _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

private theorem readPermitted (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (hb : e.bound = 8) (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e false (events e)) : spec.readable m a p := by
  rw [readBytes e m a r hb] at hp
  unfold roomReads at hp
  have h := (List.mem_filter.mp hp).1
  simp only [List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact viewAccess he (by decide : 0 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 8 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 16 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 24 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 32 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 40 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 48 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 0 + 8 ≤ viewBytes) h

private theorem writePermitted (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e true (events e)) : spec.writable m a p := by
  rw [writeBytes e m a r] at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem projectedUnchanged (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬spec.writable m a p) :
    r.final.mem.read p = m p := by
  rw [r.memory, ← ha.2.memory p]
  exact writeSize_q_unchanged _ _ _ he.outFits _ hp

private theorem assemble (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, spec.readable m a p) (writes : ∀ p ∈ run.writes, spec.writable m a p)
    (fixed : ∀ p, ¬spec.writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 8) (bounded : run.steps ≤ 23)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a run := by
  refine ⟨status, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p hp _ _ => fixed p hp, fun _ _ h => h.elim, fun _ => effects, ?_, stacked, bounded, effects⟩
  intro c hc
  rw [called] at hc
  exact (List.not_mem_nil hc).elim

private theorem observedGuarantees (e : Env) (m : Memory) (a : Args)
    (f : Cpu) (tr : List (Val × Instr)) (r : Lantern.Contract.Run) (hr : r = project e f tr)
    (status : result m a (f.regs.get .rax).toNat f.mem.read)
    (reads : ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), spec.readable m a p)
    (writes : ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), spec.writable m a p)
    (fixed : ∀ p, ¬spec.writable m a p → f.mem.read p = m p)
    (stacked : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8)
    (bounded : tr.length ≤ 23) (called : calls e (observe e.cpu (tr.map Prod.snd)) = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed stacked bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e)) := by
  have hs : stackUse e (events e) ≤ 8 := by
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack y hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  exact observedGuarantees e m a r.final _ _ rfl (projectedResult e m a he r)
    (readPermitted e m a he ha.1.bound r) (writePermitted e m a he r)
    (projectedUnchanged e m a he ha r) hs (pathLength e) (noCalls e)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.runPrefix.walked, pathCloses e, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := agreeTrace e m a r hex
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : Cpu) (tr₁ tr₂ : List (Val × Instr))
    (reads : dataBytes e₁ false (observe e₁.cpu (tr₁.map Prod.snd)) =
      dataBytes e₂ false (observe e₂.cpu (tr₂.map Prod.snd)))
    (writes : dataBytes e₁ true (observe e₁.cpu (tr₁.map Prod.snd)) =
      dataBytes e₂ true (observe e₂.cpu (tr₂.map Prod.snd)))
    (callsEq : calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) =
      calls e₂ (observe e₂.cpu (tr₂.map Prod.snd))) (length : tr₁.length = tr₂.length) :
    sameObservations (project e₁ f₁ tr₁) (project e₂ f₂ tr₂) :=
  ⟨reads, writes, callsEq, rfl, length⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change sameObservations r₁ r₂
  obtain ⟨re₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨re₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := agreeTrace e₁ m₁ a re₁ ex₁
  obtain ⟨_, hr₂⟩ := agreeTrace e₂ m₂ a re₂ ex₂
  change Env at e₁ e₂
  rcases hpub with ⟨hbase, htext, _, hbound, _, hsp, _⟩
  have hp : visible e₁ = visible e₂ := by
    funext p
    have hs : stack e₁ p = stack e₂ p := by
      unfold stack stackLow
      rw [hsp, hbound]
    have hc : code e₁ p = code e₂ p := by
      unfold code
      rw [hbase, htext]
    simp only [visible, hs, hc]
  rw [hr₁, hr₂]
  apply observedTrace e₁ e₂ _ _ (path e₁) (path e₂)
  · rw [readBytes e₁ m₁ a re₁ ha₁.1.bound, readBytes e₂ m₂ a re₂ ha₂.1.bound, hp]
  · rw [writeBytes e₁ m₁ a re₁, writeBytes e₂ m₂ a re₂, hp]
  · exact (noCalls e₁).trans (noCalls e₂).symm
  · simp [path, hbase]

private def controlExecution (e : Env) (f : Cpu)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ pcs = trace.map Prod.fst

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, hc₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, hc₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂)).1
  rw [h₁, h₂]
  simp only [path, hpub.1]

end Lantern.Proofs.X86_64.lantern_sidecar_time

namespace Lantern.X86_64.lantern_sidecar_time

abbrev machine := Lantern.Proofs.X86_64.lantern_sidecar_time.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_sidecar_time.stepBound

theorem equal : Lantern.Reference.SidecarTime.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_sidecar_time.equal

theorem publicTrace : Lantern.Reference.SidecarTime.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_sidecar_time.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SidecarTime.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_sidecar_time.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_sidecar_time.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_sidecar_time.controlTrace

end Lantern.X86_64.lantern_sidecar_time
