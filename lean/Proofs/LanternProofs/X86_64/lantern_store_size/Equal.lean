import LanternProofs.X86_64.lantern_store_size.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_store_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_store_size
open Lantern.Reference Lantern.Reference.StoreSize Lantern.Proofs.StoreSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev events (e : Env) (p : Preset) (exit : Exit) := observe e.cpu ((path e p exit).map Prod.snd)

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
    rw [h, addr_exact (by omega)]
    exact hj8
  change ¬(visible e (e.cpu.regs.get .rsp + addr j) = true)
  simp [visible, hs]


private def accessedBytes (e : Env) (w : Bool) (ac : List DataAccess) :
    List Lantern.Reference.Address :=
  ((ac.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

private theorem accessesToBytes (e : Env) (w : Bool) (obs : List (Cpu × Instr)) :
    dataBytes e w obs = accessedBytes e w (accessList obs) := rfl

private def roomReads (a : Args) (exit : Exit) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr (a.room + 8), 8⟩ ++
  if readsNodes exit then DataAccess.addresses ⟨false, addr a.room, 8⟩ else []

private theorem footprintReads (e : Env) (a : Args) (exit : Exit) (hb : e.bound = 8) :
    accessedBytes e false (footprint e a exit) = (roomReads a exit).filter (visible e) := by
  let validator := DataAccess.mk false (addr (a.room + 8)) 8
  let node := DataAccess.mk false (addr a.room) 8
  let ret := DataAccess.mk false (e.cpu.regs.get .rsp) 8
  have h : ((footprint e a exit).filter (·.write == false)) =
      ([validator] ++ (if readsNodes exit then [node] else [])) ++ [ret] := by
    cases exit <;> rfl
  have hs : ((if readsNodes exit then [node] else []).flatMap DataAccess.addresses) =
      if readsNodes exit then node.addresses else [] := by
    cases readsNodes exit <;> simp
  unfold accessedBytes
  rw [h]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hs]
  change ((roomReads a exit ++ ret.addresses).filter (visible e)) = _
  rw [List.filter_append, show ret.addresses.filter (visible e) = [] from returnSlotFiltered e hb,
    List.append_nil]


private theorem footprintWrites (e : Env) (a : Args) (exit : Exit) :
    accessedBytes e true (footprint e a exit) =
      if exit = .success then
        (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (visible e) else [] := by
  cases exit <;> rfl

private theorem readBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) (hb : e.bound = 8) :
    dataBytes e false (events e a.preset (outcome m a)) = (roomReads a (outcome m a)).filter (visible e) := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintReads e a _ hb

private theorem writeBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    dataBytes e true (events e a.preset (outcome m a)) =
      if outcome m a = .success then
        (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (visible e) else [] := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintWrites e a _

private theorem noCalls (e : Env) (p : Preset) (exit : Exit) : calls e (events e p exit) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e p exit).map Prod.snd).all (fun i => !isCall i) = true := by
    cases exit <;> rfl
  have hi := List.all_eq_true.mp hall x.2 (observe_mem_snd hx)
  simpa using hi

private theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e a.preset (outcome m a)) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.runPrefix.walked (pathCloses e a.preset _)
  exact ⟨rfl, hp⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff a.preset (u64At m a.room) (u64At m (a.room + 8))
  change (outcome m a = .success ↔ _) at h
  by_cases hx : outcome m a = .success
  · have hw := h.mp hx
    simp only [hx, hw, ite_true]
    refine ⟨rfl, hw, ?_⟩
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.2.2.2.1,
      addr_exact hw]
  · have hw : ¬accepts a.preset (u64At m a.room) (u64At m (a.room + 8)) :=
      fun he => hx (h.mpr he)
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem readPermitted (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (hb : e.bound = 8) (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e false (events e a.preset (outcome m a))) : readable m a p := by
  rw [readBytes e m a r hb] at hp
  unfold roomReads at hp
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [← BitVec.ofNat_add, Nat.add_assoc]
    exact inRoom (j := 8 + j) he.2.1 (by omega)
  · by_cases hx : readsNodes (outcome m a) = true
    · simp only [hx, ite_true] at h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      rw [← BitVec.ofNat_add]
      have hj8 : j < 8 := List.mem_range.mp hj
      exact inRoom (j := j) he.2.1 (by omega)
    · simp [hx] at h

private theorem writePermitted (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e true (events e a.preset (outcome m a))) : writable m a p := by
  rw [writeBytes e m a r] at hp
  by_cases hx : outcome m a = .success
  · rw [ite_eq_left hx] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact within_of_add he.2.2.2.1 (List.mem_range.mp hj)
  · simp [hx] at hp

private theorem projectedUnchanged (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.mem.read p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome m a = .success
  · rw [ite_eq_left h]
    exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

private theorem assemble (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 8) (bounded : run.steps ≤ 16)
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
    (reads : ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), readable m a p)
    (writes : ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem.read p = m p)
    (stacked : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8)
    (bounded : tr.length ≤ 16) (called : calls e (observe e.cpu (tr.map Prod.snd)) = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed stacked bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e a.preset (outcome m a))) := by
  have hs : stackUse e (events e a.preset (outcome m a)) ≤ 8 := by
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack y hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  exact observedGuarantees e m a r.final _ _ rfl (projectedResult e m a he ha r)
    (readPermitted e m a he ha.1.bound r) (writePermitted e m a he r)
    (projectedUnchanged e m a he ha r) hs (pathLength e a.preset _) (noCalls e a.preset _)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.runPrefix.walked, pathCloses e a.preset _, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := agreeTrace e m a r hex
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private theorem outcomeEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    outcome m₁ a = outcome m₂ a := by
  have hs : u64At m₁ a.room = u64At m₂ a.room := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    exact h _ (inRoom (j := i) he.2.1 (by omega)) not_false
  have hr : u64At m₁ (a.room + 8) = u64At m₂ (a.room + 8) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    exact h _ (by rw [Nat.add_assoc]; exact inRoom (j := 8 + i) he.2.1 (by omega)) not_false
  unfold outcome
  rw [hs, hr]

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
  have houtcome := outcomeEq he₁ hmem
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
  apply observedTrace e₁ e₂ _ _ (path e₁ a.preset (outcome m₁ a)) (path e₂ a.preset (outcome m₂ a))
  · rw [readBytes e₁ m₁ a re₁ ha₁.1.bound, readBytes e₂ m₂ a re₂ ha₂.1.bound, hp, houtcome]
  · rw [writeBytes e₁ m₁ a re₁, writeBytes e₂ m₂ a re₂, hp, houtcome]
  · exact (noCalls e₁ a.preset _).trans (noCalls e₂ a.preset _).symm
  · rw [houtcome]
    simp [path, hbase]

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
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁ a.preset _)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂ a.preset _)).1
  rw [h₁, h₂, outcomeEq he₁ hmem]
  simp only [path, hpub.1]

private def sample : Args := ⟨.minimal, 0x2000, 0x2020⟩
private def sampleBase : Val := 0x4b7560
private def sampleSp : Val := 0x3008
private def sampleMem : Mem := mkCodeMem sampleBase bytes1
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 56
  fetch := fetchAt bytes1 (instrAt .minimal) sampleBase
  loaded := bytesLoaded bytes1 sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.room)).set .rsi (addr sample.size)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change entry sampleMem.read sample
    unfold entry Fits Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · exact ⟨⟨none, .minimal, none, 1⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, mkCodeMem_bytesLoaded _ _ (by decide) (by decide), rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · intro p hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 56 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4b7560 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2010 at h
          omega
        · intro h
          change 0x2020 ≤ p.toNat ∧ p.toNat < 0x2028 at h
          omega
      · intro p hp hc
        change 0x2020 ≤ p.toNat ∧ p.toNat < 0x2028 at hp
        change (p - sampleBase).toNat < 56 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4b7560 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_store_size

namespace Lantern.X86_64.lantern_store_size

abbrev machine := Lantern.Proofs.X86_64.lantern_store_size.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_store_size.stepBound

theorem equal : Lantern.Reference.StoreSize.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_store_size.equal

theorem publicTrace : Lantern.Reference.StoreSize.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_store_size.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_store_size.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_store_size.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_store_size.controlTrace

end Lantern.X86_64.lantern_store_size
