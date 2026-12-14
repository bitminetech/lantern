import LanternProofs.X86_64.lantern_node_eth1_reach.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_node_eth1_reach

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_node_eth1_reach
open Lantern.Reference Lantern.Reference.NodeEth1Reach Lantern.Proofs.NodeEth1Reach
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev events (e : Env) (exit : Exit) := observe e.cpu ((path e exit).map Prod.snd)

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


private def roomReads (a : Args) (_exit : Exit) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr a.view, 8⟩ ++
  DataAccess.addresses ⟨false, addr (a.view + 8), 8⟩

private theorem footprintReads (e : Env) (a : Args) (exit : Exit) (hb : e.bound = 8) :
    accessedBytes e false (footprint e a exit) = (roomReads a exit).filter (visible e) := by
  let ret := DataAccess.mk false (e.cpu.regs.get .rsp) 8
  have h : accessedBytes e false (footprint e a exit) =
      (roomReads a exit ++ ret.addresses).filter (visible e) := by
    cases exit <;> rfl
  rw [h, List.filter_append, show ret.addresses.filter (visible e) = [] from returnSlotFiltered e hb,
    List.append_nil]

attribute [local irreducible] result

private theorem footprintWrites (e : Env) (a : Args) (exit : Exit) :
    accessedBytes e true (footprint e a exit) =
      if exit = .success then
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (visible e) else [] := by
  cases exit <;> rfl

private theorem readBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) (hb : e.bound = 8) :
    dataBytes e false (events e (exitFor m a)) = (roomReads a (exitFor m a)).filter (visible e) := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintReads e a _ hb

private theorem writeBytes (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    dataBytes e true (events e (exitFor m a)) =
      if exitFor m a = .success then
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter (visible e) else [] := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact footprintWrites e a _

private theorem noCalls (e : Env) (exit : Exit) : calls e (events e exit) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e exit).map Prod.snd).all (fun i => !isCall i) = true := by
    cases exit <;> rfl
  have hi := List.all_eq_true.mp hall x.2 (observe_mem_snd hx)
  simpa using hi

private theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e (exitFor m a)) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.runPrefix.walked (pathCloses e _)
  exact ⟨rfl, hp⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by

  rw [r.status, r.memory]
  by_cases ok : seconds m a < 2 ^ 64
  · have hx : exitFor m a = .success := by
      have hprod : ¬ 2 ^ 64 ≤ u64At m a.view * u64At m (a.view + 8) := by
        unfold seconds at ok; omega
      simp [exitFor, hprod, Nat.not_le_of_lt ok]
    rw [ite_eq_left hx, ite_eq_left hx, result_ok ok]
    refine ⟨rfl, ok, ?_⟩
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.outFits,
      exactWord ok]
  · have hx : exitFor m a ≠ .success := by
      unfold exitFor
      rw [ite_eq_left (Nat.le_of_not_gt ok)]
      split <;> decide
    rw [ite_eq_right hx, ite_eq_right hx, result_overflow (Nat.le_of_not_gt ok)]
    exact ⟨rfl, ha.2.memory⟩

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ viewBytes) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < viewBytes := by
    change off + 8 ≤ 16 at hoff
    change off + j < 16
    omega
  change Within a.view viewBytes _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

private theorem readPermitted (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (hb : e.bound = 8) (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e false (events e (exitFor m a))) : spec.readable m a p := by
  rw [readBytes e m a r hb] at hp
  unfold roomReads at hp
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h

  · exact viewAccess he (by decide : 0 + 8 ≤ viewBytes) h
  · exact viewAccess he (by decide : 8 + 8 ≤ viewBytes) h

private theorem writePermitted (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (r : Replay e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e true (events e (exitFor m a))) : spec.writable m a p := by
  rw [writeBytes e m a r] at hp
  by_cases hx : exitFor m a = .success
  · rw [ite_eq_left hx] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact within_of_add he.outFits (List.mem_range.mp hj)
  · simp [hx] at hp

private theorem projectedUnchanged (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬spec.writable m a p) :
    r.final.mem.read p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : exitFor m a = .success
  · rw [ite_eq_left h]
    exact writeSize_q_unchanged _ _ _ he.outFits _ hp
  · rw [ite_eq_right h]

private theorem assemble (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, spec.readable m a p) (writes : ∀ p ∈ run.writes, spec.writable m a p)
    (fixed : ∀ p, ¬spec.writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 8) (bounded : run.steps ≤ 9)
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
    (bounded : tr.length ≤ 9) (called : calls e (observe e.cpu (tr.map Prod.snd)) = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed stacked bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e (exitFor m a))) := by
  have hs : stackUse e (events e (exitFor m a)) ≤ 8 := by
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack y hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  exact observedGuarantees e m a r.final _ _ rfl (projectedResult e m a he ha r)
    (readPermitted e m a he ha.1.bound r) (writePermitted e m a he r)
    (projectedUnchanged e m a he ha r) hs (pathLength e _) (noCalls e _)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.runPrefix.walked, pathCloses e _, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := agreeTrace e m a r hex
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private theorem outcomeEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    exitFor m₁ a = exitFor m₂ a := by
  have hs : u64At m₁ a.view = u64At m₂ a.view := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi

    exact h _ (by
      rw [show addr (a.view + i) = addr a.view + addr i from BitVec.ofNat_add _ _]
      exact within_of_add he.viewFit (by unfold viewBytes; omega)) not_false
  have hr : u64At m₁ (a.view + 8) = u64At m₂ (a.view + 8) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    exact h _ (by
      rw [Nat.add_assoc, show addr (a.view + (8 + i)) = addr a.view + addr (8 + i) from BitVec.ofNat_add _ _]
      exact within_of_add he.viewFit (by unfold viewBytes; omega)) not_false
  unfold exitFor seconds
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
  apply observedTrace e₁ e₂ _ _ (path e₁ (exitFor m₁ a)) (path e₂ (exitFor m₂ a))
  · rw [readBytes e₁ m₁ a re₁ ha₁.1.bound, readBytes e₂ m₂ a re₂ ha₂.1.bound, hp, houtcome]
  · rw [writeBytes e₁ m₁ a re₁, writeBytes e₂ m₂ a re₂, hp, houtcome]
  · exact (noCalls e₁ _).trans (noCalls e₂ _).symm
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
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁ _)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂ _)).1
  rw [h₁, h₂, outcomeEq he₁ hmem]
  simp only [path, hpub.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x30000⟩
  let mem : Mem := { bytes := (mkCodeMem base rawImage).bytes ++ [(addr args.view, 88)] }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, rawImage.size, fetchAt rawImage instrAt base, bytesLoaded rawImage base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded rawImage base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < rawImage.size)
        rw [imageSize]; bv_omega
      · change ¬Within 0x20038 16 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < rawImage.size)
      rw [imageSize]; bv_omega

end Lantern.Proofs.X86_64.lantern_node_eth1_reach

namespace Lantern.X86_64.lantern_node_eth1_reach

abbrev machine := Lantern.Proofs.X86_64.lantern_node_eth1_reach.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_eth1_reach.stepBound

theorem equal : Lantern.Reference.NodeEth1Reach.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_eth1_reach.equal

theorem publicTrace : Lantern.Reference.NodeEth1Reach.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_eth1_reach.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEth1Reach.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_eth1_reach.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_node_eth1_reach.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_node_eth1_reach.controlTrace

end Lantern.X86_64.lantern_node_eth1_reach
