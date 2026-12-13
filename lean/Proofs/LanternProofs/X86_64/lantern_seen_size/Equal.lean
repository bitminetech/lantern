import LanternProofs.X86_64.lantern_seen_size.Complete
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev events (e : Env) (m : Memory) (a : Args) (exit : Exit) := observe e.cpu ((path e m a exit).map Prod.snd)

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

private def roomAccesses (e : Env) (a : Args) (exit : Exit) : List DataAccess :=
  (footprint e a exit).take ((footprint e a exit).length - 1)

private theorem footprintSplit (e : Env) (a : Args) (exit : Exit) :
    footprint e a exit = roomAccesses e a exit ++ [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
  cases exit <;> rfl

private theorem accessedFootprint (e : Env) (a : Args) (x : Exit) (hb : e.bound = 8) (w : Bool) :
    accessedBytes e w (footprint e a x) = accessedBytes e w (roomAccesses e a x) := by
  rw [footprintSplit]
  unfold accessedBytes
  rw [List.filter_append, List.flatMap_append, List.filter_append]
  cases w
  · simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, returnSlotFiltered e hb]
  · simp only [List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
      Bool.false_eq_true, ite_false, List.flatMap_nil, List.append_nil]

private theorem dataFootprint (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    (hb : e.bound = 8) (w : Bool) :
    dataBytes e w (events e m a (outcome false m a)) =
      accessedBytes e w (roomAccesses e a (outcome false m a)) := by
  rw [accessesToBytes, r.runPrefix.accesses]
  exact accessedFootprint e a _ hb w

private theorem loopCloses (e : Env) (n : Nat) (tail : List (Val × Instr)) :
    closes 0 (loopPath e n ++ tail) = closes 0 tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [loopPath, List.replicate_succ, List.flatten_cons, List.append_assoc] at ih ⊢
      exact ih

private theorem pathCloses (e : Env) (m : Memory) (a : Args) (x : Exit) :
    closes 0 (path e m a x) = true := by
  cases x with
  | tooManyKeys => rfl
  | _ =>
    simp only [path, reduceCtorEq, ite_false, loopPrefix, List.append_assoc]
    change closes 0 (loopPath e _ ++ _) = true
    rw [loopCloses]
    rfl

private theorem loopLength (e : Env) (n : Nat) : (loopPath e n).length = 4 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [loopPath, List.replicate_succ, List.flatten_cons, List.length_append, loopContinue,
        loopDone, List.length_cons, List.length_nil] at ih ⊢
      omega

private theorem pathLength (e : Env) (m : Memory) (a : Args) :
    (path e m a (outcome false m a)).length ≤ 170 := by
  let x := outcome false m a
  by_cases hx : x = .tooManyKeys
  · change (path e m a x).length ≤ 170
    rw [hx]
    simp [path, firstSteps, program]
  · have hk : roomKeys m a < 2 ^ 31 := by
      by_cases h : roomKeys m a < 2 ^ 31
      · exact h
      · exact (hx (by simp [x, outcome, exitFor, Nat.le_of_not_gt h])).elim
    have hl := (loopCount_spec hk).1
    have hs : (suffixSteps e (suffixCount x)).length ≤ 30 := by cases x <;> simp [suffixSteps, suffixCount, program]
    have hr : (if x = .success then ([] : List (Val × Instr))
      else [(e.base + addr 143, failure), (e.base + addr 148, returnInst)]).length ≤ 2 := by split <;> simp
    change (path e m a x).length ≤ 170
    simp only [path, hx, ite_false, loopPrefix, List.length_append, loopLength]
    have h8 : (firstSteps e 8).length = 8 := rfl
    rw [h8]
    omega

private theorem loopNoCalls (e : Env) (n : Nat) :
    ((loopPath e n).map Prod.snd).all (fun i => !isCall i) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopPath, List.replicate_succ, List.flatten_cons, List.map_append, List.all_append] at ih ⊢
    simpa only [show ((loopContinue e).map Prod.snd).all (fun i => !isCall i) = true by rfl, Bool.true_and] using ih

private theorem noCalls (e : Env) (m : Memory) (a : Args) (exit : Exit) :
    calls e (events e m a exit) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e m a exit).map Prod.snd).all (fun i => !isCall i) = true := by
    cases exit with
    | tooManyKeys => rfl
    | _ =>
      simp only [path, reduceCtorEq, ite_false, loopPrefix, List.map_append, List.all_append, loopNoCalls]
      rfl
  have hi := List.all_eq_true.mp hall x.2 (observe_mem_snd hx)
  simpa using hi

private theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e m a (outcome false m a)) := by
  obtain ⟨tr, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.runPrefix.walked (pathCloses e m a _)
  exact ⟨rfl, hp⟩

private theorem projectedResult (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.regs.get .rax).toNat r.final.mem.read := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff false (roomKeys m a) (roomBits m a) (roomBlocks m a)
    (roomHeaders m a) (roomRoots m a)
  change (outcome false m a = .success ↔ _) at h
  by_cases hx : outcome false m a = .success
  · have hw := h.mp hx
    have ht : exact m a < 2 ^ 64 := hw.2
    change accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) at hw
    simp only [hx, hw, ite_true]
    refine ⟨rfl, ht, ?_⟩
    rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.2.2.2.1,
      addr_exact ht]
    rfl
  · have hw : ¬accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) := fun he => hx (h.mpr he)
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem accessKind (e : Env) (a : Args) (x : Exit) (d : DataAccess)
    (h : d ∈ roomAccesses e a x) :
    d = ⟨true, addr a.size, 8⟩ ∨ ∃ off : Nat, off + 8 ≤ 40 ∧ d = ⟨false, addr (a.room + off), 8⟩ := by
  have all (ds : List DataAccess)
      (hds : ∀ ac ∈ ds, ac = ⟨true, addr a.size, 8⟩ ∨
        ∃ off : Nat, off + 8 ≤ 40 ∧ ac = ⟨false, addr (a.room + off), 8⟩)
      (hd : d ∈ ds) :
      d = ⟨true, addr a.size, 8⟩ ∨ ∃ off : Nat, off + 8 ≤ 40 ∧ d = ⟨false, addr (a.room + off), 8⟩ :=
    hds d hd
  have rd (off : Nat) (hoff : off + 8 ≤ 40) :
      (⟨false, addr (a.room + off), 8⟩ : DataAccess) = ⟨true, addr a.size, 8⟩ ∨
        ∃ j : Nat, j + 8 ≤ 40 ∧ (⟨false, addr (a.room + off), 8⟩ : DataAccess) =
          ⟨false, addr (a.room + j), 8⟩ :=
    Or.inr ⟨off, hoff, rfl⟩
  have key : keyAccess a = ⟨true, addr a.size, 8⟩ ∨
      ∃ j : Nat, j + 8 ≤ 40 ∧ keyAccess a = ⟨false, addr (a.room + j), 8⟩ := rd 0 (by decide)
  have wr : (⟨true, addr a.size, 8⟩ : DataAccess) = ⟨true, addr a.size, 8⟩ ∨
      ∃ j : Nat, j + 8 ≤ 40 ∧ (⟨true, addr a.size, 8⟩ : DataAccess) =
        ⟨false, addr (a.room + j), 8⟩ := Or.inl rfl
  apply all (roomAccesses e a x) _ h
  intro ac ha
  cases x <;> simp [roomAccesses, footprint, suffixCount] at ha <;>
    grind [rd 8 (by decide), rd 16 (by decide), rd 24 (by decide), rd 32 (by decide)]

private theorem permitted (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (hb : e.bound = 8) (r : Replay e m a) (w : Bool) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e w (events e m a (outcome false m a))) :
    if w then writable m a p else readable m a p := by
  rw [dataFootprint e m a r hb] at hp
  obtain ⟨d, hd, had⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hmem, hw⟩ := List.mem_filter.mp hd
  rcases accessKind e a _ d hmem with h | ⟨off, hfit, h⟩
  · subst d
    have htrue : w = true := by simpa using hw.symm
    subst w
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp had
    exact within_of_add he.2.2.2.1 (List.mem_range.mp hj)
  · subst d
    have hfalse : w = false := by simpa using hw
    subst w
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp had
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [← BitVec.ofNat_add, Nat.add_assoc]
    exact inRoom (j := off + j) he.2.1 (by omega)

private theorem projectedUnchanged (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.mem.read p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome false m a = .success
  · rw [ite_eq_left h]
    exact writeSize_q_unchanged _ _ _ he.2.2.2.1 _ hp
  · rw [ite_eq_right h]

attribute [local irreducible] SeenSize.result

private theorem assemble (e : Env) (m : Memory) (a : Args) (run : Lantern.Contract.Run)
    (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 8) (bounded : run.steps ≤ 170)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a run := by
  have st : spec.result m a run.status run.after := by simpa only [spec] using status
  refine ⟨st, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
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
    (bounded : tr.length ≤ 170) (called : calls e (observe e.cpu (tr.map Prod.snd)) = []) :
    spec.Guarantees .x86_64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed stacked bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e m a (outcome false m a))) := by
  have hs : stackUse e (events e m a (outcome false m a)) ≤ 8 := by
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack y hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  exact observedGuarantees e m a r.final _ _ rfl (projectedResult e m a he ha r)
    (permitted e m a he ha.1.bound r false) (permitted e m a he ha.1.bound r true)
    (projectedUnchanged e m a he ha r) hs (pathLength e m a) (noCalls e m a _)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.runPrefix.walked, pathCloses e m a _, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hrun⟩ := agreeTrace e m a r hex
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, hf.symm ▸ r.returnAbi⟩

private theorem roomEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    roomKeys m₁ a = roomKeys m₂ a ∧ outcome false m₁ a = outcome false m₂ a := by
  have eq (j : Nat) (hj : j + 8 ≤ 40) : u64At m₁ (a.room + j) = u64At m₂ (a.room + j) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    rw [Nat.add_assoc]
    exact h _ (inRoom (j := j + i) he.2.1 (by omega)) not_false
  have hk : roomKeys m₁ a = roomKeys m₂ a := eq 0 (by decide)
  have hb : roomBits m₁ a = roomBits m₂ a := eq 8 (by decide)
  have hc : roomBlocks m₁ a = roomBlocks m₂ a := eq 16 (by decide)
  have hh : roomHeaders m₁ a = roomHeaders m₂ a := eq 24 (by decide)
  have hr : roomRoots m₁ a = roomRoots m₂ a := eq 32 (by decide)
  exact ⟨hk, by simp only [outcome, hk, hb, hc, hh, hr]⟩

private theorem pathEq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (x : Exit)
    (hb : e₁.base = e₂.base) (hk : roomKeys m₁ a = roomKeys m₂ a) :
    path e₁ m₁ a x = path e₂ m₂ a x := by
  unfold path loopPrefix firstSteps loopPath loopContinue loopDone suffixSteps
  simp only [hb, hk]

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
  obtain ⟨hkeys, houtcome⟩ := roomEq he₁ hmem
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
  apply observedTrace e₁ e₂ _ _ (path e₁ m₁ a (outcome false m₁ a)) (path e₂ m₂ a (outcome false m₂ a))
  · rw [dataFootprint e₁ m₁ a re₁ ha₁.1.bound, dataFootprint e₂ m₂ a re₂ ha₂.1.bound, houtcome]
    simp only [accessedBytes, hp, roomAccesses, footprint, hsp]
  · rw [dataFootprint e₁ m₁ a re₁ ha₁.1.bound, dataFootprint e₂ m₂ a re₂ ha₂.1.bound, houtcome]
    simp only [accessedBytes, hp, roomAccesses, footprint, hsp]
  · exact (noCalls e₁ m₁ a _).trans (noCalls e₂ m₂ a _).symm
  · rw [houtcome]
    rw [pathEq e₁ e₂ m₁ m₂ a _ hbase hkeys]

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
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁ m₁ a _)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂ m₂ a _)).1
  obtain ⟨hkeys, houtcome⟩ := roomEq he₁ hmem
  rw [h₁, h₂, houtcome, pathEq e₁ e₂ m₁ m₂ a _ hpub.1 hkeys]

/-- Placements in the lower canonical half that leave room for witness data. -/
abbrev PlacementRange (b : Nat) : Prop := 0x4000 ≤ b ∧ b + 149 ≤ 2 ^ 47

def PlacementWitness (preset : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = preset ∧ spec.entry m a ∧ machine.admissible e m a

private def sample (preset : Preset) : Args := ⟨preset, 0x2000, 0x2100⟩
private def sampleSp : Val := 0x3008
private def sampleMem (b : Nat) : Mem := mkCodeMem (addr b) bytes0
private def sampleEnv (preset : Preset) (b : Nat) : Env := {
  base := addr b
  textSize := 149
  fetch := fetchAt bytes0 instrAt (addr b)
  loaded := bytesLoaded bytes0 (addr b)
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr (sample preset).room)).set .rsi (addr (sample preset).size)
           rip := addr b, flags := {}, mem := sampleMem b, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem belowImage {b : Nat} (h : PlacementRange b) (q : Val) (hq : q.toNat < 0x4000) :
    ¬(q - addr b).toNat < 149 := by
  have hn : b < 2 ^ 64 := by have := h.2; omega
  rw [BitVec.toNat_sub, addr_exact hn]
  have := q.isLt
  have := h.1
  have := h.2
  omega

private theorem sampleReadBelow {b : Nat} (h : PlacementRange b) (p : Val) (hp : p.toNat < 0x4000) :
    (sampleMem b).read p = 0#8 := by
  have hnone : ((List.finRange bytes0.size).map fun i =>
      (addr b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat)).find?
      (fun x => x.1 == p) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [beq_iff_eq]
    intro heq
    apply belowImage h p hp
    have hi : i.val < 149 := by simpa only [imageSize] using i.isLt
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, addr_exact (by omega)]
    exact hi
  simp only [sampleMem, Mem.read, mkCodeMem]
  rw [hnone]
  rfl

set_option maxRecDepth 12000 in
/-- Each aligned-stack witness uses the image at the supplied linked address. -/
theorem nonVacuityAt (preset : Preset) (b : Nat) (h : PlacementRange b) :
    PlacementWitness preset b := by
  have hn : b < 2 ^ 64 := by have := h.2; omega
  have hcanon : (addr b).toNat + bytes0.size ≤ 2 ^ 47 := by
    rw [addr_exact hn, imageSize]
    exact h.2
  have hfit : (addr b).toNat + bytes0.size ≤ 2 ^ 64 := by omega
  have hret : (sampleMem b).readSize .q sampleSp = 0 := by
    have hrd : (sampleMem b).readN sampleSp 8 = ({} : Mem).readN sampleSp 8 := by
      apply readN_congr
      intro j hj
      have hlow : (sampleSp + addr j).toNat < 0x4000 := by
        rw [BitVec.toNat_add, addr_exact (by omega)]
        change (0x3008 + j) % (2 ^ 64) < 0x4000
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      exact sampleReadBelow h _ hlow
    exact hrd
  refine ⟨sampleEnv preset b, (sampleMem b).read, sample preset, addr_exact hn, rfl, ?_, ?_⟩
  · change entry (sampleMem b).read (sample preset)
    change 0x2000 % 8 = 0 ∧ Fits 0x2000 40 ∧ 0x2100 % 8 = 0 ∧ Fits 0x2100 8 ∧ Apart 0x2000 40 0x2100 8
    unfold Fits Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · cases preset
      · exact ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
      · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, mkCodeMem_bytesLoaded _ _ hfit hcanon, rfl, ?_,
        fun _ => rfl, by change 2 ≤ 6; decide, ?_, ?_, rfl, by change 0x3008 % 16 = 8; decide,
        by change 8 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2 ^ 64; decide, ?_, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · change addr b = addr b + 0
        simp
      · intro n hn'
        simp only [argsList, sample, List.mem_cons, List.not_mem_nil, or_false] at hn'
        rcases hn' with rfl | rfl <;> decide
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · change canonical ((sampleMem b).readSize .q sampleSp) = true
        rw [hret]
        decide
      · intro p hp
        have hlow : stackLow (sampleEnv preset b) = 0x3008#64 := by
          change sampleSp + 8 - 8 = 0x3008#64
          rfl
        unfold stack at hp
        rw [hlow] at hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨belowImage h p (by omega), ?_, ?_⟩
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2028 at h
          omega
        · intro h
          change 0x2100 ≤ p.toNat ∧ p.toNat < 0x2108 at h
          omega
      · intro p hp
        change 0x2100 ≤ p.toNat ∧ p.toNat < 0x2108 at hp
        exact belowImage h p (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := nonVacuityAt .minimal 0x4000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_seen_size

namespace Lantern.X86_64.lantern_seen_size

abbrev machine := Lantern.Proofs.X86_64.lantern_seen_size.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_seen_size.stepBound

theorem equal : Lantern.Reference.SeenSize.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_seen_size.equal

theorem publicTrace : Lantern.Reference.SeenSize.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_seen_size.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_seen_size.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_seen_size.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_seen_size.controlTrace

end Lantern.X86_64.lantern_seen_size
