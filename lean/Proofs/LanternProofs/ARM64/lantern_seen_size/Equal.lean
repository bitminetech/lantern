import LanternProofs.ARM64.lantern_seen_size.Complete
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false


private def keep (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (image e p)

private theorem callsNil (e : Env) (a : Args) (path : List Nat) :
    calls e (events e a path) = [] := by
  induction path with
  | nil => rfl
  | cons n path ih => exact ih

private theorem stackZero (e : Env) (a : Args) (path : List Nat) :
    stackUse e (events e a path) = 0 := by
  apply stackUse_eq_zero_of_sp
  intro ev hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  rfl

private theorem stepCount (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e a (offsets m a)).length ≤ 166 := by
  simp only [events, offsets, List.length_map, List.length_append]
  have suf (x : Exit) : (suffixOffsets x).length ≤ 27 := by
    cases x <;> decide
  have ret (x : Exit) : (if x = .success then ([] : List Nat) else [152, 156]).length ≤ 2 := by
    split <;> decide
  have hs := suf (outcome true m a)
  have hr := ret (outcome true m a)
  by_cases hx : outcome true m a = .tooManyKeys
  · simp only [prefixOffsets, hx, ite_true]
    decide
  · have hk : roomKeys m a < 2 ^ 31 := by
      by_cases h : roomKeys m a < 2 ^ 31
      · exact h
      · exact (hx (by simp [outcome, exitFor, Nat.le_of_not_gt h])).elim
    have hc := (loopCount_spec hk).1
    simp only [prefixOffsets, hx, ite_false, List.length_append, loopPathLength]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (value r.final 0).toNat r.final.mem.read8 := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff true (roomKeys m a) (roomBits m a) (roomBlocks m a)
    (roomHeaders m a) (roomRoots m a)
  change outcome true m a = .success ↔ _ at h
  by_cases hx : outcome true m a = .success
  · have hw := h.mp hx
    have hf : exact m a < 2 ^ 64 := hw.2
    change accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) at hw
    simp only [hx, hw, ite_true]
    refine ⟨rfl, hf, ?_⟩
    rw [readLE_write64 _ _ _ he.2.2.2.1, addr_exact hf]
    rfl
  · have hw : ¬accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
      (u64At m (a.room + 24)) (u64At m (a.room + 32)) := fun h' => hx (h.mpr h')
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem inReadWord {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (k : Nat) (hk : k + 8 ≤ 40) (p : Lantern.Reference.Address)
    (hp : p ∈ DataAccess.addresses ⟨false, addr (a.room + k), 8⟩) : readable m a p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  have h8 : j < 8 := List.mem_range.mp hj
  exact inRoom he.2.1 (by omega)

private theorem inWriteWord {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (p : Lantern.Reference.Address)
    (hp : p ∈ DataAccess.addresses ⟨true, addr a.size, 8⟩) : writable m a p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
  simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
    (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))

private theorem permitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (write : Bool) (path : List Nat) (p : Lantern.Reference.Address)
    (h : p ∈ dataBytes e write (events e a path)) :
    if write then writable m a p else readable m a p := by
  obtain ⟨ac, has, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hev, hw⟩ := List.mem_filter.mp has
  obtain ⟨ev, hes, hac⟩ := List.mem_flatMap.mp hev
  obtain ⟨off, _, rfl⟩ := List.mem_map.mp hes
  let accesses : Nat → List DataAccess := fun off => match off with
    | 0 => [⟨false, addr a.room, 8⟩, ⟨false, addr (a.room + 8), 8⟩]
    | 4 => [⟨false, addr (a.room + 16), 8⟩, ⟨false, addr (a.room + 24), 8⟩]
    | 120 => [⟨false, addr (a.room + 32), 8⟩]
    | 140 => [⟨true, addr a.size, 8⟩]
    | _ => []
  have hcases : ac ∈ accesses off := hac
  unfold accesses at hcases
  split at hcases
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
    rcases hcases with rfl | rfl
    · simp at hw
      subst write
      exact inReadWord he 0 (by decide) p hp
    · simp at hw
      subst write
      exact inReadWord he 8 (by decide) p hp
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
    rcases hcases with rfl | rfl
    · simp at hw
      subst write
      exact inReadWord he 16 (by decide) p hp
    · simp at hw
      subst write
      exact inReadWord he 24 (by decide) p hp
  · rw [List.mem_singleton] at hcases
    subst ac
    simp at hw
    subst write
    exact inReadWord he 32 (by decide) p hp
  · rw [List.mem_singleton] at hcases
    subst ac
    simp at hw
    subst write
    exact inWriteWord he p hp
  · exact (List.not_mem_nil hcases).elim


private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.mem.read8 p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome true m a = .success
  · rw [ite_eq_left h]
    exact read8_write64_outside _ _ he.2.2.2.1 _ _ hp
  · rw [ite_eq_right h]

attribute [local irreducible] SeenSize.result

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 166)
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
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 166) (called : calls e es = []) :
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

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e a (offsets m a))) := by
  apply observedGuarantees e m a r.final (events e a (offsets m a)) _ rfl
  · exact projectedResult e m a he ha r
  · exact permitted e m a he false _
  · exact permitted e m a he true _
  · exact unchanged e m a he ha r
  · exact stackZero e a _
  · exact stepCount e m a
  · exact callsNil e a _


theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨es, hw, hrun⟩ := hx
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, r.returnAbi⟩


private theorem offsetsEq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    offsets m₁ a = offsets m₂ a := by
  have eq (j : Nat) (hj : j + 8 ≤ 40) : u64At m₁ (a.room + j) = u64At m₂ (a.room + j) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    rw [Nat.add_assoc]
    exact h _ (inRoom (j := j + i) he.2.1 (by omega)) not_false
  have keys : roomKeys m₁ a = roomKeys m₂ a := eq 0 (by decide)
  have bits : roomBits m₁ a = roomBits m₂ a := eq 8 (by decide)
  have blocks : roomBlocks m₁ a = roomBlocks m₂ a := eq 16 (by decide)
  have headers : roomHeaders m₁ a = roomHeaders m₂ a := eq 24 (by decide)
  have roots : roomRoots m₁ a = roomRoots m₂ a := eq 32 (by decide)
  simp only [offsets, outcome, keys, bits, blocks, headers, roots]
  rfl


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
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  rcases ex₁ with ⟨es₁, hw₁, hr₁⟩
  rcases ex₂ with ⟨es₂, hw₂, hr₂⟩
  have h₁ := (DWalk.unique hw₁ rep₁.walked).2
  have h₂ := (DWalk.unique hw₂ rep₂.walked).2
  rw [hr₁, hr₂, h₁, h₂]
  have hout := offsetsEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, hp, _⟩ := hpub
  have hev : events e₁ a (offsets m₂ a) = events e₂ a (offsets m₂ a) := by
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
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  have h₁ := (DWalk.unique hw₁ r₁.walked).2
  have h₂ := (DWalk.unique hw₂ r₂.walked).2
  rw [h₁, h₂, offsetsEq he₁ hmem]
  obtain ⟨hb, _, _, _, _, hp, _⟩ := hpub
  rw [show events e₁ a (offsets m₂ a) = events e₂ a (offsets m₂ a) by
    unfold events
    apply List.map_congr_left
    intro off _
    simp only [atOffset, hb, hp]]

private def sampleArgs : Args := ⟨.minimal, 0x2000000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x457390
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 160 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.room)).write 1 (addr sampleArgs.size)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 160
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 160 at hi
  have hp : (sampleBase + addr i).toNat = 0x457390 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x457390 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x457390 from rfl, hi']
    rw [ite_eq_left (by omega : 0x457390 ≤ 0x457390 + i ∧ 0x457390 + i < 0x457390 + 160),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x457390 + 160 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0#8) := by
    change (if 0x457390 ≤ q.toNat ∧ q.toNat < 0x457390 + 160 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x457390 ≤ q.toNat ∧ q.toNat < 0x457390 + 160))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change entry sampleMem.read8 sampleArgs
    unfold entry Fits Apart
    decide
  · refine ⟨⟨⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      { loaded := sampleLoaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x457390 ≤ q.toNat ∧ q.toNat < 0x457390 + 160 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 40 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_seen_size

namespace Lantern.ARM64.lantern_seen_size

abbrev machine := Lantern.Proofs.ARM64.lantern_seen_size.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_seen_size.stepBound

theorem equal : Lantern.Reference.SeenSize.spec.Equal .arm64 stepBound machine := Lantern.Proofs.ARM64.lantern_seen_size.equal
theorem publicTrace : Lantern.Reference.SeenSize.spec.PublicTrace machine := Lantern.Proofs.ARM64.lantern_seen_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.ARM64.lantern_seen_size.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_seen_size.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_seen_size.controlTrace

end Lantern.ARM64.lantern_seen_size
