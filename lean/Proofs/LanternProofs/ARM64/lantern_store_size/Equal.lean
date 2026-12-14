import LanternProofs.ARM64.lantern_store_size.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_store_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_store_size
open Lantern.Reference Lantern.Reference.StoreSize Lantern.Proofs.StoreSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

private def keep (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (image e p)

private theorem readBytes (e : Env) (a : Args) (x : Exit) :
    dataBytes e false (events e a x) =
      (DataAccess.addresses ⟨false, addr (a.room + 8), 8⟩ ++
        if readsNodes x then DataAccess.addresses ⟨false, addr a.room, 8⟩ else []).filter (keep e) := by
  cases x <;> rfl

private theorem writeBytes (e : Env) (a : Args) (x : Exit) :
    dataBytes e true (events e a x) =
      if x = .success then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (keep e) else [] := by
  cases x <;> rfl

private theorem callsNil (e : Env) (a : Args) (x : Exit) : calls e (events e a x) = [] := by
  cases x <;> rfl

private theorem stackZero (e : Env) (a : Args) (x : Exit) : stackUse e (events e a x) = 0 := by
  apply stackUse_eq_zero_of_sp
  intro ev hm
  unfold events at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    rfl
  · by_cases hx : x = .success
    · simp [hx] at hm
    · simp only [hx, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl <;> rfl

private theorem stepCount (e : Env) (a : Args) (x : Exit) : (events e a x).length ≤ 16 := by
  simp only [events, List.length_append, List.length_map, List.length_range]
  cases x <;> simp [prefixCount] <;> decide

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.readReg64 (Lantern.Proofs.ARM64.lantern_store_size.r 0)).toNat r.final.mem.read8 := by
  rw [result_iff, r.status, r.memory]
  have h := exitSuccess_iff a.preset (u64At m a.room) (u64At m (a.room + 8))
  change (outcome m a = .success ↔ _) at h
  by_cases hx : outcome m a = .success
  · have hw := h.mp hx
    simp only [hx, hw, ite_true]
    refine ⟨rfl, hw, ?_⟩
    rw [readLE_write64 _ _ _ he.2.2.2.1, addr_exact hw]
  · have hw : ¬accepts a.preset (u64At m a.room) (u64At m (a.room + 8)) := fun he => hx (h.mpr he)
    simp only [hx, hw, ite_false]
    exact ⟨rfl, fun i _ => ha.2.memory (addr (a.size + i))⟩

private theorem readPermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (x : Exit) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (events e a x)) : readable m a p := by
  rw [readBytes] at hp
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    rw [← BitVec.ofNat_add]
    have hj8 : j < 8 := List.mem_range.mp hj
    rw [Nat.add_assoc]
    exact inRoom (j := 8 + j) he.2.1 (by omega)
  · by_cases hx : readsNodes x = true
    · simp only [hx, ite_true] at h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      rw [← BitVec.ofNat_add]
      have hj8 : j < 8 := List.mem_range.mp hj
      exact inRoom (j := j) he.2.1 (by omega)
    · simp [hx] at h

private theorem writePermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (x : Exit) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (events e a x)) : writable m a p := by
  rw [writeBytes] at hp
  by_cases hx : x = .success
  · rw [ite_eq_left hx] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
    simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
      (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · simp [hx] at hp

private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    r.final.mem.read8 p = m p := by
  rw [r.memory, ← ha.2.memory p]
  by_cases h : outcome m a = .success
  · rw [ite_eq_left h]
    exact read8_write64_outside _ _ he.2.2.2.1 _ _ hp
  · rw [ite_eq_right h]

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 16)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a run := by
  refine ⟨status, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p hp _ _ => fixed p hp, fun _ _ h => h.elim, fun _ => effects, ?_, stacked, bounded, effects⟩
  intro c hc
  rw [called] at hc
  exact (List.not_mem_nil hc).elim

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
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 16) (called : calls e es = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a r := by
  subst r
  exact assemble e m a _ status reads writes fixed (Nat.le_of_eq stacked) bounded called rfl

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e a (outcome m a))) :=
  observedGuarantees e m a r.final (events e a (outcome m a)) _ rfl
    (projectedResult e m a he ha r) (readPermitted e m a he _) (writePermitted e m a he _)
    (unchanged e m a he ha r) (stackZero e a _) (stepCount e a _) (callsNil e a _)


theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨es, hw, hrun⟩ := hx
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he ha r, r.returnAbi⟩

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
  have hout := outcomeEq he₁ hmem
  obtain ⟨hb, ht, _, hk, _, hp, _⟩ := hpub
  have hev : events e₁ a (outcome m₂ a) = events e₂ a (outcome m₂ a) := by
    simp only [events, atOffset, hb, hp]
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
  rw [h₁, h₂, outcomeEq he₁ hmem]
  obtain ⟨hb, _, _, _, _, hp, _⟩ := hpub
  simp only [events, atOffset, hb, hp]

private def sampleArgs : Args := ⟨.minimal, 0x2000000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x46fd40
private def sampleProg : Program := .ofWords sampleBase words1.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 72 then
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
  textBytes := 72
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 72 at hi
  have hp : (sampleBase + addr i).toNat = 0x46fd40 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x46fd40 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x46fd40 from rfl, hi']
    rw [ite_eq_left (by omega : 0x46fd40 ≤ 0x46fd40 + i ∧ 0x46fd40 + i < 0x46fd40 + 72),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x46fd40 + 72 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0#8) := by
    change (if 0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 72 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 72))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change entry sampleMem.read8 sampleArgs
    unfold entry Fits Apart
    decide
  · refine ⟨⟨⟨⟨none, .minimal, none, 1⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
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
      change 0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 72 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 16 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_store_size

namespace Lantern.ARM64.lantern_store_size

abbrev machine := Lantern.Proofs.ARM64.lantern_store_size.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_store_size.stepBound

theorem equal : Lantern.Reference.StoreSize.spec.Equal .arm64 stepBound machine := Lantern.Proofs.ARM64.lantern_store_size.equal
theorem publicTrace : Lantern.Reference.StoreSize.spec.PublicTrace machine := Lantern.Proofs.ARM64.lantern_store_size.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreSize.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.ARM64.lantern_store_size.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_store_size.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_store_size.controlTrace

end Lantern.ARM64.lantern_store_size
