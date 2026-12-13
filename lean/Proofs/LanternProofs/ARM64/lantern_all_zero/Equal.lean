import LanternProofs.ARM64.lantern_all_zero.Replay

namespace Lantern.Proofs.ARM64.lantern_all_zero

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem accessWithin (base len : Nat) (hf : Fits base len) (w : Bool)
    {p : Lantern.Reference.Address} (hp : p ∈ DataAccess.addresses ⟨w, addr base, len⟩) :
    Within base len p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' : i < len := List.mem_range.mp hi
  unfold Fits at hf
  rw [addr_add_nat _ _ (by omega)]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readPermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (events e a (count m a))) :
    readable m a p := by
  unfold dataBytes at hp
  obtain ⟨ac, hac, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hac, hread⟩ := List.mem_filter.mp hac
  rw [eventsAccess] at hac
  rcases List.mem_append.mp hac with hac | hac
  · rcases List.mem_append.mp hac with hac | hac
    · simp only [List.mem_singleton] at hac
      subst ac
      exact .inl (accessWithin _ _ he.lenFits _ haddr)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hac
      have hi := List.mem_range.mp hi
      have hf := he.bytesFits
      unfold Fits at hf
      have hw := accessWithin _ 1 (by unfold Fits; omega) false haddr
      unfold Within at hw
      exact .inr ⟨by omega, by omega⟩
  · simp only [List.mem_singleton] at hac
    subst ac
    cases hread

private theorem writePermitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (events e a (count m a))) :
    writable m a p := by
  unfold dataBytes at hp
  obtain ⟨ac, hac, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hac, hwrite⟩ := List.mem_filter.mp hac
  rw [eventsAccess] at hac
  rcases List.mem_append.mp hac with hac | hac
  · rcases List.mem_append.mp hac with hac | hac
    · simp only [List.mem_singleton] at hac
      subst ac
      cases hwrite
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hac
      cases hwrite
  · simp only [List.mem_singleton] at hac
    subst ac
    exact accessWithin _ _ he.outFits _ haddr

private theorem assemble (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (run : Lantern.Contract.Run) (status : result m a run.status run.after)
    (reads : ∀ p ∈ run.reads, readable m a p) (writes : ∀ p ∈ run.writes, writable m a p)
    (fixed : ∀ p, ¬writable m a p → run.after p = m p)
    (stacked : run.stack ≤ 0) (bounded : run.steps ≤ 5 * count m a + 9)
    (called : run.calls = []) (effects : run.effects = []) :
    spec.Guarantees .arm64 stepBound (stack e) m a run := by
  refine ⟨status, fun p hp => .inl (writes p hp), fun p hp => .inl (reads p hp),
    fun p hp _ _ => fixed p hp, fun _ _ h => h.elim, fun _ => effects, ?_, stacked, bounded, effects⟩
  intro c hc
  rw [called] at hc
  exact (List.not_mem_nil hc).elim

private theorem unchanged (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : Admit e m a) (f : State) (h : Replay e m a f)
    (p : Lantern.Reference.Address) (hp : ¬writable m a p) :
    f.mem.read8 p = m p := by
  rw [h.memory, ← ha.2.memory p]
  exact read8_write64_outside _ _ he.outFits _ _ hp

private theorem projectedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : Admit e m a) (f : State) (h : Replay e m a f) :
    result m a (f.readReg64 (r 0)).toNat f.mem.read8 := by
  refine ⟨by rw [h.status]; rfl, ?_, unchanged e m a he ha f h⟩
  have hv : flag m a < 2^64 := by unfold flag; split <;> decide
  refine ⟨hv, ?_⟩
  rw [h.memory, readLE_write64 _ _ _ he.outFits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

attribute [local irreducible] events

private theorem observed (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : State) (es : List Event) (run : Lantern.Contract.Run) (hr : run = project e f es)
    (status : result m a (f.readReg64 (r 0)).toNat f.mem.read8)
    (reads : ∀ p ∈ dataBytes e false es, readable m a p)
    (writes : ∀ p ∈ dataBytes e true es, writable m a p)
    (fixed : ∀ p, ¬writable m a p → f.mem.read8 p = m p)
    (stacked : stackUse e es = 0) (bounded : es.length ≤ 5 * count m a + 9)
    (called : calls e es = []) : spec.Guarantees .arm64 stepBound (stack e) m a run := by
  subst run
  exact assemble e m a _ status reads writes fixed (Nat.le_of_eq stacked) bounded called rfl

private theorem projected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : Admit e m a) (f : State) (h : Replay e m a f) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f (events e a (count m a))) :=
  observed e m a f _ _ rfl (projectedResult e m a he ha f h) (readPermitted e m a he)
    (writePermitted e m a he) (unchanged e m a he ha f h)
    (stackUse_eq_zero_of_sp e _ (fun ev hv => (eventInvariants e a _ ev hv).1))
    (Nat.le_of_eq (eventsLength e a _))
    (calls_eq_nil_of_all e _ (fun ev hv => (eventInvariants e a _ ev hv).2))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, h⟩ := replay e m a he ha
  refine ⟨⟨f, _, _, h.walked, rfl⟩, ?_⟩
  intro u run ⟨es, hw, hr⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw h.walked
  exact ⟨hr.symm ▸ projected e m a he ha _ h, h.returned⟩

private def keep (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private def sameObservations (r₁ r₂ : Lantern.Contract.Run) : Prop :=
  r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps

private theorem observedTrace (e₁ e₂ : Env) (f₁ f₂ : State) (es₁ es₂ : List Event)
    (hev : es₁ = es₂) (hkeep : keep e₁ = keep e₂)
    (hc₁ : calls e₁ es₁ = []) (hc₂ : calls e₂ es₂ = []) :
    sameObservations (project e₁ f₁ es₁) (project e₂ f₂ es₂) := by
  cases hev
  have hbytes (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₁ := by
    change List.filter (keep e₁) _ = List.filter (keep e₂) _
    rw [hkeep]
  exact ⟨hbytes false, hbytes true, hc₁.trans hc₂.symm, rfl, rfl⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  change Env at e₁ e₂
  change State at f₁ f₂
  change sameObservations r₁ r₂
  obtain ⟨u₁, h₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨u₂, h₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨es₁, hw₁, hr₁⟩ := ex₁
  obtain ⟨es₂, hw₂, hr₂⟩ := ex₂
  rw [hr₁, hr₂, (DWalk.unique hw₁ h₁.walked).2, (DWalk.unique hw₂ h₂.walked).2]
  obtain ⟨hb, ht, _, hk, _, hs, _⟩ := hpub
  have hlen := count_public m₁ m₂ a he₁ hmem
  have hev := eventsCongr hb hs a (count m₂ a)
  rw [hlen, hev]
  have hkeep : keep e₁ = keep e₂ := by funext p; simp [keep, stack, image, hb, ht, hk, hs]
  exact observedTrace e₁ e₂ f₁ f₂ _ _ rfl hkeep
    (calls_eq_nil_of_all _ _ (fun ev h => (eventInvariants e₂ a _ ev h).2))
    (calls_eq_nil_of_all _ _ (fun ev h => (eventInvariants e₂ a _ ev h).2))

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Event, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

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
  obtain ⟨u₁, r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨u₂, r₂⟩ := replay e₂ m₂ a he₂ ha₂
  obtain ⟨hb, _, _, _, _, hs, _⟩ := hpub
  rw [(DWalk.unique hw₁ r₁.walked).2, (DWalk.unique hw₂ r₂.walked).2, count_public m₁ m₂ a he₁ hmem,
    eventsCongr hb hs]

private def sampleArgs : Args := ⟨0x20000, 0x30000, 0x40000⟩
private def sampleBase : Lantern.Reference.Address := 0x1000
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 52 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x10000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.bytes)).write 1
      (addr sampleArgs.length)).write 2 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 52
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 52 at hi
  have hp : (sampleBase + addr i).toNat = 0x1000 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x1000 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x1000 from rfl, hi']
    rw [ite_eq_left (by omega : 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + 52),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x1000 + 52 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0#8) := by
    change (if 0x1000 ≤ q.toNat ∧ q.toNat < 0x1000 + 52 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x1000 ≤ q.toNat ∧ q.toNat < 0x1000 + 52))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hn : count sampleMem.read8 sampleArgs = 0 := by decide
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs,
    ⟨by decide, by decide, by decide, by decide, ?_, by unfold Fits; decide, by unfold Fits; decide, .inl hn, ?_⟩, ?_⟩
  · unfold Fits
    rw [hn]
    decide
  · unfold Apart
    decide
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x10000 - 0 ≤ q.toNat ∧ q.toNat < 0x10000 at hq
      omega
    · intro q hq h
      change 0x40000 ≤ q.toNat ∧ q.toNat < 0x40000 + 8 at hq
      change 0x1000 ≤ q.toNat ∧ q.toNat < 0x1000 + 52 at h
      omega
    · intro q hq
      change 0x10000 - 0 ≤ q.toNat ∧ q.toNat < 0x10000 at hq
      omega
    · intro q hq
      rcases hq with hq | hq
      · change 0x30000 ≤ q.toNat ∧ q.toNat < 0x30000 + 8 at hq
        exact (samplePerm q (by omega)).1
      · change Within sampleArgs.bytes (count sampleMem.read8 sampleArgs) q at hq
        rw [hn] at hq
        unfold Within at hq
        omega
    · intro q hq
      change 0x40000 ≤ q.toNat ∧ q.toNat < 0x40000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_all_zero

namespace Lantern.ARM64.lantern_all_zero

abbrev machine := Lantern.Proofs.ARM64.lantern_all_zero.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_all_zero.stepBound

theorem equal : Lantern.Reference.AllZero.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_all_zero.equal

theorem publicTrace : Lantern.Reference.AllZero.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_all_zero.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AllZero.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_all_zero.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_all_zero.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_all_zero.controlTrace

end Lantern.ARM64.lantern_all_zero
