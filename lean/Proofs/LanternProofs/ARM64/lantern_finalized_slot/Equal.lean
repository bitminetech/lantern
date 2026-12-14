import LanternProofs.ARM64.lantern_finalized_slot.Replay

namespace Lantern.Proofs.ARM64.lantern_finalized_slot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 4096
set_option maxHeartbeats 5500000

private def visible (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private theorem dataWord (e : Env) (m : Lantern.Reference.Memory) (a : Args) (write : Bool) :
    dataBytes e write (events e m a) =
      (DataAccess.addresses ⟨write, addr (if write then a.out else a.epoch), 8⟩).filter (visible e) := by
  unfold events offsets prefixOffsets
  split <;> cases write <;> rfl

private theorem readPermitted (e : Env) (a : Args) (he : Entry m a) :
    ∀ q ∈ dataBytes e false (events e m a), readable m a q := by
  intro q hq
  rw [dataWord] at hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  change Within a.epoch 8 (addr a.epoch + addr j)
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0)
    he.epochFits (by decide) (List.mem_range.mp hj)

private theorem writePermitted (e : Env) (a : Args) (he : Entry m a) :
    ∀ q ∈ dataBytes e true (events e m a), writable m a q := by
  intro q hq
  rw [dataWord] at hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  change Within a.out 8 (addr a.out + addr j)
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0)
    he.outFits (by decide) (List.mem_range.mp hj)

private theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (events e m a) = [] := by
  unfold events offsets prefixOffsets
  split <;> rfl

private theorem stackUseZero (e : Env) (a : Args) : stackUse e (events e m a) = 0 := by
  apply stackUse_eq_zero_of_sp
  intro event he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem execUnique (r : Replay e m a) (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (events e m a) := by
  obtain ⟨trace, hw, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨rfl, hp⟩

private theorem guarantees (r : Replay e m a) (he : Entry m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (writePermitted e a he q hq),
    fun q hq => Or.inl (readPermitted e a he q hq),
    fun q hq _ _ => r.frame q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (events e m a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e m a) ≤ 0
    rw [stackUseZero]
    decide
  · exact eventBound e m a

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a he ha
  refine ⟨⟨r.final, project e r.final (events e m a), ⟨events e m a, r.walked, rfl⟩⟩, ?_⟩
  intro f run ex
  obtain ⟨rfl, rfl⟩ := execUnique r ex
  exact ⟨guarantees r he, r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 run1 run2 he1 he2 h1 h2 pub hmem ex1 ex2
  obtain ⟨r1⟩ := replay e1 m1 a he1 h1
  obtain ⟨r2⟩ := replay e2 m2 a he2 h2
  obtain ⟨rfl, rfl⟩ := execUnique r1 ex1
  obtain ⟨rfl, rfl⟩ := execUnique r2 ex2
  change Env at e1 e2
  have hp : visible e1 = visible e2 := by
    funext q
    rcases pub with ⟨hb, hz, _, hk, _, hs, _⟩
    simp [visible, stack, image, hb, hz, hk, hs]
  have hh : high m1 a = high m2 a := by
    unfold high
    rw [publicEpoch he1 (m₂ := m2) (fun q hq => hmem q hq (by simp [spec]))]
  refine ⟨?_, ?_, (noCalls e1 m1 a).trans (noCalls e2 m2 a).symm, rfl, ?_⟩
  · change dataBytes e1 false (events e1 m1 a) = dataBytes e2 false (events e2 m2 a)
    rw [dataWord, dataWord, hp]
  · change dataBytes e1 true (events e1 m1 a) = dataBytes e2 true (events e2 m2 a)
    rw [dataWord, dataWord, hp]
  · change (events e1 m1 a).length = (events e2 m2 a).length
    simp only [events, List.length_map, offsets, prefixOffsets, hh]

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
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  have h₁ := (DWalk.unique hw₁ r₁.walked).2
  have h₂ := (DWalk.unique hw₂ r₂.walked).2
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, hp, _⟩ := hpub
  have hepoch := publicEpoch he₁ (m₂ := m₂) (fun q hq => hmem q hq (by simp [spec]))
  have hh : high m₁ a = high m₂ a := by unfold high; rw [hepoch]
  simp only [events, offsets, prefixOffsets, hh, List.map_map, Function.comp_def, atOffset, hb]

private def sampleArgs : Args := ⟨.minimal, 0x2000000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase words1.toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000008 then 1 else if q = 0x2100000 then 72 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 32 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.epoch)).write 1 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 32
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 32 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 32),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 32 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 32 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 32))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, by unfold Apart; decide⟩
  · refine ⟨⟨⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 32 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 8 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)


end Lantern.Proofs.ARM64.lantern_finalized_slot

namespace Lantern.ARM64.lantern_finalized_slot

abbrev machine := Lantern.Proofs.ARM64.lantern_finalized_slot.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_finalized_slot.stepBound

theorem equal : Lantern.Reference.FinalizedSlot.spec.Equal .arm64 stepBound machine := Lantern.Proofs.ARM64.lantern_finalized_slot.equal
theorem publicTrace : Lantern.Reference.FinalizedSlot.spec.PublicTrace machine := Lantern.Proofs.ARM64.lantern_finalized_slot.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.FinalizedSlot.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.ARM64.lantern_finalized_slot.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_finalized_slot.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_finalized_slot.controlTrace

end Lantern.ARM64.lantern_finalized_slot
