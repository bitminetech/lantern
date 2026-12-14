import LanternProofs.ARM64.lantern_node_store_slot.Model

namespace Lantern.Proofs.ARM64.lantern_node_store_slot

open Arm64 Lantern.Models.ARM64.lantern_node_store_slot
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

abbrev PlacementRange (base : Lantern.Reference.Address) : Prop :=
  0x4000 ≤ base.toNat ∧ base.toNat + 92 ≤ 2 ^ 64 ∧ base.toNat % 4 = 0

abbrev PlacementWitness (base resume : Lantern.Reference.Address) : Prop :=
  ∃ e m a, NodeStoreSlot.spec.entry m a ∧ machine.admissible e m a ∧
    e.base = base ∧ e.state.readReg64 (.gpr 30) = resume

private def witnessArgs : Args := ⟨0x1000, 0x2000⟩

private def witnessProg (base : Lantern.Reference.Address) : Program :=
  .ofWords base words0.toList

private def witnessMem (base : Lantern.Reference.Address) : Arm64.Memory :=
  { cells := fun p =>
      if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 92 then
        some (some Perm.rx, (witnessProg base).code[(p - base).toNat]!)
      else some (some Perm.rw, 0#8) }

private def witnessEnv (base resume : Lantern.Reference.Address) : Env := {
  state := {
    pc := base
    sp := 0x3000
    regs := ((RegFile.empty.write 0 (addr witnessArgs.timeView)).write 1 (addr witnessArgs.out)).write 30 resume
    mem := witnessMem base
    status := .Running
  }
  prog := witnessProg base
  base := base
  textBytes := 92
  calleeName := fun _ => ""
  mkEvent := lantern_app_store_slot.event
  stackBytes := 0
  entryOffset := 0
}

private theorem witnessLoaded {base : Lantern.Reference.Address} (h : PlacementRange base) :
    (witnessProg base).CodeLoaded (witnessMem base) := by
  unfold Program.CodeLoaded
  refine ⟨h.2.2, ?_, ?_⟩
  · change base.toNat + 92 ≤ 2 ^ 64
    exact h.2.1
  intro i hi
  have hi' : i < 92 := hi
  have hfit := h.2.1
  have hp : (base + addr i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have delta : (base + addr i - base).toNat = i := by
    rw [show base + addr i - base = addr i by rw [BitVec.add_comm base, BitVec.add_sub_cancel]]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (witnessMem base).cells (base + addr i) = some (some Perm.rx, (witnessProg base).code[i]) := by
    simp only [witnessMem, hp, delta]
    rw [ite_eq_left (by omega : base.toNat ≤ base.toNat + i ∧ base.toNat + i < base.toNat + 92),
      getElem!_pos (witnessProg base).code i hi]
    rfl
  change (witnessMem base).read8 (base + addr i) = (witnessProg base).code[i] ∧
    (witnessMem base).perm (base + addr i) = some Perm.rx ∧
    (witnessMem base).isLazyFree (base + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem witnessPerm {base q : Lantern.Reference.Address} (hq : q.toNat < base.toNat) :
    (witnessMem base).canRead q 1 = true ∧ (witnessMem base).canWrite q 1 = true := by
  have hc : (witnessMem base).cells q = some (some Perm.rw, 0#8) := by
    change (if base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 92 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 92))]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc, Perm.rw, Perm.rwx]

theorem nonVacuityAt (base resume : Lantern.Reference.Address) (h : PlacementRange base) :
    PlacementWitness base resume := by
  refine ⟨witnessEnv base resume, (witnessMem base).read8, witnessArgs, ?_, ?_, rfl, ?_⟩
  · change Entry (witnessMem base).read8 witnessArgs
    exact ⟨by decide, by decide, by unfold Fits viewBytes durationOffset storeViewOffset; decide,
      by unfold Fits; decide, by unfold Apart viewBytes durationOffset storeViewOffset; decide⟩
  · apply (admitted_iff _ _ _).mpr
    refine ⟨⟨rfl, rfl, sameProgram (witnessEnv base resume), rfl⟩,
      { loaded := witnessLoaded h
        placed := h.2.1
        running := rfl
        pc := by change base = base + 0; simp
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by change 0x3000 % 16 = 0; decide
        stackBytes := rfl
        stackRoom := by change 0 ≤ 0x3000; decide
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
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq code
      change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2000 + 8 at hq
      change base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 92 at code
      have := h.1
      omega
    · intro q hq
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq
      have := h.1
      rcases hq with hq | hq
      · change 0x1000 ≤ q.toNat ∧ q.toNat < 0x1000 + 16 at hq
        exact (witnessPerm (by omega)).1
      · change 0x1000 + 408 ≤ q.toNat ∧ q.toNat < 0x1000 + 408 + 8 at hq
        exact (witnessPerm (by omega)).1
    · intro q hq
      change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2000 + 8 at hq
      have := h.1
      exact witnessPerm (by omega)
  · rfl

end Lantern.Proofs.ARM64.lantern_node_store_slot

namespace Lantern.ARM64.lantern_node_store_slot

abbrev nodeMachine := Lantern.Proofs.ARM64.lantern_node_store_slot.machine

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeStoreSlot.spec.entry m a ∧ nodeMachine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, _, _⟩ :=
    Lantern.Proofs.ARM64.lantern_node_store_slot.nonVacuityAt 0x45aaa0 0x45a998 (by decide)
  exact ⟨e, m, a, h, ha⟩

end Lantern.ARM64.lantern_node_store_slot
