import LanternProofs.ARM64.lantern_node_fork.Model

namespace Lantern.Proofs.ARM64.lantern_node_fork

open Arm64 Lantern.Models
open Lantern.Reference Lantern.Reference.NodeFork
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

abbrev PlacementRange (base : Lantern.Reference.Address) : Prop :=
  0x4000 ≤ base.toNat ∧ base.toNat + 52 ≤ 2 ^ 64 ∧ base.toNat % 4 = 0

abbrev PlacementWitness (p : Preset) (base resume : Lantern.Reference.Address) : Prop :=
  ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧
    a.preset = p ∧ e.base = base ∧ e.state.readReg64 (.gpr 30) = resume

private def witnessArgs (p : Preset) : Args := ⟨p, 0x1000, 0x2000, 0x3000⟩

private def witnessProg (p : Preset) (base : Lantern.Reference.Address) : Program :=
  .ofWords base (presetWords p).toList

private def witnessMem (preset : Preset) (base : Lantern.Reference.Address) : Arm64.Memory :=
  { cells := fun p =>
      if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 52 then
        some (some Perm.rx, (witnessProg preset base).code[(p - base).toNat]!)
      else some (some Perm.rw, 0#8) }

private def witnessEnv (p : Preset) (base resume : Lantern.Reference.Address) : Env := {
  state := {
    pc := base
    sp := 0x3000
    regs := (((RegFile.empty.write 0 0x1000).write 1 0x2000).write 2 0x3000).write 30 resume
    mem := witnessMem p base
    status := .Running
  }
  prog := witnessProg p base
  base := base
  textBytes := 52
  calleeName := fun _ => ""
  mkEvent := lantern_app_fork.mkEv
  stackBytes := 0
  entryOffset := 0
}

private theorem codeLength (p : Preset) (base : Lantern.Reference.Address) :
    (witnessProg p base).code.length = 52 := by
  change (Program.ofWords base (presetWords p).toList).code.length = 52
  rw [ofWords_code_length]
  cases p <;> decide

private theorem witnessLoaded (p : Preset) {base : Lantern.Reference.Address} (h : PlacementRange base) :
    (witnessProg p base).CodeLoaded (witnessMem p base) := by
  unfold Program.CodeLoaded
  refine ⟨h.2.2, ?_, ?_⟩
  · rw [codeLength]
    exact h.2.1
  intro i hi
  have hi' : i < 52 := by simpa only [codeLength] using hi
  have hfit := h.2.1
  have hp : (base + addr i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have delta : (base + addr i - base).toNat = i := by
    rw [show base + addr i - base = addr i by rw [BitVec.add_comm base, BitVec.add_sub_cancel]]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (witnessMem p base).cells (base + addr i) = some (some Perm.rx, (witnessProg p base).code[i]) := by
    simp only [witnessMem, hp, delta]
    rw [ite_eq_left (by omega : base.toNat ≤ base.toNat + i ∧ base.toNat + i < base.toNat + 52),
      getElem!_pos (witnessProg p base).code i hi]
  change (witnessMem p base).read8 (base + addr i) = (witnessProg p base).code[i] ∧
    (witnessMem p base).perm (base + addr i) = some Perm.rx ∧
    (witnessMem p base).isLazyFree (base + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem witnessPerm (p : Preset) {base q : Lantern.Reference.Address} (hq : q.toNat < base.toNat) :
    (witnessMem p base).canRead q 1 = true ∧ (witnessMem p base).canWrite q 1 = true := by
  have hc : (witnessMem p base).cells q = some (some Perm.rw, 0#8) := by
    change (if base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 52 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 52))]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc, Perm.rw, Perm.rwx]

theorem nonVacuityAt (p : Preset) (base resume : Lantern.Reference.Address) (h : PlacementRange base) :
    PlacementWitness p base resume := by
  refine ⟨witnessEnv p base resume, (witnessMem p base).read8, witnessArgs p, ?_, ?_, rfl, rfl, ?_⟩
  · change Entry (witnessMem p base).read8 (witnessArgs p)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [witnessArgs, Fits, AppFork.scheduleBytes, Apart]
  · apply (admitted_iff _ _ _).mpr
    refine ⟨⟨?_, ?_, rfl, rfl⟩,
      { loaded := witnessLoaded p h
        placed := h.2.1
        running := rfl
        pc := by change base = base + 0; simp
        memory := fun _ => rfl
        argCount := by change 3 ≤ 8; decide
        argRegs := ?_
        argFit := by change ∀ n ∈ [0x1000, 0x2000, 0x3000], n < 2 ^ 64; decide
        spAligned := by change 0x3000 % 16 = 0; decide
        stackBytes := rfl
        stackRoom := by change 0 ≤ 0x3000; decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · change witnessProg p base = Program.ofWords base (lantern_app_fork.presetWords p).toList
      unfold witnessProg
      rw [sameWords]
    · change 52 = 4 * (lantern_app_fork.presetWords p).size
      rw [lantern_app_fork.presetWords_size]
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq code
      change 0x3000 ≤ q.toNat ∧ q.toNat < 0x3000 + 8 at hq
      change base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 52 at code
      have := h.1
      omega
    · intro q hq
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq
      have := h.1
      rcases hq with hq | hq
      · change 0x1000 ≤ q.toNat ∧ q.toNat < 0x1000 + 8 at hq
        exact (witnessPerm p (by omega)).1
      · change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2000 + 120 at hq
        exact (witnessPerm p (by omega)).1
    · intro q hq
      change 0x3000 ≤ q.toNat ∧ q.toNat < 0x3000 + 8 at hq
      have := h.1
      exact witnessPerm p (by omega)
  · rfl

end Lantern.Proofs.ARM64.lantern_node_fork
