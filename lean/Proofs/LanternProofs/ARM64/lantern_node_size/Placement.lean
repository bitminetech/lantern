import LanternProofs.ARM64.lantern_node_size.Execution
namespace Lantern.Proofs.ARM64.lantern_node_size
open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Word-aligned placements that leave room for witness data below the image. -/
abbrev PlacementRange (b : Nat) : Prop :=
  0x4000 ≤ b ∧ b % 4 = 0 ∧ b + 544 ≤ 2 ^ 64

def PlacementWitness (preset : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = preset ∧ spec.entry m a ∧ machine.admissible e m a

private def sampleArgs (preset : Preset) : Args := ⟨preset, 0x2000, 0x2100⟩
private def sampleProg (b : Nat) : Program := .ofWords (addr b) words0.toList
private def sampleMem (b : Nat) : Arm64.Memory := {
  cells := fun p => if b ≤ p.toNat ∧ p.toNat < b + 544 then
    some (some Perm.rx, (sampleProg b).code[(p - addr b).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv (preset : Preset) (b : Nat) : Env := {
  state := {
    pc := addr b
    sp := 0x3000
    regs := (RegFile.empty.write 0 (addr (sampleArgs preset).room)).write 1
      (addr (sampleArgs preset).size)
    mem := sampleMem b
    status := .Running
  }
  prog := sampleProg b
  base := addr b
  textBytes := 544
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded {b : Nat} (h : PlacementRange b) :
    (sampleProg b).CodeLoaded (sampleMem b) := by
  have hb : (addr b).toNat = b := addr_exact (by have := h.2.2; omega)
  have hf := h.2.2
  unfold Program.CodeLoaded
  refine ⟨?_, ?_, ?_⟩
  · change (addr b).toNat % 4 = 0
    rw [hb]
    exact h.2.1
  · change (addr b).toNat + 544 ≤ 2 ^ 64
    rwa [hb]
  · intro i hi
    change i < 544 at hi
    have hp : (addr b + addr i).toNat = b + i := by
      rw [BitVec.toNat_add, hb, addr_exact (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hi' : (addr b + addr i - addr b).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, addr_exact (by omega)]
    have hc : (sampleMem b).cells (addr b + addr i) =
        some (some Perm.rx, (sampleProg b).code[i]) := by
      simp only [sampleMem, hp, hi']
      rw [ite_eq_left (by omega : b ≤ b + i ∧ b + i < b + 544),
        getElem!_pos (sampleProg b).code i hi]
    change (sampleMem b).read8 (addr b + addr i) = _ ∧
      (sampleMem b).perm (addr b + addr i) = some Perm.rx ∧
      (sampleMem b).isLazyFree (addr b + addr i) = false
    simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm {b : Nat} (h : PlacementRange b) (q : Lantern.Reference.Address)
    (hq : q.toNat < 0x4000) :
    (sampleMem b).canRead q 1 = true ∧ (sampleMem b).canWrite q 1 = true := by
  have hc : (sampleMem b).cells q = some (some Perm.rw, 0#8) := by
    change (if b ≤ q.toNat ∧ q.toNat < b + 544 then _ else _) = _
    have := h.1
    rw [ite_eq_right (by omega : ¬(b ≤ q.toNat ∧ q.toNat < b + 544))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

/-- A state with the image placed at the supplied linked address is admitted for either preset. -/
theorem nonVacuityAt (preset : Preset) (b : Nat) (h : PlacementRange b) :
    PlacementWitness preset b := by
  have hb : (addr b).toNat = b := addr_exact (by have := h.2.2; omega)
  refine ⟨sampleEnv preset b, (sampleMem b).read8, sampleArgs preset, hb, rfl, ?_, ?_⟩
  · change entry (sampleMem b).read8 (sampleArgs preset)
    change 0x2000 % 8 = 0 ∧ Fits 0x2000 152 ∧ 0x2100 % 8 = 0 ∧ Fits 0x2100 8 ∧ Apart 0x2000 152 0x2100 8
    unfold Fits Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩,
      { loaded := sampleLoaded h
        placed := ?_
        running := rfl
        pc := by change addr b = addr b + 0; simp
        memory := fun _ => rfl
        argCount := by change 2 ≤ 8; decide
        argRegs := ?_
        argFit := ?_
        spAligned := by change 0x3000 % 16 = 0; decide
        stackBytes := rfl
        stackRoom := by change 0 ≤ 0x3000; decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · cases preset
      · exact ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
      · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · change (addr b).toNat + 544 ≤ 2 ^ 64
      rw [hb]
      exact h.2.2
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro n hn
      simp only [argsList, sampleArgs, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> decide
    · intro q hq
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq hi
      change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2100 + 8 at hq
      change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 544 at hi
      rw [hb] at hi
      have := h.1
      omega
    · intro q hq
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at hq
      omega
    · intro q hq
      change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2000 + 152 at hq
      exact (samplePerm h q (by omega)).1
    · intro q hq
      change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2100 + 8 at hq
      exact samplePerm h q (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := nonVacuityAt .minimal 0x4000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.ARM64.lantern_node_size
