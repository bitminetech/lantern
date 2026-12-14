import LanternProofs.ARM64.lantern_seen_floors.Replay

noncomputable section

namespace Lantern.Proofs.ARM64.lantern_seen_floors

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_floors
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
private def sampleArgs : Args := ⟨.mainnet,0x2000000, 0x2200000⟩
private def sampleBase : Lantern.Reference.Address := 0x438910
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 148 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.timeView)).write 1 (addr sampleArgs.out)).write 30 0x440284
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 148
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 148 at hi
  have hp : (sampleBase + addr i).toNat = 0x438910 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x438910 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x438910 from rfl, hi']
    rw [ite_eq_left (by omega : 0x438910 ≤ 0x438910 + i ∧ 0x438910 + i < 0x438910 + 148),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x438910 + 148 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, 0#8) := by
    change (if 0x438910 ≤ q.toNat ∧ q.toNat < 0x438910 + 148 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x438910 ≤ q.toNat ∧ q.toNat < 0x438910 + 148))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    exact ⟨by decide, by decide, by unfold Fits viewBytes durationOffset storeViewOffset; decide,
      by unfold Fits; decide, by unfold Apart viewBytes durationOffset storeViewOffset; decide⟩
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 24 at hq
      change 0x438910 ≤ q.toNat ∧ q.toNat < 0x438910 + 148 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      rcases hq with hq | hq | hq
      · change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 16 at hq
        exact (samplePerm q (by omega)).1
      · change 0x2000000 + 408 ≤ q.toNat ∧ q.toNat < 0x2000000 + 408 + 8 at hq
        exact (samplePerm q (by omega)).1
      · change 0x2000000 + 56 ≤ q.toNat ∧ q.toNat < 0x2000000 + 56 + 8 at hq
        exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 24 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_seen_floors
