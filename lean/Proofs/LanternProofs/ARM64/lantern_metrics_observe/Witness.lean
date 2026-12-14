import LanternProofs.ARM64.lantern_metrics_observe.Execution
import LanternProofs.MetricsObserve.WitnessBytes

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.MetricsObserve.WitnessBytes

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def wArgs : Args := ⟨.mainnet, 0x2000000, 0x2000080, 0x2000080, ARM64Descriptor, ARM64Limits, .default⟩
private def wBase : BitVec 64 := addr ARM64Entry
private def wRel : Relocated := ⟨0xf0ffefe9, 0x91360129, 0xf0ffefec, 0x9137418c⟩
private def wProg : Program := .ofWords wBase ARM64Code

private def wMem : Arm64.Memory := {
  cells := fun p =>
    if ARM64Entry ≤ p.toNat ∧ p.toNat < ARM64Entry + 116 then
      some (some Perm.rx, wProg.code[(p - wBase).toNat]!)
    else if ARM64Descriptor ≤ p.toNat ∧ p.toNat < ARM64Descriptor + 912 then
      some (some Perm.ro, tables[p.toNat - ARM64Descriptor]!.toBitVec)
    else if 0x2000000 ≤ p.toNat ∧ p.toNat < 0x2000070 then
      some (some Perm.rw, 0#8)
    else some (some Perm.ro, 0#8)
}

private def wEnv : Env := {
  state := {
    pc := wBase
    sp := 0x3000000
    regs :=
      let r := (RegFile.empty.write 0 (addr wArgs.histogram)).write 1 (addr wArgs.selector)
      (r.write 2 (addr wArgs.value)).write 30 (addr ARM64Return)
    mem := wMem
    status := .Running
  }
  prog := wProg
  base := wBase
  textBytes := 116
  calleeName := fun _ => ""
  mkEvent := fun i s => ⟨s.pc, s.sp, dataAccesses i s, none⟩
  stackBytes := 0
  entryOffset := 0
}

private theorem wLoaded : wProg.CodeLoaded wMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 116 at hi
  have hentry : ARM64Entry = 0x472e20 := rfl
  have hp : (wBase + addr i).toNat = ARM64Entry + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wBase.toNat = ARM64Entry from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (wBase + addr i - wBase).toNat = i := by
    rw [show wBase + addr i - wBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : wMem.cells (wBase + addr i) = some (some Perm.rx, wProg.code[i]) := by
    simp only [wMem, hp, hi']
    rw [ite_eq_left (by omega : ARM64Entry ≤ ARM64Entry + i ∧ ARM64Entry + i < ARM64Entry + 116),
      getElem!_pos wProg.code i hi]
  change wMem.read8 (wBase + addr i) = _ ∧ wMem.perm (wBase + addr i) = some Perm.rx ∧
    wMem.isLazyFree (wBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem wPermTable (q : Lantern.Reference.Address) (hq : ARM64Descriptor ≤ q.toNat ∧ q.toNat < ARM64Descriptor + 912) :
    wMem.canRead q 1 = true ∧ wMem.canWrite q 1 = false := by
  have he : ARM64Entry = 0x472e20 := rfl
  have hd : ARM64Descriptor = 0x271d80 := rfl
  have hc : wMem.cells q = some (some Perm.ro, tables[q.toNat - ARM64Descriptor]!.toBitVec) := by
    simp only [wMem, hq.1, hq.2, true_and, ite_true, ite_eq_right (by omega : ¬(ARM64Entry ≤ q.toNat ∧ q.toNat < ARM64Entry + 116))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

private theorem wPermData (q : Lantern.Reference.Address) (hq : 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000070) :
    wMem.canRead q 1 = true ∧ wMem.canWrite q 1 = true := by
  have he : ARM64Entry = 0x472e20 := rfl
  have hd : ARM64Descriptor = 0x271d80 := rfl
  have hc : wMem.cells q = some (some Perm.rw, 0#8) := by
    simp only [wMem, hq.1, hq.2, true_and, ite_true, ite_eq_right (by omega : ¬(ARM64Entry ≤ q.toNat ∧ q.toNat < ARM64Entry + 116)),
      ite_eq_right (by omega : ¬(ARM64Descriptor ≤ q.toNat ∧ q.toNat < ARM64Descriptor + 912))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

private theorem wPermInput (q : Lantern.Reference.Address) (hq : 0x2000080 ≤ q.toNat ∧ q.toNat < 0x2000088) :
    wMem.canRead q 1 = true := by
  have he : ARM64Entry = 0x472e20 := rfl
  have hd : ARM64Descriptor = 0x271d80 := rfl
  have hc : wMem.cells q = some (some Perm.ro, 0#8) := by
    simp only [wMem, ite_eq_right (by omega : ¬(ARM64Entry ≤ q.toNat ∧ q.toNat < ARM64Entry + 116)),
      ite_eq_right (by omega : ¬(ARM64Descriptor ≤ q.toNat ∧ q.toNat < ARM64Descriptor + 912)),
      ite_eq_right (by omega : ¬(0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000070))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  rfl

private theorem wMatch : Match wEnv wArgs wRel := by
  refine ⟨⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro q hq
  change wMem.canWrite q 1 = false
  apply (wPermTable q ?_).2
  have hl : ARM64Limits = ARM64Descriptor + 80 := rfl
  change Within ARM64Descriptor 80 q ∨ Within ARM64Limits 832 q at hq
  unfold Within at hq
  rcases hq with h | h <;> omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ?_⟩
  · change Entry wMem.read8 wArgs
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide,
      by unfold Apart; decide, by unfold Apart; decide, by decide, ?_⟩
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro i hi
    have finite : ∀ j : Fin 11,
        u64At wMem.read8 (limit wArgs j.val) = BoundSet.default.limits[j.val]'(by exact j.isLt) := by decide
    exact finite ⟨i, hi⟩
  · refine ⟨⟨wRel, wMatch⟩,
      { loaded := wLoaded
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
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000070 at hq
      change 0x472e20 ≤ q.toNat ∧ q.toNat < 0x472e20 + 116 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change wMem.canRead q 1 = true
      unfold readable writable at hq
      rcases hq with h | h | h | h | h
      · exact (wPermData q h).1
      · exact wPermInput q h
      · exact wPermInput q h
      · change Within ARM64Descriptor 80 q at h
        exact (wPermTable q ⟨h.1, by have ht := h.2; change q.toNat < ARM64Descriptor + 80 at ht; omega⟩).1
      · change Within ARM64Limits 832 q at h
        have hl : ARM64Limits = ARM64Descriptor + 80 := rfl
        apply (wPermTable q ?_).1
        unfold Within at h
        omega
    · intro q hq
      exact wPermData q hq

end Lantern.Proofs.ARM64.lantern_metrics_observe
