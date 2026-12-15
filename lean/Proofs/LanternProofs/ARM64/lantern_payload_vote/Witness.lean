import LanternProofs.ARM64.lantern_payload_vote.Replay

noncomputable section

namespace Lantern.Proofs.ARM64.lantern_payload_vote

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_payload_vote
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private def sampleArgs : Args := ⟨.mainnet,0x2000000, 0x2200000⟩
private def sampleBase : Lantern.Reference.Address := 0x53c7d0
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleByte (n : Nat) : BitVec 8 :=
  (#[0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xff, 0x0, 0xff, 0x0, 0xff, 0x0, 0xff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : Array (BitVec 8))[n]?.getD 0

private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 1044 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleByte (p.toNat - 0x2000000))
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)).write 30 0x53ccf0
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 1044
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 1044 at hi
  have hp : (sampleBase + addr i).toNat = 0x53c7d0 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x53c7d0 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x53c7d0 from rfl, hi']
    rw [ite_eq_left (by omega : 0x53c7d0 ≤ 0x53c7d0 + i ∧ 0x53c7d0 + i < 0x53c7d0 + 1044),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x53c7d0 + 1044 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, sampleByte (q.toNat - 0x2000000)) := by
    change (if 0x53c7d0 ≤ q.toNat ∧ q.toNat < 0x53c7d0 + 1044 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x53c7d0 ≤ q.toNat ∧ q.toNat < 0x53c7d0 + 1044))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ h l => False.elim (Nat.not_lt_of_ge (show 512 ≤ _ from h) l)⟩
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
      change 0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8 at hq
      change 0x53c7d0 ≤ q.toNat ∧ q.toNat < 0x53c7d0 + 1044 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 184 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.Proofs.ARM64.lantern_payload_vote
