import LanternProofs.ARM64.SidecarFulu.Trace

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


private def sampleArgs : Args := ⟨.mainnet,.fulu,0x2000038,0x2010000,0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def subBase : Lantern.Reference.Address := 0x380000
private def sampleProg : Program := .ofWords sampleBase (linked .mainnet sampleBase subBase).toList
private def subProg : Program := .ofWords subBase leafWords.toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p =>
    if 0x37b040 ≤ p.toNat ∧ p.toNat < 0x37b040 + 172 then
      some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else if 0x380000 ≤ p.toNat ∧ p.toNat < 0x380000 + 72 then
      some (some Perm.rx, subProg.code[(p - subBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.sidecar)).write 1 (addr sampleArgs.source)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 172
  calleeName := fun _ => "lantern_get_blob_parameters"
  mkEvent := mkEvent
  stackBytes := 128
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 172 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 172),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩

private theorem subLoaded : (subProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 72 at hi
  have hp : (subBase + addr i).toNat = 0x380000 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show subBase.toNat = 0x380000 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (subBase + addr i - subBase).toNat = i := by
    rw [show subBase + addr i - subBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (subBase + addr i) = some (some Perm.rx, (subProg).code[i]) := by
    simp only [sampleMem, hp, hi']
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ 0x380000+i ∧ 0x380000+i < 0x37b040+172)),
      ite_eq_left (by omega : 0x380000 ≤ 0x380000 + i ∧ 0x380000 + i < 0x380000 + 72),
      getElem!_pos (subProg).code i hi]
  change (sampleMem).read8 (subBase + addr i) = _ ∧ (sampleMem).perm (subBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (subBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x380000 + 72 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    simp only [sampleMem]
    split <;> first | (split <;> first | omega | rfl) | omega
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ machine.admissible e m a := by
  refine ⟨(sampleEnv,subBase),sampleMem.read8,sampleArgs,⟨rfl,?_⟩,?_,?_⟩
  · constructor
    · decide
    · decide
    · decide
    · unfold Fits;decide
    · unfold Fits;decide
    · unfold Fits;decide
    · unfold Apart;decide
    · unfold Apart;decide
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _;decide +kernel
    intro _ i j lt less
    have z : GetBlobParameters.blobScheduleCount sampleMem.read8 sampleArgs.source = 0 := by decide +kernel
    rw [z] at less
    omega
  · refine ⟨⟨rfl,rfl,subBase,rfl⟩,rfl,
      { loaded := (sampleLoaded)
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
      change 0x3000000 - 128 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq

      change (¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040+172)) ∧
        ¬((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038+72) ∨
          (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000+1928)) ∧
        ¬(0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000+8)
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 172 at h
      omega
    · intro q hq
      change 0x3000000 - 128 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 72) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 1928) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

  · refine ⟨rfl,by unfold CallReach;decide,rfl,subLoaded,by unfold Fits;decide,?_⟩
    intro q hq
    change 0x380000 ≤ q.toNat ∧ q.toNat < 0x380000+72 at hq
    change ¬(0x3000000 - 128 ≤ q.toNat ∧ q.toNat < 0x3000000) ∧
      ¬(0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∧
      ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 172)
    omega

end Lantern.Proofs.ARM64.SidecarFulu
