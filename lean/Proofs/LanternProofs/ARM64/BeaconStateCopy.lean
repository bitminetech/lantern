import LanternProofs.ARM64.BeaconStateCopy.Equal

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference.StateCopySize (rows addrNat)
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

private def sampleArgs : Args :=
  ⟨⟨.minimal,.phase0,0x2000038,7144,0x2003000,0x2100000,0x2010000,
    (rows .minimal .phase0).map fun r => ⟨r,7144,0,[],0⟩⟩,8192⟩

private def sampleWords : List Nat :=
  sampleArgs.fixed :: (sampleArgs.parts.flatMap fun z =>
    [z.row.field,z.row.stride,z.row.room,z.row.width,z.row.minimum,z.row.limit]) ++ [0]

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if sampleArgs.table ≤ q.toNat ∧ q.toNat < sampleArgs.table + 304 then
    let i := q.toNat - sampleArgs.table
    BitVec.ofNat 8 (sampleWords[i/8]! / 2^(8*(i%8)))
  else if sampleArgs.state ≤ q.toNat ∧ q.toNat < sampleArgs.state+7144 then
    let i := q.toNat - sampleArgs.state
    if [0,4280,4368,4392,4408,6984,7000].contains (i/8*8) then
      BitVec.ofNat 8 (7144 / 2^(8*(i%8))) else 0
  else if q.toNat = 0x2100000 + 1 then 32 else 0

private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words (distance sampleBase (addr sampleArgs.table)) (offset sampleArgs)).toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 404 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.room)).write 2 (addr sampleArgs.size)).write 3 0
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 404
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 404 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 404),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 404 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 404 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 404))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨?_,by decide,rfl,by unfold Fits;decide,by unfold Apart;decide,by unfold Apart;decide,by unfold Apart;decide⟩
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | rfl | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨by decide,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,True.intro⟩,fun _ => rfl,fun _ _ => by decide,by decide⟩,
      by decide,rfl⟩⟩⟩⟩⟩⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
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
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change (0x2100000 + 8 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 + (8192 - 8)) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 404 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change ((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 7144) ∨
        (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000 + 80) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 304)) ∨
      (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2100000 + 8 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 + (8192 - 8)) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.BeaconStateCopy
