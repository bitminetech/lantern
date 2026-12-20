import LanternProofs.ARM64.BlockRoom.Equal

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

private def sampleArgs : Args :=
  ⟨.minimal,.altair,0x2000038,10328,0x2003000,512,0x2010000,
    fun _ => 10328,fun _ => 0,[],[],⟨0,0,0,0,0,0⟩,0,0,0,0⟩

private def sampleWords : List Nat :=
  [4368,4392,4408,6984,7000,7144,0,0,0,0,0,0,0,0,0,0,0]

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if sampleArgs.table ≤ q.toNat ∧ q.toNat < sampleArgs.table + 136 then
    let i := q.toNat - sampleArgs.table
    BitVec.ofNat 8 (sampleWords[i/8]! / 2^(8*(i%8)))
  else if sampleArgs.state ≤ q.toNat ∧ q.toNat < sampleArgs.state+10328 then
    let i := q.toNat - sampleArgs.state
    if [0,4280,4368,4392,4408,6984,7000,7144].contains (i/8*8) then
      BitVec.ofNat 8 (10328 / 2^(8*(i%8))) else 0
  else if sampleArgs.body ≤ q.toNat ∧ q.toNat < sampleArgs.body+512 then
    let i := q.toNat - sampleArgs.body
    if [0,208,224,240,256,272].contains (i/8*8) then
      BitVec.ofNat 8 (512 / 2^(8*(i%8))) else 0
  else 0

private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words (distance sampleBase (addr sampleArgs.table)) (offset sampleArgs)).toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 932 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.body)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 932
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 932 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 932),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 932 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 932 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 932))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨by unfold Fits; decide,by unfold Fits; decide,by unfold Fits; decide,rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_,?_,?_,?_⟩
    · intro i al hi
      have choices : i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24 ∨ i = 32 ∨ i = 40 ∨ i = 48 ∨ i = 56 ∨ i = 64 ∨ i = 72 ∨ i = 80 ∨ i = 88 ∨ i = 96 ∨ i = 104 ∨ i = 112 ∨ i = 120 ∨ i = 128 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
    · intro _
      refine ⟨rfl,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
      · exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩
      · intro i _ _
        exact Nat.zero_le _
      all_goals first | (intro h; exact False.elim ((by decide : sampleArgs.fork ≠ .phase0) h)) | (intro _; exact ⟨⟨by decide,by decide,rfl,by decide⟩,⟨by decide,by decide,rfl,by decide⟩,by decide,rfl,by decide⟩)
    · exact fun h => False.elim ((by decide : ¬sampleArgs.execution) h)
    · exact fun h => False.elim ((by decide : sampleArgs.fork ≠ .gloas) h)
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      exact hq
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 10328) ∨
        (0x2003000 ≤ q.toNat ∧ q.toNat < 0x2003000 + 512) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 136) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      exact False.elim hq

end Lantern.ARM64.BlockRoom
