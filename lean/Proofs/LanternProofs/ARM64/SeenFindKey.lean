import LanternProofs.ARM64.SeenFindKey.Agreement

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


private theorem vacant (m : Lantern.Reference.Memory) (a : Args)
    (geom : SeenKeyRoom.SeenGeometry m a.seen a.extent)
    (hk : Fits a.key 32) (al : a.key % 8 = 0) (out : Fits a.out 8 ∧ a.out % 8 = 0 ∧
      Apart a.out 8 a.seen a.extent ∧ Apart a.out 8 a.key 32)
    (hc : count m a = 0) (hs : slots m a = 2)
    (z0 : u32At m (table m a + 0*4) = 0) (z1 : u32At m (table m a + 1*4) = 0) :
    Entry .find m a := by
  have empty (h) : pos m a h = 0 := by
    have b : (slot m a h).toNat ≤ 1 := by
      rw [slot,BitVec.toNat_and,mask,hs]
      exact Nat.and_le_right
    have b' : (slot m a h).toNat = 0 ∨ (slot m a h).toNat = 1 := by omega
    unfold pos cell
    rcases b' with eq|eq
    · rw [eq];exact z0
    · rw [eq];exact z1
  refine ⟨geom,hk,al,fun _ => out,by simp,by omega,?_,?_,?_⟩
  · intro h;rw [empty];exact Nat.zero_le _
  · intro h;exact ⟨0,h,.zero h,empty h,by omega⟩
  · intro i hi;omega

private def sampleArgs : Args := ⟨.minimal, 0x2100000, 152, 0x2200000, 0x2300000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2100000 then 152 else
  if p.toNat = 0x2100008 then 120 else
  if p.toNat = 0x2100018 then 152 else
  if p.toNat = 0x2100028 then 152 else
  if p.toNat = 0x2100038 then 152 else
  if p.toNat = 0x2100050 then 112 else
  if p.toNat = 0x2100058 then 2 else
  if p.toNat = 0x2100060 then 152 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 180 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.seen)).write 1 (addr sampleArgs.key)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 180
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 180 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 180),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 180 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry .find (sampleMem).read8 sampleArgs
    apply vacant
    · constructor
      all_goals try unfold Fits
      all_goals decide +kernel
    all_goals try unfold Fits
    all_goals try unfold Apart
    all_goals decide +kernel
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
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

    · intro q hq himg
      change (0x2300000 ≤ q.toNat ∧ q.toNat < 0x2300008) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 180) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100098) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200020) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2300000 ≤ q.toNat ∧ q.toNat < 0x2300008) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.SeenFindKey
