import LanternProofs.ARM64.SeenIndex.Agreement

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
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


private def sampleArgs : Args := ⟨.minimal, 0x2100000, 152⟩
private def sampleBase : Lantern.Reference.Address := 0x458380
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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 144 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := RegFile.empty.write 0 (addr sampleArgs.seen)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 144
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 144 at hi
  have hp : (sampleBase + addr i).toNat = 0x458380 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x458380 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x458380 from rfl, hi']
    rw [ite_eq_left (by omega : 0x458380 ≤ 0x458380 + i ∧ 0x458380 + i < 0x458380 + 144),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x458380 + 144 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x458380 ≤ q.toNat ∧ q.toNat < 0x458380 + 144 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x458380 ≤ q.toNat ∧ q.toNat < 0x458380 + 144))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    · constructor
      all_goals try unfold Fits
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
      | 0 => rfl
      | _ + 1 => change _ < 1 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega

    · intro q hq himg
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100098) at hq
      change (0x458380 ≤ q.toNat ∧ q.toNat < 0x458380 + 144) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100098) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100098) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.SeenIndex
