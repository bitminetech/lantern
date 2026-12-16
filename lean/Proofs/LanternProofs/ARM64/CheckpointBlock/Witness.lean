import LanternProofs.ARM64.CheckpointBlock.Equal


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

private def sampleArgs : Args := ⟨.minimal, .gloas, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 2552, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x536840
private def leafBase : Lantern.Reference.Address := 0x5367f0
private def leafProg : Program := .ofWords leafBase (Lantern.ARM64.Ancestor.words .minimalG).toList
private def sampleProg : Program := .ofWords sampleBase (linked true sampleBase leafBase).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2010008 then 2 else
  if p.toNat = 0x2000038 then 248 else
  if p.toNat = 0x2000039 then 9 else
  if p.toNat = 0x2000140 then 176 else
  if p.toNat = 0x2000141 then 8 else
  if p.toNat = 0x2000148 then 1 else
  if p.toNat = 0x2000150 then 248 else
  if p.toNat = 0x2000151 then 9 else
  if 0x2000938 ≤ p.toNat ∧ p.toNat < 0x2000940 then 255 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 56 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else if leafBase.toNat ≤ p.toNat ∧ p.toNat < leafBase.toNat + 80 then
      some (some Perm.rx, leafProg.code[(p - leafBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.node)).write 2 (addr sampleArgs.slot)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 56
  calleeName := fun _ => "lantern_ancestor"
  mkEvent := event
  stackBytes := 32
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 56 at hi
  have hp : (sampleBase + addr i).toNat = 0x536840 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x536840 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x536840 from rfl, hi']
    rw [ite_eq_left (by omega : 0x536840 ≤ 0x536840 + i ∧ 0x536840 + i < 0x536840 + 56),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem leafLoaded : (leafProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 80 at hi
  have hp : (leafBase + addr i).toNat = 0x5367f0 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show leafBase.toNat = 0x5367f0 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (leafBase + addr i - leafBase).toNat = i := by
    rw [show leafBase + addr i - leafBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (leafBase + addr i) = some (some Perm.rx, (leafProg).code[i]) := by
    simp only [sampleMem, hp, show leafBase.toNat = 0x5367f0 from rfl, show sampleBase.toNat = 0x536840 from rfl, hi']
    rw [ite_eq_right (by omega : ¬(0x536840 ≤ 0x5367f0+i ∧ 0x5367f0+i < 0x536840+56)),
      ite_eq_left (by omega : 0x5367f0 ≤ 0x5367f0 + i ∧ 0x5367f0 + i < 0x5367f0 + 80),
      getElem!_pos (leafProg).code i hi]
  change (sampleMem).read8 (leafBase + addr i) = _ ∧ (sampleMem).perm (leafBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (leafBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x536840 + 56 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x536840 ≤ q.toNat ∧ q.toNat < 0x536840 + 56 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x536840 ≤ q.toNat ∧ q.toNat < 0x536840 + 56))]
    change (if 0x5367f0 ≤ q.toNat ∧ q.toNat < 0x5367f0+80 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x5367f0 ≤ q.toNat ∧ q.toNat < 0x5367f0+80))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨⟨sampleEnv,leafBase⟩, (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨?_,by decide +kernel⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  · have layout : Layout true sampleEnv sampleArgs leafBase := by
      refine ⟨rfl,rfl,rfl,rfl,rfl,by unfold CallReach callImm;decide,rfl,leafLoaded,by unfold Fits;decide,?_⟩
      intro q hq
      change 0x5367f0 ≤ q.toNat ∧ q.toNat < 0x5367f0+80 at hq
      change ¬(0x3000000-32 ≤ q.toNat ∧ q.toNat < 0x3000000) ∧
        ¬(0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000+16) ∧
        ¬(0x536840 ≤ q.toNat ∧ q.toNat < 0x536840+56)
      omega
    refine ⟨true,layout,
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 32 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      change ¬(0x536840 ≤ q.toNat ∧ q.toNat < 0x536840+56) ∧
        ¬((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
          (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) ∨
          (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8)) ∧
        ¬(0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000+16)
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      change 0x536840 ≤ q.toNat ∧ q.toNat < 0x536840 + 56 at h
      omega
    · intro q hq
      change 0x3000000 - 32 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.CheckpointBlock
