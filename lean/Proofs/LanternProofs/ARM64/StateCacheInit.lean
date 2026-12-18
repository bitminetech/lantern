import LanternProofs.ARM64.StateCacheInit.Equal
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private def sampleArgs : Args := ⟨.minimal,.phase0,0x2000038,0x2100000,0,0x2010000,8⟩
private def sampleWords : List Nat :=
  SrLayout.header sampleArgs.rows :: 0 :: 0 :: sampleArgs.rows.flatMap fun z =>
    [z.bias,z.shift,z.fixed,z.width,z.prior,z.limit]

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = sampleArgs.cache then 8 else if q.toNat < sampleArgs.table then 0 else
    let i := q.toNat - sampleArgs.table
    BitVec.ofNat 8 (sampleWords[i/8]! / 2^(8*(i%8)))

private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase
  (words (distance sampleBase (addr sampleArgs.table)) (distance (sampleBase+56) (addr sampleArgs.table)) ((addr sampleArgs.table).truncate 12)).toList
private def innerBase : Lantern.Reference.Address := 0x37af20
private def innerProg : Program := .ofWords innerBase SrLayout.words.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 104 then
    some (some Perm.rx, sampleProg.code[(p-sampleBase).toNat]!)
    else if innerBase.toNat ≤ p.toNat ∧ p.toNat < innerBase.toNat + 240 then
      some (some Perm.rx,innerProg.code[(p-innerBase).toNat]!)
    else some (some Perm.rw,sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.validators)).write 1 (addr sampleArgs.cache)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 104
  calleeName := fun _ => "lantern_sr_layout"
  mkEvent := event
  stackBytes := 48
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 104 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 104),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem innerLoaded : (innerProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 240 at hi
  have hp : (innerBase + addr i).toNat = 0x37af20 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show innerBase.toNat = 0x37af20 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (innerBase + addr i - innerBase).toNat = i := by
    rw [show innerBase + addr i - innerBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (innerBase + addr i) = some (some Perm.rx, (innerProg).code[i]) := by
    simp only [sampleMem, hp, show innerBase.toNat = 0x37af20 from rfl,show sampleBase.toNat = 0x37b040 from rfl,hi']
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ 0x37af20 + i ∧ 0x37af20 + i < 0x37b040 + 104))]
    rw [ite_eq_left (by omega : 0x37af20 ≤ 0x37af20 + i ∧ 0x37af20 + i < 0x37af20 + 240),
      getElem!_pos (innerProg).code i hi]
  change (sampleMem).read8 (innerBase + addr i) = _ ∧ (sampleMem).perm (innerBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (innerBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 104 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104))]
    change (if 0x37af20 ≤ q.toNat ∧ q.toNat < 0x37af20 + 240 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37af20 ≤ q.toNat ∧ q.toNat < 0x37af20 + 240))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    refine ⟨?_,by decide,by unfold Fits;decide,⟨by decide,by decide +kernel⟩,
      by unfold Apart;decide,by unfold Apart;decide⟩
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have tgt : target sampleEnv = innerBase := by
      change (0x37b040#64 - 288) = 0x37af20#64;decide
    have loaded : (subprog sampleEnv).CodeLoaded sampleMem := by
      unfold subprog;rw [tgt];exact innerLoaded
    refine ⟨⟨rfl,rfl,rfl,rfl,by decide,by decide,by decide,rfl,loaded,?_⟩,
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
    · intro q h
      unfold subimage at h;rw [tgt] at h
      change 0x37af20 ≤ q.toNat ∧ q.toNat < 0x37af20 + 240 at h
      constructor
      · intro hs
        change 0x3000000 - 48 ≤ q.toNat ∧ q.toNat < 0x3000000 at hs
        omega
      · intro hw
        change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hw
        omega
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 48 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      change ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104) ∧
        ¬(((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 792)) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000+8)) ∧
        ¬(0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8)
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104 at h
      omega
    · intro q hq
      change 0x3000000 - 48 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change ((0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 792)) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000+8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.StateCacheInit
