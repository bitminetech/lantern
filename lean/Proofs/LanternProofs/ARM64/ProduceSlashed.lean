import LanternProofs.ARM64.ProduceSlashed.Equal

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private def sampleArgs : Args := ⟨0x2000038,0x2010000,0x2020000,0x2100000,0,[]⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def innerBase : Lantern.Reference.Address := 0x37b100
private def sampleProg : Program := .ofWords sampleBase words.toList
private def innerProg : Program := .ofWords innerBase ProduceInSlashing.words.toList

private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 184 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else if innerBase.toNat ≤ p.toNat ∧ p.toNat < innerBase.toNat + 136 then
      some (some Perm.rx, innerProg.code[(p - innerBase).toNat]!)
    else some (some Perm.rw,0)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.index)).write 1 (addr sampleArgs.records)).write 2 (addr sampleArgs.length)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 184
  calleeName := fun _ => "lantern_produce_in_slashing"
  mkEvent := event
  stackBytes := 96
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 184 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 184),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem innerLoaded : (innerProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 136 at hi
  have hp : (innerBase + addr i).toNat = 0x37b100 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show innerBase.toNat = 0x37b100 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (innerBase + addr i - innerBase).toNat = i := by
    rw [show innerBase + addr i - innerBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (innerBase + addr i) = some (some Perm.rx, (innerProg).code[i]) := by
    simp only [sampleMem, hp, show innerBase.toNat = 0x37b100 from rfl, hi',show sampleBase.toNat = 0x37b040 from rfl]
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ 0x37b100+i ∧ 0x37b100+i < 0x37b040+184)),ite_eq_left (by omega : 0x37b100 ≤ 0x37b100 + i ∧ 0x37b100 + i < 0x37b100 + 136),
      getElem!_pos (innerProg).code i hi]
  change (sampleMem).read8 (innerBase + addr i) = _ ∧ (sampleMem).perm (innerBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (innerBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b100 + 136 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw,0) := by
    simp only [sampleMem,show sampleBase.toNat = 0x37b040 from rfl,show innerBase.toNat = 0x37b100 from rfl]
    split
    · omega
    split <;> first | rfl | omega
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,sampleMem.read8,sampleArgs,?_,?_⟩
  · change Entry sampleMem.read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | trivial
  · have st (q) : stack sampleEnv q ↔ 0x3000000 - 96 ≤ q.toNat ∧ q.toNat < 0x3000000 := Iff.rfl
    have im (q) : image sampleEnv q ↔ 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040+184 := Iff.rfl
    have read (q) : Readable sampleArgs q → 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2100000 := by
      simp only [Readable,sampleArgs,used,Within];omega
    have wr (q) : Within sampleArgs.out 8 q → 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008 := fun h => h
    refine ⟨⟨rfl,rfl,rfl,rfl,by decide,rfl,innerLoaded,?_⟩,sampleLoaded,by decide,rfl,rfl,
      fun _ => rfl,by decide,?_,by decide,by decide,rfl,by decide,?_,?_,?_,?_,?_⟩
    · intro q hq
      change 0x37b100 ≤ q.toNat ∧ q.toNat < 0x37b100+136 at hq
      rw [st];exact ⟨by omega,fun hw => by have := wr q hw;omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi;omega
    · intro q hq
      rw [st] at hq
      rw [im]
      exact ⟨by omega,fun hr => by have := read q hr;omega,fun hw => by have := wr q hw;omega⟩
    · intro q hq;rw [im];have := wr q hq;omega
    · intro q hq;rw [st] at hq;exact samplePerm q (by omega)
    · intro q hq;have := read q hq;exact (samplePerm q (by omega)).1
    · intro q hq;have := wr q hq;exact samplePerm q (by omega)

end Lantern.ARM64.ProduceSlashed
