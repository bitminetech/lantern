import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Execution

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

private def sampleArgs (p : Preset) : Args := ⟨p, 0x2000000, 0x2100000, 0x2200000⟩
private def sampleBase : BitVec 64 := 0x480000
private def sampleProgram (p : Preset) : Program := .ofWords sampleBase (words p).toList
private def sampleMem (p : Preset) : Arm64.Memory := {
  cells := fun q => if sampleBase.toNat ≤ q.toNat ∧ q.toNat < sampleBase.toNat + 4*(words p).size then
    some (some Perm.rx, (sampleProgram p).code[(q - sampleBase).toNat]!)
    else some (some Perm.rw, 0#8)
}
private def sampleEnv (p : Preset) : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr (sampleArgs p).depositCount)).write 1 (addr (sampleArgs p).room)).write
      2 (addr (sampleArgs p).size)
    mem := sampleMem p
    status := .Running
  }
  prog := sampleProgram p
  base := sampleBase
  textBytes := 4*(words p).size
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 112
  entryOffset := 0
}

private theorem codeLength (p : Preset) : (sampleProgram p).code.length = 4*(words p).size := by
  rw [sampleProgram, ofWords_code_length, Array.length_toList]

private theorem sampleLoaded (p : Preset) : (sampleProgram p).CodeLoaded (sampleMem p) := by
  unfold Program.CodeLoaded
  have hbound : 4*(words p).size ≤ 212 := by cases p <;> decide
  refine ⟨by change sampleBase.toNat % 4 = 0; decide,
    by change 0x480000 + (sampleProgram p).code.length ≤ 2^64; rw [codeLength]; omega, ?_⟩
  intro i hi
  have hin : i < 4*(words p).size := codeLength p ▸ hi
  have hp : (sampleBase + addr i).toNat = 0x480000 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x480000 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem p).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProgram p).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x480000 from rfl, hi']
    rw [ite_eq_left (by omega : 0x480000 ≤ 0x480000+i ∧ 0x480000+i < 0x480000+4*(words p).size),
      getElem!_pos (sampleProgram p).code i hi]
  change (sampleMem p).read8 (sampleBase + addr i) = _ ∧
    (sampleMem p).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem p).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (p : Preset) (q : BitVec 64) (hq : 0x480000 + 212 ≤ q.toNat) :
    (sampleMem p).canRead q 1 = true ∧ (sampleMem p).canWrite q 1 = true := by
  have hb : 4*(words p).size ≤ 212 := by cases p <;> decide
  have hc : (sampleMem p).cells q = some (some Perm.rw, 0#8) := by
    change (if 0x480000 ≤ q.toNat ∧ q.toNat < 0x480000+4*(words p).size then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x480000 ≤ q.toNat ∧ q.toNat < 0x480000+4*(words p).size))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem bothPresets (p : Preset) : ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv p, (sampleMem p).read8, sampleArgs p, rfl, ?_, ?_⟩
  · change entry (sampleMem p).read8 (sampleArgs p)
    unfold entry Fits Apart
    cases p <;> decide
  · have hb : 4*(words p).size ≤ 212 := by cases p <;> decide
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,
      { loaded := sampleLoaded p
        placed := by
          change 0x480000 + 4*(words p).size ≤ 2^64
          omega
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by cases p <;> decide
        argRegs := ?_
        argFit := by cases p <;> decide
        spAligned := by change (0x3000000 : Nat) % 16 = 0; decide
        stackBytes := rfl
        stackRoom := by change 112 ≤ (0x3000000 : Nat); decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hs
      change 0x3000000-112 ≤ q.toNat ∧ q.toNat < 0x3000000 at hs
      change ¬Within 0x480000 (4*(words p).size) q ∧
        ¬(Within 0x2000000 8 q ∨ Within 0x2100000 80 q) ∧ ¬Within 0x2200000 8 q
      unfold Within
      omega
    · intro q hw hi
      change Within 0x2200000 8 q at hw
      change Within 0x480000 (4*(words p).size) q at hi
      unfold Within at *
      omega
    · intro q hq
      change 0x3000000-112 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      exact samplePerm p q (by omega)
    · intro q hq
      change Within 0x2000000 8 q ∨ Within 0x2100000 80 q at hq
      unfold Within at hq
      exact (samplePerm p q (by omega)).1
    · intro q hq
      change Within 0x2200000 8 q at hq
      unfold Within at hq
      exact samplePerm p q (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,_,he,ha⟩ := bothPresets .minimal
  exact ⟨e,m,a,he,ha⟩

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
