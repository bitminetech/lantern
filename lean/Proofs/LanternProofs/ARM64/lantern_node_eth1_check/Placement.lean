import LanternProofs.ARM64.lantern_node_eth1_check.Equal
import LanternReference.NodeEth1CheckWitness

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

abbrev PlacementRange (b : Nat) : Prop :=
  b % 4 = 0 ∧ b + 104 ≤ 2^64 ∧ (b + 104 ≤ 0x81000000 ∨ 0x81500100 ≤ b)

def PlacementWitness (p : Preset) (f : Fork) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = p ∧ a.fork = f ∧ spec.entry m a ∧ machine.admissible e m a

private theorem wordBound (p : Preset) (f : Fork) : 4 * (words p f).size ≤ 104 := by
  cases p <;> cases f <;> decide

private def wProg (p : Preset) (f : Fork) (b : Nat) : Program :=
  .ofWords (addr b) (words p f).toList

private def wMem (p : Preset) (f : Fork) (b : Nat) : Arm64.Memory := {
  cells := fun q =>
    if b ≤ q.toNat ∧ q.toNat < b + 4 * (words p f).size then
      some (some Perm.rx, (wProg p f b).code[(q - addr b).toNat]!)
    else some (some Perm.rw, sampleMemory (sampleArgs p f) q)
}

private def wEnv (p : Preset) (f : Fork) (b : Nat) : Env := {
  state := {
    pc := addr b
    sp := 0x81500000
    regs := (RegFile.empty.write 0 (addr (sampleArgs p f).state)).write 1 (addr (sampleArgs p f).out)
    mem := wMem p f b
    status := .Running
  }
  prog := wProg p f b
  base := addr b
  textBytes := 4 * (words p f).size
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 96
  entryOffset := 0
}

private theorem loaded (p : Preset) (f : Fork) (b : Nat) (h : PlacementRange b) :
    (wProg p f b).CodeLoaded (wMem p f b) := by
  have hb : (addr b).toNat = b := addr_exact (by have := h.2.1; omega)
  have hlen : (wProg p f b).code.length = 4 * (words p f).size := by
    simpa [wProg, Array.length_toList] using ofWords_code_length (addr b) (words p f).toList
  have hf := h.2.1
  have hbound := wordBound p f
  unfold Program.CodeLoaded
  refine ⟨?_, ?_, ?_⟩
  · change (addr b).toNat % 4 = 0
    simpa only [hb] using h.1
  · change (addr b).toNat + (wProg p f b).code.length ≤ 2^64
    rw [hb, hlen]
    omega
  · intro i hi
    have hj : i < 4 * (words p f).size := hlen ▸ hi
    have hp : (addr b + addr i).toNat = b + i := by
      rw [BitVec.toNat_add, hb, addr_exact (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
    have hi' : (addr b + addr i - addr b).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, addr_exact (by omega)]
    have hc : (wMem p f b).cells (addr b + addr i) =
        some (some Perm.rx, (wProg p f b).code[i]) := by
      simp only [wMem, hp, hi']
      rw [ite_eq_left (by omega : b ≤ b + i ∧ b + i < b + 4 * (words p f).size),
        getElem!_pos (wProg p f b).code i hi]
    change (wMem p f b).read8 (addr b + addr i) = _ ∧
      (wMem p f b).perm (addr b + addr i) = some Perm.rx ∧
      (wMem p f b).isLazyFree (addr b + addr i) = false
    simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem apartCode (p : Preset) (f : Fork) {b : Nat} (h : PlacementRange b) {q : Lantern.Reference.Address}
    (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    ¬(b ≤ q.toNat ∧ q.toNat < b + 4 * (words p f).size) := by
  have hi := wordBound p f
  rcases h.2.2 with low | high <;> omega

private theorem dataCell (p : Preset) (f : Fork) {b : Nat} (h : PlacementRange b) (q : Lantern.Reference.Address)
    (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    (wMem p f b).cells q = some (some Perm.rw, sampleMemory (sampleArgs p f) q) := by
  simp [wMem, apartCode p f h hq]

private theorem dataPerm (p : Preset) (f : Fork) {b : Nat} (h : PlacementRange b) (q : Lantern.Reference.Address)
    (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    (wMem p f b).canRead q 1 = true ∧ (wMem p f b).canWrite q 1 = true := by
  have hc := dataCell p f h q hq
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuityAt (p : Preset) (f : Fork) (b : Nat) (h : PlacementRange b) :
    PlacementWitness p f b := by
  have hb : (addr b).toNat = b := addr_exact (by have := h.2.1; omega)
  have hf := h.2.1
  have hbound := wordBound p f
  let a := sampleArgs p f
  have geo : a.stateBytes < 0x400000 := (sampleGeometry p f).1
  have same : SameBytes (sampleMemory a) (wMem p f b).read8 a.state a.stateBytes := by
    intro i hi
    have haddr : (addr (a.state+i)).toNat = 0x81000000 + i := by
      change (addr (0x81000000+i)).toNat = _
      exact addr_exact (by omega)
    have hc := dataCell p f h (addr (a.state+i)) (by rw [haddr]; omega)
    simp [Arm64.Memory.read8, hc, a]
  refine ⟨wEnv p f b, (wMem p f b).read8, a, hb, rfl, rfl, sampleEntryFrom p f same, ?_⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩,
    { loaded := loaded p f b h
      placed := ?_
      running := rfl
      pc := by change addr b = addr b + 0; simp
      memory := fun _ => rfl
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x81500000 % 16 = 0; decide
      stackBytes := rfl
      stackRoom := by change 96 ≤ 0x81500000; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }⟩
  · change (addr b).toNat + 4 * (words p f).size ≤ 2^64
    rw [hb]
    omega
  · intro i hi
    match i with
    | 0 | 1 => rfl
    | _ + 2 => change _ < 2 at hi; omega
  · intro n hn
    change n ∈ [0x81000000, 0x81400000] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  · intro q hq
    change 0x81500000 - 96 ≤ q.toNat ∧ q.toNat < 0x81500000 at hq
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 4 * (words p f).size at hc
      rw [hb] at hc
      exact apartCode p f h (by omega) hc
    · intro hr
      change 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + a.stateBytes at hr
      omega
    · intro hw
      change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + 16 at hw
      omega
  · intro q hq hcode
    change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hq
    change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 4 * (words p f).size at hcode
    rw [hb] at hcode
    unfold outBytes at hq
    exact apartCode p f h (by omega) hcode
  · intro q hq
    change 0x81500000 - 96 ≤ q.toNat ∧ q.toNat < 0x81500000 at hq
    exact dataPerm p f h q (by omega)
  · intro q hq
    change 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + a.stateBytes at hq
    exact (dataPerm p f h q (by omega)).1
  · intro q hq
    change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hq
    unfold outBytes at hq
    exact dataPerm p f h q (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, he, ha⟩ := nonVacuityAt .minimal .gloas 0x4000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.ARM64.lantern_node_eth1_check

namespace Lantern.ARM64.lantern_node_eth1_check

open Lantern.Reference.NodeEth1Check

abbrev machine := Lantern.Proofs.ARM64.lantern_node_eth1_check.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_node_eth1_check.stepBound

theorem equal : spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_node_eth1_check.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_node_eth1_check.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_node_eth1_check.nonVacuity

theorem controlTrace : ControlTrace machine Lantern.Proofs.ARM64.lantern_node_eth1_check.controlExecution :=
  Lantern.Proofs.ARM64.lantern_node_eth1_check.controlTrace

end Lantern.ARM64.lantern_node_eth1_check
