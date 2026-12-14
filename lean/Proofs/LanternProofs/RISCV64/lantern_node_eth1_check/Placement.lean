import LanternProofs.RISCV64.lantern_node_eth1_check.Equal
import LanternReference.NodeEth1CheckWitness

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

abbrev PlacementRange (b : Nat) : Prop :=
  0x80000000 ≤ b ∧ b % 4 = 0 ∧ b + 112 ≤ 0x81000000

def PlacementWitness (p : Preset) (f : Fork) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = p ∧ a.fork = f ∧ spec.entry m a ∧ machine.admissible e m a

private theorem fetchBound (p : Preset) (f : Fork) : fetchBytes p f ≤ 112 := by
  cases p <;> cases f <;> decide

private def wMemory (p : Preset) (f : Fork) (b : Nat) : Lantern.Reference.Memory := fun q =>
  if b ≤ q.toNat ∧ q.toNat < b + fetchBytes p f then linkedByte p f (q.toNat - b)
  else sampleMemory (sampleArgs p f) q

private def wAddresses (b : Nat) := List.range' b (0x81500000 - b)

private def wPerm (b : Nat) (q : Addr) (n : Nat) : Bool :=
  decide (b ≤ q.toNat ∧ q.toNat + n ≤ 0x81500000)

private def wCpu (p : Preset) (f : Fork) (b : Nat) : CPU := {
  pc := addr b
  regs := fun i => if i = 1 then 0x81500000 else if i = 2 then 0x81500000
    else if i = 10 then addr (sampleArgs p f).state else if i = 11 then addr (sampleArgs p f).out else 0
  mem := wMemory p f b
}

private def wRam (p : Preset) (f : Fork) (b : Nat) :=
  Std.ExtHashMap.ofList ((wAddresses b).map fun q => (q, wMemory p f b (addr q)))

private def wSail (p : Preset) (f : Fork) (b : Nat) : SailMachine :=
  scalarStateInit (addr b) (wCpu p f b).regs (wRam p f b)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem wRamAgrees (p : Preset) (f : Fork) (b : Nat) :
    RAMAgrees (wPerm b) (wMemory p f b) (wSail p f b) := by
  intro q hq
  have hrange : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81500000 := decide_eq_true_eq.mp hq
  have hmem : q.toNat ∈ wAddresses b :=
    List.mem_range'.mpr ⟨q.toNat - b, by omega, by omega⟩
  have hkv : (q.toNat, wMemory p f b q) ∈ (wAddresses b).map (fun i => (i, wMemory p f b (addr i))) :=
    List.mem_map.mpr ⟨q.toNat, hmem, by simp [addr]⟩
  have hp : ((wAddresses b).map (fun i => (i, wMemory p f b (addr i)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam p f b)[q.toNat]? = some (wMemory p f b q)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true q.toNat) hp hkv

set_option cleanup.letToHave false in
private def wEnv (p : Preset) (f : Fork) (b : Nat) : Env := {
  sail := wSail p f b
  cpu := wCpu p f b
  base := addr b
  textBytes := fetchBytes p f
  entryOffset := 0
  bound := 96
  calleeName := fun _ => ""
  view := StateAgrees (wPerm b) (wSail p f b) (wCpu p f b)
  board := ScalarBoard (wSail p f b)
  placed := CodePlaced p f (addr b) (wMemory p f b)
  imageRead := ∀ q, Within (addr b).toNat (fetchBytes p f) q → wPerm b q 1 = true
  canRead := wPerm b
  canWrite := wPerm b
  execRun := SailWalk (wPerm b)
}

theorem nonVacuityAt (p : Preset) (f : Fork) (b : Nat) (h : PlacementRange b) :
    PlacementWitness p f b := by
  obtain ⟨low, align, high⟩ := h
  have hn : b < 2^64 := by omega
  have hb : (addr b).toNat = b := addr_exact hn
  have hfetch := fetchBound p f
  have htext := textLeFetch p f
  have geo := sampleGeometry p f
  let a := sampleArgs p f
  have place : CodePlaced p f (addr b) (wMemory p f b) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold RAMWindow; rw [hb]; omega
    · rwa [hb]
    · intro i hi
      have hp : (addr b + BitVec.ofNat 64 i).toNat = b + i := by
        rw [← BitVec.ofNat_add, addr_exact (by omega)]
      simp [wMemory, hp, show i < fetchBytes p f by omega]
  have mapped (q) (hq : Within (addr b).toNat (fetchBytes p f) q) : wPerm b q 1 = true := by
    unfold Within at hq
    rw [hb] at hq
    exact decide_eq_true (by omega)
  have state (i : Nat) (hi : i < a.stateBytes) :
      (addr (a.state + i)).toNat = a.state + i := addr_exact (by
        change 0x81000000 + i < 2^64
        have hh : i < a.stateBytes := hi
        have hg : a.stateBytes < 0x400000 := geo.1
        omega)
  have same : SameBytes (sampleMemory a) (wMemory p f b) a.state a.stateBytes := by
    intro i hi
    have hd : (addr (a.state + i)).toNat ≥ b + fetchBytes p f := by
      rw [state i hi]
      change 0x81000000 + i ≥ _
      omega
    change (if b ≤ (addr (a.state + i)).toNat ∧ (addr (a.state + i)).toNat < b + fetchBytes p f then _ else _) = _
    exact ite_eq_right (by omega)

  refine ⟨wEnv p f b, wMemory p f b, a, hb, rfl, rfl, sampleEntryFrom p f same, ?_⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
    { board := scalarStateInit_board _ _ _
      view := ⟨scalarStateInit_regsAgree (wCpu p f b) _, wRamAgrees p f b⟩
      placed := place
      imageRead := mapped
      memory := fun _ => rfl
      pc := by change addr b = addr b + 0; simp
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x81500000 % 16 = 0; decide
      stackBound := rfl
      stackRAM := by change 0x80000000 + 96 ≤ 0x81500000 ∧ 0x81500000 ≤ 0x100000000; decide
      raEven := by change 0x81500000 % 2 = 0; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }⟩
  · intro q hq
    have hq' : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81500000 := decide_eq_true_eq.mp hq
    unfold RAMWindow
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
      change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + fetchBytes p f at hc
      rw [hb] at hc
      omega
    · intro hr
      change 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + a.stateBytes at hr
      have bound : a.stateBytes < 0x400000 := geo.1
      omega
    · intro hw
      change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + 16 at hw
      omega
  · intro q hq hcode
    change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hq
    change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + fetchBytes p f at hcode
    rw [hb] at hcode
    omega
  · intro q hq
    change 0x81500000 - 96 ≤ q.toNat ∧ q.toNat < 0x81500000 at hq
    have hp : wPerm b q 1 = true := decide_eq_true (by
      change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81500000
      omega)
    exact ⟨hp,hp⟩
  · intro q hq
    change 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + a.stateBytes at hq
    exact decide_eq_true (by have bound : a.stateBytes < 0x400000 := geo.1; change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81500000; omega)
  · intro q hq
    change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hq
    have hp : wPerm b q 1 = true := decide_eq_true (by
      unfold outBytes at hq
      change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81500000
      omega)
    exact ⟨hp, hp⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, he, ha⟩ := nonVacuityAt .minimal .gloas 0x80001000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check

namespace Lantern.RISCV64.lantern_node_eth1_check

open Lantern.Reference.NodeEth1Check

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_eth1_check.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_eth1_check.stepBound

theorem equal : spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_eth1_check.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_eth1_check.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_eth1_check.nonVacuity

open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.lantern_node_eth1_check

private def runPCs (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trail, e.execRun e.sail e.cpu f.sail f.cpu trail ∧ pcs = trail.map Event.pc

theorem controlTrace : ControlTrace machine runPCs := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hm ex₁ ex₂
  obtain ⟨t₁, hw₁, ht₁⟩ := ex₁
  obtain ⟨t₂, hw₂, ht₂⟩ := ex₂
  change admitted e₁ m₁ a at ha₁
  change admitted e₂ m₂ a at ha₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  exact Lantern.Proofs.RISCV64.lantern_node_eth1_check.controlTrace _ _ _ _ _ _ _ _ _
    he₁ he₂ ha₁ ha₂ pub hm ⟨t₁, hw₁, ht₁⟩ ⟨t₂, hw₂, ht₂⟩

end Lantern.RISCV64.lantern_node_eth1_check
