import LanternProofs.RISCV64.lantern_app_fork.Equal

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_fork

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
set_option maxRecDepth 8192

open Lantern.Reference Lantern.Reference.AppFork
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

private theorem addr_exact {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

abbrev PlacementRange (b : Nat) : Prop :=
  0x80000000 ≤ b ∧ b % 2 = 0 ∧ b + 52 ≤ 0x81000000

def PlacementWitness (p : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a

private def wMemory (p : Preset) (b : Nat) : Lantern.Reference.Memory := fun q =>
  if b ≤ q.toNat ∧ q.toNat < b + 52 then linkedByte p (q.toNat - b)
  else 0

private def wAddresses (b : Nat) := List.range' b (0x81000088 - b)

private def wPerm (b : Nat) (q : Addr) (n : Nat) : Bool :=
  decide (b ≤ q.toNat ∧ q.toNat + n ≤ 0x81000088)

private def wCpu (p : Preset) (b : Nat) : CPU := {
  pc := addr b
  regs := fun i => if i = 1 then 0x81000090 else if i = 2 then 0x81000090
    else if i = 10 then 0x81000000 else if i = 11 then 0x81000008 else if i = 12 then 0x81000080
    else 0
  mem := wMemory p b
}

private def wRam (p : Preset) (b : Nat) :=
  Std.ExtHashMap.ofList ((wAddresses b).map fun q => (q, wMemory p b (addr q)))

private def wSail (p : Preset) (b : Nat) : SailMachine :=
  scalarStateInit (addr b) (wCpu p b).regs (wRam p b)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem wRamAgrees (p : Preset) (b : Nat) :
    RAMAgrees (wPerm b) (wMemory p b) (wSail p b) := by
  intro q hq
  have hrange : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000088 := decide_eq_true_eq.mp hq
  have hmem : q.toNat ∈ wAddresses b :=
    List.mem_range'.mpr ⟨q.toNat - b, by omega, by omega⟩
  have hkv : (q.toNat, wMemory p b q) ∈ (wAddresses b).map (fun i => (i, wMemory p b (addr i))) :=
    List.mem_map.mpr ⟨q.toNat, hmem, by simp [addr]⟩
  have hp : ((wAddresses b).map (fun i => (i, wMemory p b (addr i)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam p b)[q.toNat]? = some (wMemory p b q)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true q.toNat) hp hkv

set_option cleanup.letToHave false in
private def wEnv (p : Preset) (b : Nat) : Env := {
  sail := wSail p b
  cpu := wCpu p b
  base := addr b
  textBytes := 52
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees (wPerm b) (wSail p b) (wCpu p b)
  board := ScalarBoard (wSail p b)
  placed := Placed p (wPerm b) (addr b) (wMemory p b)
  imageRead := ∀ q, Within (addr b).toNat 52 q → wPerm b q 1 = true
  canRead := wPerm b
  canWrite := wPerm b
  execRun := SailWalk (wPerm b)
}

theorem nonVacuityAt (p : Preset) (b : Nat) (h : PlacementRange b) : PlacementWitness p b := by
  obtain ⟨low, align, high⟩ := h
  have hb : (addr b).toNat = b := addr_exact (by omega)
  let a : Args := ⟨p, 0x81000000, 0x81000008, 0x81000080⟩
  have mapped (q) (hq : Within (addr b).toNat 52 q) : wPerm b q 1 = true := by
    unfold Within at hq
    rw [hb] at hq
    exact decide_eq_true (by omega)
  have place : Placed p (wPerm b) (addr b) (wMemory p b) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold RAMWindow; rw [hb]; omega
    · rwa [hb]
    · intro i hi
      have hp : (addr b + addr i).toNat = b + i := by
        rw [← BitVec.ofNat_add, addr_exact (by omega)]
      simp [wMemory, hp, show i < 52 by omega]
    · exact mapped
  refine ⟨wEnv p b, wMemory p b, a, hb, rfl, ?_, ?_⟩
  · exact ⟨by change 0x81000000 % 8 = 0; decide,
      by change 0x81000000 + 8 ≤ 2^64; decide,
      by change 0x81000008 % 8 = 0; decide,
      by change 0x81000008 + 120 ≤ 2^64; decide,
      by change 0x81000080 % 8 = 0; decide,
      by change 0x81000080 + 8 ≤ 2^64; decide,
      by right; change 0x81000000 + 8 ≤ 0x81000080; decide,
      by right; change 0x81000008 + 120 ≤ 0x81000080; decide⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
    { board := scalarStateInit_board _ _ _
      view := ⟨scalarStateInit_regsAgree (wCpu p b) _, wRamAgrees p b⟩
      placed := place
      imageRead := mapped
      memory := fun _ => rfl
      pc := by change addr b = addr b + 0; simp
      argCount := by change 3 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x81000090 % 16 = 0; decide
      stackBound := rfl
      stackRAM := by change 0x80000000 + 0 ≤ 0x81000090 ∧ 0x81000090 ≤ 0x100000000; decide
      raEven := by change 0x81000090 % 2 = 0; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }, by change RAMWindow (addr 0x81000000) 8; decide,
    by change RAMWindow (addr 0x81000008) 120; decide,
    by change RAMWindow (addr 0x81000080) 8; decide⟩
  · intro q hq
    have hq' : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000088 := decide_eq_true_eq.mp hq
    unfold RAMWindow
    omega
  · intro i hi
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => change _ < 3 at hi; omega
  · intro n hn
    change n ∈ [0x81000000, 0x81000008, 0x81000080] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  · intro q hq
    change 0x81000090 - 0 ≤ q.toNat ∧ q.toNat < 0x81000090 at hq
    omega
  · intro q hq hcode
    change 0x81000080 ≤ q.toNat ∧ q.toNat < 0x81000080 + 8 at hq
    change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 52 at hcode
    rw [hb] at hcode
    omega
  · intro q hq
    change 0x81000090 - 0 ≤ q.toNat ∧ q.toNat < 0x81000090 at hq
    omega
  · intro q hq
    change (0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + 8) ∨
      (0x81000008 ≤ q.toNat ∧ q.toNat < 0x81000008 + 120) at hq
    exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000088; omega)
  · intro q hq
    change 0x81000080 ≤ q.toNat ∧ q.toNat < 0x81000080 + 8 at hq
    have hp : wPerm b q 1 = true := decide_eq_true
      (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000088; omega)
    exact ⟨hp, hp⟩

end Lantern.Proofs.RISCV64.lantern_app_fork

namespace Lantern.RISCV64.lantern_app_fork

open Lantern.Reference.AppFork
open Lantern.Proofs.RISCV64.lantern_app_fork (nonVacuityAt)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := nonVacuityAt .minimal 0x80001000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.RISCV64.lantern_app_fork
