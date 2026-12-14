import LanternProofs.RISCV64.lantern_api_pending_kind.Equal

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_pending_kind

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
set_option maxRecDepth 8192

open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Models.RISCV64.lantern_api_pending_kind

private theorem addr_exact {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

abbrev PlacementRange (b : Nat) : Prop :=
  0x80000000 ≤ b ∧ b % 4 = 0 ∧ b + 32 ≤ 0x81000000

def PlacementWitness (p : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a

private def wMemory (b : Nat) : Lantern.Reference.Memory := fun q =>
  if b ≤ q.toNat ∧ q.toNat < b + 32 then linkedByte (q.toNat - b)
  else if q.toNat = 0x81000000 then 14 else 0

private def wAddresses (b : Nat) := List.range' b (0x81000010 - b)

private def wPerm (b : Nat) (q : Addr) (n : Nat) : Bool :=
  decide (b ≤ q.toNat ∧ q.toNat + n ≤ 0x81000010)

private def wCpu (b : Nat) : CPU := {
  pc := addr b
  regs := fun i => if i = 1 then 0x81000020 else if i = 2 then 0x81000020
    else if i = 10 then 0x81000000 else if i = 11 then 0x81000008
    else 0
  mem := wMemory b
}

private def wRam (b : Nat) :=
  Std.ExtHashMap.ofList ((wAddresses b).map fun q => (q, wMemory b (addr q)))

private def wSail (b : Nat) : SailMachine :=
  scalarStateInit (addr b) (wCpu b).regs (wRam b)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem wRamAgrees (b : Nat) :
    RAMAgrees (wPerm b) (wMemory b) (wSail b) := by
  intro q hq
  have hrange : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000010 := decide_eq_true_eq.mp hq
  have hmem : q.toNat ∈ wAddresses b :=
    List.mem_range'.mpr ⟨q.toNat - b, by omega, by omega⟩
  have hkv : (q.toNat, wMemory b q) ∈ (wAddresses b).map (fun i => (i, wMemory b (addr i))) :=
    List.mem_map.mpr ⟨q.toNat, hmem, by simp [addr]⟩
  have hp : ((wAddresses b).map (fun i => (i, wMemory b (addr i)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam b)[q.toNat]? = some (wMemory b q)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true q.toNat) hp hkv

set_option cleanup.letToHave false in
private def wEnv (b : Nat) : Env := {
  sail := wSail b
  cpu := wCpu b
  base := addr b
  textBytes := 32
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees (wPerm b) (wSail b) (wCpu b)
  board := ScalarBoard (wSail b)
  placed := CodePlaced (addr b) (wMemory b)
  imageRead := ∀ q, Within (addr b).toNat (32) q → wPerm b q 1 = true
  canRead := wPerm b
  canWrite := wPerm b
  execRun := SailWalk (wPerm b)
}

theorem nonVacuityAt (p : Preset) (b : Nat) (h : PlacementRange b) : PlacementWitness p b := by
  obtain ⟨low, align, high⟩ := h
  have hb : (addr b).toNat = b := addr_exact (by omega)
  let a : Args := ⟨p, 0x81000000, 0x81000008⟩
  have place : CodePlaced (addr b) (wMemory b) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold RAMWindow; rw [hb]; omega
    · rwa [hb]
    · intro i hi
      have hp : (addr b + addr i).toNat = b + i := by
        rw [← BitVec.ofNat_add, addr_exact (by omega)]
      simp [wMemory, hp, show i < 32 by omega]
  have mapped (q) (hq : Within (addr b).toNat 32 q) : wPerm b q 1 = true := by
    unfold Within at hq
    rw [hb] at hq
    exact decide_eq_true (by omega)
  have valid : u64At (wMemory b) a.op = operation .consolidations := by
    let data : Lantern.Reference.Memory := fun q => if q.toNat = 0x81000000 then 14 else 0
    have eq : u64At (wMemory b) a.op = u64At data a.op := by
      apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
      intro i hi
      have ht : (addr (a.op + i)).toNat = 0x81000000 + i := addr_exact (by
        change 0x81000000 + i < 2^64; omega)
      simp only [wMemory, ht, data]
      rw [ite_eq_right (by omega)]
    rw [eq]
    change u64At data 0x81000000 = operation .consolidations
    decide
  refine ⟨wEnv b, wMemory b, a, hb, rfl, ?_, ?_⟩
  · exact ⟨by change 0x81000000 % 8 = 0; decide,
      by change 0x81000000 + 8 ≤ 2^64; decide,
      by change 0x81000008 % 8 = 0; decide,
      by change 0x81000008 + 8 ≤ 2^64; decide,
      by left; change 0x81000000 + 8 ≤ 0x81000008; decide, ⟨.consolidations, valid⟩⟩
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
    { board := scalarStateInit_board _ _ _
      view := ⟨scalarStateInit_regsAgree (wCpu b) _, wRamAgrees b⟩
      placed := place
      imageRead := mapped
      memory := fun _ => rfl
      pc := by change addr b = addr b + 0; simp
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x81000020 % 16 = 0; decide
      stackBound := rfl
      stackRAM := by change 0x80000000 + 0 ≤ 0x81000020 ∧ 0x81000020 ≤ 0x100000000; decide
      raEven := by change 0x81000020 % 2 = 0; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }⟩
  · exact ⟨⟨none, p, none, 0⟩, by cases p <;> decide, rfl, rfl, rfl⟩
  · intro q hq
    have hq' : b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000010 := decide_eq_true_eq.mp hq
    unfold RAMWindow
    omega
  · intro i hi
    match i with
    | 0 | 1 => rfl
    | _ + 2 => change _ < 2 at hi; omega
  · intro n hn
    change n ∈ [0x81000000, 0x81000008] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  · intro q hq
    change 0x81000020 - 0 ≤ q.toNat ∧ q.toNat < 0x81000020 at hq
    omega
  · intro q hq hcode
    change 0x81000008 ≤ q.toNat ∧ q.toNat < 0x81000008 + 8 at hq
    change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 32 at hcode
    rw [hb] at hcode
    omega
  · intro q hq
    change 0x81000020 - 0 ≤ q.toNat ∧ q.toNat < 0x81000020 at hq
    omega
  · intro q hq
    change 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81000000 + 8 at hq
    exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000010; omega)
  · intro q hq
    change 0x81000008 ≤ q.toNat ∧ q.toNat < 0x81000008 + 8 at hq
    have hp : wPerm b q 1 = true := decide_eq_true
      (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ 0x81000010; omega)
    exact ⟨hp, hp⟩

end Lantern.Proofs.RISCV64.lantern_api_pending_kind

namespace Lantern.RISCV64.lantern_api_pending_kind

open Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.lantern_api_pending_kind (nonVacuityAt)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := nonVacuityAt .minimal 0x80001000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.RISCV64.lantern_api_pending_kind
