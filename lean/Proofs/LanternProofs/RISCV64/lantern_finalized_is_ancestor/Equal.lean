import LanternProofs.RISCV64.lantern_checkpoint_is.Equal
import LanternModels.RISCV64.lantern_finalized_is_ancestorImage
import LanternReference.FinalizedIsAncestor

noncomputable section

namespace Lantern.RISCV64.lantern_finalized_is_ancestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CheckpointIs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_checkpoint_is (linkedByte Placed SailWalk)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Both expansions of CHECKPOINT_TEST have identical code for each preset.
The two entry points are placed at independent bases. -/
theorem sameProgram :
  lantern_finalized_is_ancestor.bytes0 = lantern_checkpoint_is.bytes0 ∧
  lantern_finalized_is_ancestor.bytes1 = lantern_checkpoint_is.bytes1 ∧
  lantern_finalized_is_ancestor.relocations0 = lantern_checkpoint_is.relocations0 ∧
  lantern_finalized_is_ancestor.relocations1 = lantern_checkpoint_is.relocations1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

abbrev machine := Lantern.Proofs.RISCV64.lantern_checkpoint_is.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_checkpoint_is.stepBound

theorem equal : FinalizedIsAncestor.spec.Equal .riscv64 stepBound machine :=
  FinalizedIsAncestor.liftEqual Lantern.Proofs.RISCV64.lantern_checkpoint_is.equal

theorem publicTrace : FinalizedIsAncestor.spec.PublicTrace machine :=
  FinalizedIsAncestor.liftPublic Lantern.Proofs.RISCV64.lantern_checkpoint_is.publicTrace

theorem controlTrace : FinalizedIsAncestor.ControlTrace machine Lantern.Proofs.RISCV64.lantern_checkpoint_is.controlExecution := by
  intro a b m n args f g pcs qs he hf
  exact Lantern.Proofs.RISCV64.lantern_checkpoint_is.controlTrace a b m n args f g pcs qs he.1 hf.1

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.minimal, .gloas, 0x80190000, 0x80192000, 0x80190040, 0x80194008, 2552, 1⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 148 then linkedByte .minimalG (p.toNat - 0x8018f280)
  else if p.toNat = 0x80190000 then 248 else
  if p.toNat = 0x80190001 then 9 else
  if p.toNat = 0x80190108 then 176 else
  if p.toNat = 0x80190109 then 8 else
  if p.toNat = 0x80190110 then 1 else
  if p.toNat = 0x80190118 then 248 else
  if p.toNat = 0x80190119 then 9 else
  if 0x80190900 ≤ p.toNat ∧ p.toNat < 0x80190908 then 255 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.store else if i = 11 then addr wArgs.node
    else if i = 12 then addr wArgs.slot else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 148
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalG wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 148 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 148 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 148 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, FinalizedIsAncestor.spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 148, (wMemory) (base + addr i) = linkedByte .minimalG i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 148 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ⟨?_,rfl⟩, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq h
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 148 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 2552 q ∨ Within 0x80192000 8 q ∨ Within 0x80190040 40 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.RISCV64.lantern_finalized_is_ancestor
