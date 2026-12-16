import LanternProofs.RISCV64.DbDiffer.Audit

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 7000000

theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

def base : Addr := 0x8018f2b0
def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f380, 0x8018f400, 0x8018f500, 8, 8, 0⟩
def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 104 then linkedByte (p.toNat - 0x8018f2b0)
  else if p = 0x8018f400 ∨ p = 0x8018f408 then 8 else 0
def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.base else if i = 11 then addr wArgs.state
    else if i = 12 then addr wArgs.range else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 104
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 104 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

theorem wImage (q : Addr) (hq : Within base.toNat 104 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 104 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 104, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 104 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
        writePerm := ?_ }, by decide, by decide, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 104 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change ((Within 0x8018f340 8 q ∨ Within 0x8018f380 8 q) ∨ Within 0x8018f400 24 q) at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.DbDiffer

namespace Lantern.RISCV64.DbDiffer

abbrev machine := Lantern.Proofs.RISCV64.DbDiffer.machine
abbrev stepBound := Lantern.Proofs.RISCV64.DbDiffer.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.DbDiffer.controlExecution

export Lantern.Proofs.RISCV64.DbDiffer (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.DbDiffer
