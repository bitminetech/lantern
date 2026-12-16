import LanternProofs.RISCV64.AppendPendingDeposit.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.AppendPendingDeposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)



private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def codeBase : Addr := 0x8018f2b0
private def wArgs : Args := ⟨.minimal,.electra,0x8018f400,0x80192400,0x3000,0x2900,0,0x3000⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 80 then linkedByte .minimal (p.toNat - 0x8018f2b0)
  else if p = 0x8018f401 then 48 else if p = 0x80191cb9 then 41 else if p = 0x80191cc9 then 48 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x80192500 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x80192500)
private def wCpu : CPU := {
  pc := codeBase
  regs := fun i => if i = 1 then 0x80192510 else if i = 2 then 0x80192500
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.deposit else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit codeBase (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := codeBase
  textBytes := 82
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm codeBase (wMemory)
  imageRead := ∀ q, Within codeBase.toNat 82 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within codeBase.toNat 82 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 82 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, (spec).entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80192500 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 80, (wMemory) (codeBase + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (codeBase + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show codeBase.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 80 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits;decide) | (unfold Apart;decide) | (decide +kernel)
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
        writePerm := ?_ }, by decide, by decide, fun _ => by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80192500 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80192500 - 0 ≤ q.toNat ∧ q.toNat < 0x80192500 at hq
      omega
    · intro q hq h
      change sufficient wArgs ∧ ((0x80191cc0 ≤ q.toNat ∧ q.toNat < 0x80191cc8) ∨ (0x80191d00 ≤ q.toNat ∧ q.toNat < 0x80191dc0)) at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 82 at h
      omega
    · intro q hq
      change 0x80192500 - 0 ≤ q.toNat ∧ q.toNat < 0x80192500 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      unfold Readable Within at hq
      simp only [wArgs] at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change sufficient wArgs ∧ ((0x80191cc0 ≤ q.toNat ∧ q.toNat < 0x80191cc8) ∨ (0x80191d00 ≤ q.toNat ∧ q.toNat < 0x80191dc0)) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩


end Lantern.Proofs.RISCV64.AppendPendingDeposit
