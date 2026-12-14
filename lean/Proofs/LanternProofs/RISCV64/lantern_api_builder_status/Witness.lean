import LanternProofs.RISCV64.lantern_api_builder_status.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- Model the real call address after uniformly mapping the executable span into Sail RAM.
private def base : Addr := 0x8013eaa0
private def wArgs : Args := ⟨0x8013ead0, 0x8013eb30, 0x8013eb38⟩
private def wMemory : Memory := fun p =>
  if 0x8013eaa0 ≤ p.toNat ∧ p.toNat < 0x8013eaa0 + 48 then linkedByte (p.toNat - 0x8013eaa0)
  else 0
private def wAddresses : List Nat := List.range' 0x8013eaa0 (0x8013eb40 - 0x8013eaa0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8013eaa0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8013eb40)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8013ec7a else if i = 2 then 0x8013eb40
    else if i = 10 then addr wArgs.builder else if i = 11 then addr wArgs.epoch
    else if i = 12 then addr wArgs.out else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 48
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed wPerm base wMemory
  imageRead := ∀ q, Within base.toNat 48 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 48 q) : wPerm q 1 = true := by
  change 0x8013eaa0 ≤ q.toNat ∧ q.toNat < 0x8013eaa0 + 48 at hq
  exact decide_eq_true (by change 0x8013eaa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8013eb40; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm wMemory wSail := by
    intro p hp
    have hrange : 0x8013eaa0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8013eb40 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8013eaa0, by omega, by omega⟩
    have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change wRam[p.toNat]? = some (wMemory p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : BytesLoaded base wMemory := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8013eaa0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8013eaa0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8013eaa0 + i < 0x8013eaa0 + 48 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change Entry wMemory wArgs
    exact ⟨by decide, by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl,
        fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree wCpu _, hram⟩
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
        writePerm := ?_ }⟩
    · have h : 0x8013eaa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8013eb40 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8013eb40 - 0 ≤ q.toNat ∧ q.toNat < 0x8013eb40 at hq
      omega
    · intro q hq h
      change 0x8013eb38 ≤ q.toNat ∧ q.toNat < 0x8013eb38 + 8 at hq
      change 0x8013eaa0 ≤ q.toNat ∧ q.toNat < 0x8013eaa0 + 48 at h
      omega
    · intro q hq
      change 0x8013eb40 - 0 ≤ q.toNat ∧ q.toNat < 0x8013eb40 at hq
      omega
    · intro q hq
      rcases hq with h | h
      · change 0x8013ead0 ≤ q.toNat ∧ q.toNat < 0x8013ead0 + 96 at h
        exact decide_eq_true (by change 0x8013eaa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8013eb40; omega)
      · change 0x8013eb30 ≤ q.toNat ∧ q.toNat < 0x8013eb30 + 8 at h
        exact decide_eq_true (by change 0x8013eaa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8013eb40; omega)
    · intro q hq
      change 0x8013eb38 ≤ q.toNat ∧ q.toNat < 0x8013eb38 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x8013eaa0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8013eb40; omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_api_builder_status
