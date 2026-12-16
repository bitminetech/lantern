import LanternProofs.RISCV64.SeenIndex.Agreement

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x80153b80
private def wArgs : Args := ⟨.minimal, 0x80155000, 152⟩
private def wMemory : Memory := fun p =>
  if 0x80153b80 ≤ p.toNat ∧ p.toNat < 0x80153b80 + 128 then linkedByte .minimal (p.toNat - 0x80153b80)
  else if p.toNat = 0x80155000 then 152
  else if p.toNat = 0x80155008 then 120
  else if p.toNat = 0x80155018 then 152
  else if p.toNat = 0x80155028 then 152
  else if p.toNat = 0x80155038 then 152
  else if p.toNat = 0x80155050 then 112
  else if p.toNat = 0x80155058 then 2
  else if p.toNat = 0x80155060 then 152
  else 0
private def wAddresses : List Nat := List.range' 0x80153b80 (0x80157020 - 0x80153b80)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x80153b80 ≤ p.toNat ∧ p.toNat + n ≤ 0x80157020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80157030 else if i = 2 then 0x80157020
    else if i = 10 then addr wArgs.seen
    else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 128
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 130 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 130 q) : wPerm q 1 = true := by
  change 0x80153b80 ≤ q.toNat ∧ q.toNat < 0x80153b80 + 130 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x80153b80 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80157020 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x80153b80, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 128, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x80153b80 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80153b80 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x80153b80 + i < 0x80153b80 + 128 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    · constructor
      all_goals try unfold Fits
      all_goals decide +kernel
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
        writePerm := ?_ }, by decide⟩
    · have h : 0x80153b80 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80157020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 => rfl
      | _ + 1 => change _ < 1 at hi; omega
    · intro q hq
      change 0x80157020 - 0 ≤ q.toNat ∧ q.toNat < 0x80157020 at hq
      omega

    · intro q hq hi
      change Writable wArgs q at hq
      change Within 0x80155000 152 q at hq
      change Within 0x80153b80 128 q at hi
      unfold Within at *
      omega
    · intro q hq
      change 0x80157020 - 0 ≤ q.toNat ∧ q.toNat < 0x80157020 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      change Within 0x80155000 152 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      change Within 0x80155000 152 q at hq
      unfold Within at hq
      constructor <;> exact decide_eq_true (by omega)

end Lantern.Proofs.RISCV64.SeenIndex

namespace Lantern.RISCV64.SeenIndex

abbrev machine := Lantern.Proofs.RISCV64.SeenIndex.machine
abbrev stepBound := Lantern.Proofs.RISCV64.SeenIndex.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.SeenIndex.controlExecution
export Lantern.Proofs.RISCV64.SeenIndex (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.SeenIndex
