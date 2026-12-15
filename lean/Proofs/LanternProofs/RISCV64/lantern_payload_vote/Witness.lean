import LanternProofs.RISCV64.lantern_payload_vote.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option maxHeartbeats 6000000

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- A concrete scalar memory image and aligned, disjoint argument regions.
private def base : Addr := 0x80229890
private def wArgs : Args := ⟨.mainnet,0x80229cb0, 0x80229d70⟩
private def sampleByte (n : Nat) : BitVec 8 :=
  (#[0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xf, 0xff, 0x0, 0xff, 0x0, 0xff, 0x0, 0xff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : Array (BitVec 8))[n]?.getD 0

private def wMemory : Memory := fun p =>
  if 0x80229890 ≤ p.toNat ∧ p.toNat < 0x80229890 + 1044 then linkedByte .mainnet (p.toNat - 0x80229890)
  else sampleByte (p.toNat - 0x80229cb0)
private def wAddresses : List Nat := List.range' 0x80229890 (0x80229d80 - 0x80229890)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x80229890 ≤ p.toNat ∧ p.toNat + n ≤ 0x80229d80)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80229dcc else if i = 2 then 0x80229d80
    else if i = 10 then addr wArgs.view else if i = 11 then addr wArgs.out else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 1044
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed .mainnet wPerm base wMemory
  imageRead := ∀ q, Within base.toNat 1044 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 1044 q) : wPerm q 1 = true := by
  change 0x80229890 ≤ q.toNat ∧ q.toNat < 0x80229890 + 1044 at hq
  exact decide_eq_true (by change 0x80229890 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80229d80; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm wMemory wSail := by
    intro p hp
    have hrange : 0x80229890 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80229d80 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x80229890, by omega, by omega⟩
    have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change wRam[p.toNat]? = some (wMemory p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 1044, wMemory (base + addr i) = linkedByte .mainnet i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x80229890 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80229890 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x80229890 + i < 0x80229890 + 1044 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change Entry wMemory wArgs
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ h l => False.elim (Nat.not_lt_of_ge (show 512 ≤ _ from h) l)⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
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
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x80229890 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80229d80 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80229d80 - 0 ≤ q.toNat ∧ q.toNat < 0x80229d80 at hq
      omega
    · intro q hq h
      change 0x80229d70 ≤ q.toNat ∧ q.toNat < 0x80229d70 + 8 at hq
      change 0x80229890 ≤ q.toNat ∧ q.toNat < 0x80229890 + 1044 at h
      omega
    · intro q hq
      change 0x80229d80 - 0 ≤ q.toNat ∧ q.toNat < 0x80229d80 at hq
      omega
    · intro q hq
      change 0x80229cb0 ≤ q.toNat ∧ q.toNat < 0x80229cb0 + 184 at hq
      exact decide_eq_true (by change 0x80229890 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80229d80; omega)
    · intro q hq
      change 0x80229d70 ≤ q.toNat ∧ q.toNat < 0x80229d70 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x80229890 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80229d80; omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_payload_vote
