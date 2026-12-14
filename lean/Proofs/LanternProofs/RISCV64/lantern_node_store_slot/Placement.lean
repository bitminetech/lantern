import LanternProofs.RISCV64.lantern_node_store_slot.Model

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_store_slot

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192

abbrev PlacementRange (base : Nat) (resume : Addr) : Prop :=
  0x80000000 ≤ base ∧ base + 576 ≤ 0x100000000 ∧ base % 2 = 0 ∧ resume.toNat % 2 = 0

abbrev PlacementWitness (base : Nat) (resume : Addr) : Prop :=
  ∃ e m a, NodeStoreSlot.spec.entry m a ∧ machine.admissible e m a ∧
    e.base.toNat = base ∧ e.cpu.reg 1 = resume

private theorem addr_exact {n : Nat} (h : n < 2 ^ 64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

private def alignedBase (base : Nat) : Nat := base / 16 * 16

private def witnessArgs (base : Nat) : Args :=
  ⟨alignedBase base + 128, alignedBase base + 544⟩

private def witnessStack (base : Nat) : Nat := alignedBase base + 560

private def wMemory (base : Nat) : Lantern.Reference.Memory := fun q =>
  if base ≤ q.toNat ∧ q.toNat < base + 88 then linkedByte (q.toNat - base) else 0

private def wAddresses (base : Nat) := List.range' base 576

private def wPerm (base : Nat) (q : Addr) (n : Nat) : Bool :=
  decide (base ≤ q.toNat ∧ q.toNat + n ≤ base + 576)

private def wCpu (base : Nat) (resume : Addr) : CPU := {
  pc := addr base
  regs := fun i => if i = 1 then resume else if i = 2 then addr (witnessStack base)
    else if i = 10 then addr (witnessArgs base).timeView else if i = 11 then addr (witnessArgs base).out else 0
  mem := wMemory base
}

private def wRam (base : Nat) :=
  Std.ExtHashMap.ofList ((wAddresses base).map fun q => (q, wMemory base (addr q)))

private def wSail (base : Nat) (resume : Addr) : SailMachine :=
  scalarStateInit (addr base) (wCpu base resume).regs (wRam base)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem ramAgrees (base : Nat) (resume : Addr) :
    RAMAgrees (wPerm base) (wMemory base) (wSail base resume) := by
  intro q hq
  have range : base ≤ q.toNat ∧ q.toNat + 1 ≤ base + 576 := decide_eq_true_eq.mp hq
  have hmem : q.toNat ∈ wAddresses base :=
    List.mem_range'.mpr ⟨q.toNat - base, by omega, by omega⟩
  have hkv : (q.toNat, wMemory base q) ∈ (wAddresses base).map (fun i => (i, wMemory base (addr i))) :=
    List.mem_map.mpr ⟨q.toNat, hmem, by simp [addr]⟩
  have hp : ((wAddresses base).map (fun i => (i, wMemory base (addr i)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam base)[q.toNat]? = some (wMemory base q)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true q.toNat) hp hkv

set_option cleanup.letToHave false in
private def wEnv (base : Nat) (resume : Addr) : Env := {
  sail := wSail base resume
  cpu := wCpu base resume
  base := addr base
  textBytes := 88
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees (wPerm base) (wSail base resume) (wCpu base resume)
  board := ScalarBoard (wSail base resume)
  placed := lantern_app_store_slot.Placed (wPerm base) (addr base) (wMemory base)
  imageRead := ∀ q, Within (addr base).toNat 88 q → wPerm base q 1 = true
  canRead := wPerm base
  canWrite := wPerm base
  execRun := lantern_app_store_slot.SailWalk (wPerm base)
}

theorem nonVacuityAt (base : Nat) (resume : Addr) (h : PlacementRange base resume) :
    PlacementWitness base resume := by
  obtain ⟨low, high, align, even⟩ := h
  let a := witnessArgs base
  have hb : (addr base).toNat = base := addr_exact (by omega)
  have geom : alignedBase base ≤ base ∧ base < alignedBase base + 16 ∧
      alignedBase base % 16 = 0 := by
    unfold alignedBase
    omega
  have hin : a.timeView = alignedBase base + 128 := rfl
  have hout : a.out = alignedBase base + 544 := rfl
  have hs : (addr (witnessStack base)).toNat = alignedBase base + 560 := by
    unfold witnessStack
    exact addr_exact (by omega)
  have mapped (q) (hq : Within (addr base).toNat 88 q) : wPerm base q 1 = true := by
    unfold Within at hq
    rw [hb] at hq
    exact decide_eq_true (show base ≤ q.toNat ∧ q.toNat + 1 ≤ base + 576 by omega)
  have place : lantern_app_store_slot.Placed (wPerm base) (addr base) (wMemory base) := by
    refine ⟨?_, by rwa [hb], ?_, mapped⟩
    · unfold RAMWindow
      rw [hb]
      omega
    · intro i hi
      have hp : (addr base + addr i).toNat = base + i := by
        rw [← BitVec.ofNat_add, addr_exact (by omega)]
      simp [wMemory, hp, hi, sameByte]

  refine ⟨wEnv base resume, wMemory base, a, ?_, ?_, hb, rfl⟩
  · change Entry (wMemory base) a
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hin]; omega
    · rw [hout]; omega
    · change a.timeView + 416 ≤ 2 ^ 64
      omega
    · change a.out + 8 ≤ 2 ^ 64
      omega
    · change a.timeView + 416 ≤ a.out ∨ a.out + 8 ≤ a.timeView
      omega
  · apply (admitted_iff _ _ _).mpr
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_, ?_, ?_⟩
    · intro q hq
      have hq' : base ≤ q.toNat ∧ q.toNat + 1 ≤ base + 576 := decide_eq_true_eq.mp hq
      unfold RAMWindow
      omega
    · refine {
        board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu base resume) _, ramAgrees base resume⟩
        placed := place
        imageRead := mapped
        memory := fun _ => rfl
        pc := by change addr base = addr base + 0; simp
        argCount := by change 2 ≤ 8; decide
        argRegs := ?_
        argFit := ?_
        spAligned := by change (addr (witnessStack base)).toNat % 16 = 0; rw [hs]; omega
        stackBound := rfl
        stackRAM := by
          change 0x80000000 + 0 ≤ (addr (witnessStack base)).toNat ∧
            (addr (witnessStack base)).toNat ≤ 0x100000000
          rw [hs]; omega
        raEven := even
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
      · intro i hi
        match i with
        | 0 | 1 => rfl
        | _ + 2 => change _ < 2 at hi; omega
      · intro n hn
        change n ∈ [a.timeView, a.out] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl <;> omega
      · intro q hq
        change (addr (witnessStack base)).toNat - 0 ≤ q.toNat ∧
          q.toNat < (addr (witnessStack base)).toNat at hq
        omega
      · intro q hq code
        change a.out ≤ q.toNat ∧ q.toNat < a.out + 8 at hq
        change (addr base).toNat ≤ q.toNat ∧ q.toNat < (addr base).toNat + 88 at code
        rw [hb] at code
        omega
      · intro q hq
        change (addr (witnessStack base)).toNat - 0 ≤ q.toNat ∧
          q.toNat < (addr (witnessStack base)).toNat at hq
        omega
      · intro q hq
        change (a.timeView ≤ q.toNat ∧ q.toNat < a.timeView + 16) ∨
          (a.timeView + 408 ≤ q.toNat ∧ q.toNat < a.timeView + 416) at hq
        exact decide_eq_true (show base ≤ q.toNat ∧ q.toNat + 1 ≤ base + 576 by omega)
      · intro q hq
        change a.out ≤ q.toNat ∧ q.toNat < a.out + 8 at hq
        have hp : wPerm base q 1 = true :=
          decide_eq_true (show base ≤ q.toNat ∧ q.toNat + 1 ≤ base + 576 by omega)
        exact ⟨hp, hp⟩
    · unfold RAMWindow
      rw [addr_exact (by omega : a.timeView < 2 ^ 64)]
      change 0x80000000 ≤ a.timeView ∧ a.timeView + 416 ≤ 0x100000000
      omega
    · unfold RAMWindow
      rw [addr_exact (by omega : a.out < 2 ^ 64)]
      omega

end Lantern.Proofs.RISCV64.lantern_node_store_slot

namespace Lantern.RISCV64.lantern_node_store_slot

abbrev nodeMachine := Lantern.Proofs.RISCV64.lantern_node_store_slot.machine

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeStoreSlot.spec.entry m a ∧ nodeMachine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, _, _⟩ :=
    Lantern.Proofs.RISCV64.lantern_node_store_slot.nonVacuityAt 0x80155840 0x8015574a (by decide)
  exact ⟨e, m, a, h, ha⟩

end Lantern.RISCV64.lantern_node_store_slot
