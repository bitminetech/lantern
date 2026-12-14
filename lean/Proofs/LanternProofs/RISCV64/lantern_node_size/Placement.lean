import LanternProofs.RISCV64.lantern_node_size.Execution

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions

open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_size

open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize

open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 4096

set_option maxHeartbeats 3000000

set_option linter.unusedSimpArgs false

set_option linter.constructorNameAsVariable false

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

/-- Word-aligned placements with room for the witness within the Sail scalar RAM window. -/
abbrev PlacementRange (b : Nat) : Prop :=
  0x80000000 ≤ b ∧ b % 4 = 0 ∧ b + 768 ≤ 0x100000000

/-- The zero-based linked image is translated into the Sail scalar RAM window. -/
abbrev linkedPlacement (entry : Nat) : Nat := 0x80000000 + entry

def PlacementWitness (preset : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = preset ∧ spec.entry m a ∧ machine.admissible e m a

private def frame (b : Nat) : Nat := ((b + 15) / 16) * 16

private theorem frameBounds (b : Nat) : b ≤ frame b ∧ frame b ≤ b + 15 := by
  unfold frame
  omega

private theorem frameAligned (b : Nat) : frame b % 16 = 0 := by
  unfold frame
  omega

private def wArgs (preset : Preset) (b : Nat) : Args :=
  ⟨preset, frame b + 544, frame b + 704⟩

private def wMemory (b : Nat) : Memory := fun p =>
  if b ≤ p.toNat ∧ p.toNat < b + 542 then linkedByte (p.toNat - b)
  else 0

private def wAddresses (b : Nat) : List Nat := List.range' b (frame b + 752 - b)

private def wPerm (b : Nat) (p : Addr) (n : Nat) : Bool :=
  decide (b ≤ p.toNat ∧ p.toNat + n ≤ frame b + 752)

private def wCpu (preset : Preset) (b : Nat) : CPU := {
  pc := addr b
  regs := fun i => if i = 1 then addr (frame b + 736) else if i = 2 then addr (frame b + 720)
    else if i = 10 then addr (wArgs preset b).room else if i = 11 then addr (wArgs preset b).size else 0
  mem := wMemory b
}

private def wRam (b : Nat) := Std.ExtHashMap.ofList
  ((wAddresses b).map fun q => (q, wMemory b (addr q)))

private def wSail (preset : Preset) (b : Nat) : SailMachine :=
  scalarStateInit (addr b) (wCpu preset b).regs (wRam b)

set_option cleanup.letToHave false in
private def wEnv (preset : Preset) (b : Nat) : Env := {
  sail := wSail preset b
  cpu := wCpu preset b
  base := addr b
  textBytes := 542
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees (wPerm b) (wSail preset b) (wCpu preset b)
  board := ScalarBoard (wSail preset b)
  placed := Placed (wPerm b) (addr b) (wMemory b)
  imageRead := ∀ q, Within (addr b).toNat 542 q → wPerm b q 1 = true
  canRead := wPerm b
  canWrite := wPerm b
  execRun := SailWalk (wPerm b)
}

private theorem wImage {b extent : Nat} (hextent : extent ≤ 544) (hb : (addr b).toNat = b) (q : Addr)
    (hq : Within (addr b).toNat extent q) : wPerm b q 1 = true := by
  unfold Within at hq
  rw [hb] at hq
  have := (frameBounds b).1
  exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 752; omega)

private theorem wRamAgrees (preset : Preset) (b : Nat) :
    RAMAgrees (wPerm b) (wMemory b) (wSail preset b) := by
  intro p hp
  have hrange : b ≤ p.toNat ∧ p.toNat + 1 ≤ frame b + 752 := decide_eq_true_eq.mp hp
  have hmemIn : p.toNat ∈ wAddresses b :=
    List.mem_range'.mpr ⟨p.toNat - b, by omega, by omega⟩
  have hkv : (p.toNat, wMemory b p) ∈ (wAddresses b).map (fun q => (q, wMemory b (addr q))) :=
    List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
  have hpair : ((wAddresses b).map (fun q => (q, wMemory b (addr q)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (wRam b)[p.toNat]? = some (wMemory b p)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv

/-- The translated instruction, data, stack and return addresses have an admitted Sail state. -/
theorem nonVacuityAt (preset : Preset) (b : Nat) (h : PlacementRange b) :
    PlacementWitness preset b := by
  obtain ⟨hlo, halign, hhi⟩ := h
  obtain ⟨hframeLo, hframeHi⟩ := frameBounds b
  have hframe := frameAligned b
  have hb : (addr b).toNat = b := addr_exact (by omega)
  have hsp : (addr (frame b + 720)).toNat = frame b + 720 := addr_exact (by omega)
  have hra : (addr (frame b + 736)).toNat = frame b + 736 := addr_exact (by omega)
  have hcode : BytesLoaded (addr b) (wMemory b) := by
    intro i hi
    have hpc : (addr b + addr i).toNat = b + i := by
      rw [BitVec.toNat_add, hb, addr_exact (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show b + i < b + 542 by omega]
  refine ⟨wEnv preset b, wMemory b, wArgs preset b, hb, rfl, ?_, ?_⟩
  · change (frame b + 544) % 8 = 0 ∧ Fits (frame b + 544) 152 ∧
      (frame b + 704) % 8 = 0 ∧ Fits (frame b + 704) 8 ∧ Apart (frame b + 544) 152 (frame b + 704) 8
    unfold Fits Apart
    omega
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu preset b) _, wRamAgrees preset b⟩
        placed := ⟨?_, ?_, hcode, wImage (by decide) hb⟩
        imageRead := wImage (by decide) hb
        memory := fun _ => rfl
        pc := by change addr b = addr b + 0; simp
        argCount := by change 2 ≤ 8; decide
        argRegs := ?_
        argFit := ?_
        spAligned := ?_
        stackBound := rfl
        stackRAM := ?_
        raEven := ?_
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · cases preset
      · exact ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
      · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · intro q hq
      have hq' : b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 752 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · change 0x80000000 ≤ (addr b).toNat ∧ (addr b).toNat + 544 ≤ 0x100000000
      rw [hb]
      omega
    · change (addr b).toNat % 4 = 0
      rwa [hb]
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro n hn
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> omega
    · change (addr (frame b + 720)).toNat % 16 = 0
      rw [hsp]
      omega
    · change 0x80000000 + 0 ≤ (addr (frame b + 720)).toNat ∧
        (addr (frame b + 720)).toNat ≤ 0x100000000
      rw [hsp]
      omega
    · change (addr (frame b + 736)).toNat % 2 = 0
      rw [hra]
      omega
    · intro q hq
      change (addr (frame b + 720)).toNat - 0 ≤ q.toNat ∧
        q.toNat < (addr (frame b + 720)).toNat at hq
      omega
    · intro q hq himage
      change frame b + 704 ≤ q.toNat ∧ q.toNat < frame b + 704 + 8 at hq
      change (addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + 542 at himage
      rw [hb] at himage
      omega
    · intro q hq
      change (addr (frame b + 720)).toNat - 0 ≤ q.toNat ∧
        q.toNat < (addr (frame b + 720)).toNat at hq
      omega
    · intro q hq
      change frame b + 544 ≤ q.toNat ∧ q.toNat < frame b + 544 + 152 at hq
      exact decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 752; omega)
    · intro q hq
      change frame b + 704 ≤ q.toNat ∧ q.toNat < frame b + 704 + 8 at hq
      have hp : wPerm b q 1 = true :=
        decide_eq_true (by change b ≤ q.toNat ∧ q.toNat + 1 ≤ frame b + 752; omega)
      exact ⟨hp, hp⟩

theorem linkedNonVacuityAt (preset : Preset) (entry : Nat)
    (h : PlacementRange (linkedPlacement entry)) : PlacementWitness preset (linkedPlacement entry) :=
  nonVacuityAt preset (linkedPlacement entry) h

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := linkedNonVacuityAt .minimal 0 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.RISCV64.lantern_node_size
