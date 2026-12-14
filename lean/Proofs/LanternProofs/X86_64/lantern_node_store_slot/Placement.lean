import LanternProofs.X86_64.lantern_node_store_slot.Model

namespace Lantern.Proofs.X86_64.lantern_node_store_slot

open X86 Lantern.Models.X86_64.lantern_node_store_slot
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096

abbrev PlacementRange (base resume : Val) : Prop :=
  0x4000 ≤ base.toNat ∧ base.toNat + 73 ≤ 2 ^ 47 ∧ canonical resume = true

abbrev PlacementWitness (base resume : Val) : Prop :=
  ∃ e m a, NodeStoreSlot.spec.entry m a ∧ machine.admissible e m a ∧ e.base = base ∧
    e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) = resume

private def witnessArgs : Args := ⟨0x1000, 0x2000⟩
private def witnessSP : Val := 0x3008
private def witnessMem (base resume : Val) : Mem :=
  (mkCodeMem base bytes0).writeSize .q witnessSP resume

private def witnessEnv (base resume : Val) : Env := {
  base := base
  textSize := 73
  fetch := fetchAt bytes0 lantern_app_store_slot.instrAt base
  loaded := bytesLoaded bytes0 base
  valid := True
  calleeName := fun _ => ""
  cpu := {
    regs := ((({} : Regs).set .rsp witnessSP).set .rdi (addr witnessArgs.timeView)).set .rsi (addr witnessArgs.out)
    rip := base
    flags := {}
    mem := witnessMem base resume
    ms := none
  }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem beforeFetch {base q : Val} {k : Nat}
    (h : base.toNat + k ≤ 2 ^ 64) (hq : q.toNat < base.toNat) :
    ¬(q - base).toNat < k := by
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := base.isLt
  omega

private theorem witnessLoaded {base resume : Val} (h : PlacementRange base resume) :
    bytesLoaded bytes0 base (witnessMem base resume) := by
  have hfit : base.toNat + bytes0.size ≤ 2 ^ 64 := by
    change base.toNat + 73 ≤ 2 ^ 64
    have := h.2.1
    omega
  have b : bytesLoaded bytes0 base (mkCodeMem base bytes0) :=
    mkCodeMem_bytesLoaded _ _ hfit h.2.1
  refine ⟨b.1, fun i => ⟨(b.2 i).1, ?_⟩⟩
  have hi : i.val < 73 := i.isLt
  have hp : (base + addr i.val).toNat = base.toNat + i.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlow := h.1
  change ((mkCodeMem base bytes0).writeSize .q (addr 0x3008) resume).read _ = _
  rw [writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x3008 8) _
    (by unfold Within; rw [hp]; omega)]
  exact (b.2 i).2

private theorem witnessReturn (base resume : Val) :
    (witnessMem base resume).readSize .q witnessSP = resume := by
  have hf : Fits 0x3008 8 := by unfold Fits; decide
  rw [show witnessSP = addr 0x3008 from rfl, readSize_q_eq_ofNat_u64At _ _ 0x3008 (fun _ => rfl) hf]
  change BitVec.ofNat 64 (readLE ((mkCodeMem base bytes0).writeN (addr 0x3008) resume 8).read 0x3008 8) = resume
  rw [readLE_write8 _ _ _ hf]
  exact BitVec.ofNat_toNat 64 resume

theorem nonVacuityAt (base resume : Val) (h : PlacementRange base resume) :
    PlacementWitness base resume := by
  refine ⟨witnessEnv base resume, (witnessMem base resume).read, witnessArgs, ?_, ?_, rfl, witnessReturn _ _⟩
  · change Entry (witnessMem base resume).read witnessArgs
    exact ⟨by decide, by decide, by unfold Fits viewBytes durationOffset storeViewOffset; decide,
      by unfold Fits; decide, by unfold Apart viewBytes durationOffset storeViewOffset; decide⟩
  · apply (admitted_iff _ _ _).mpr
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
    · change bytesLoaded bytes0 base = bytesLoaded lantern_app_store_slot.bytes base
      rw [sameBytes]
    · change fetchAt bytes0 lantern_app_store_slot.instrAt base =
        fetchAt lantern_app_store_slot.bytes lantern_app_store_slot.instrAt base
      rw [sameBytes]
    refine ⟨trivial, witnessLoaded h, rfl, ?_, fun _ => rfl, by decide, by decide, ?_, rfl,
      (by change 0x3008 % 16 = 8; decide),
      (by change 8 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2 ^ 64; decide),
      ?_, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · change base = base + 0
      simp
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · change canonical ((witnessMem base resume).readSize .q witnessSP) = true
      exact (congrArg canonical (witnessReturn base resume)).trans h.2.2
    · intro q hs
      have hstack : stackLow (witnessEnv base resume) = 0x3008#64 := by
        change (0x3008#64 + 8 - 8) = 0x3008#64
        decide
      have hs' : (q - 0x3008#64).toNat < 8 := by
        unfold stack at hs
        rw [hstack] at hs
        exact hs
      rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hs'
      have hq : 0x3008 ≤ q.toNat ∧ q.toNat < 0x3010 := by have := q.isLt; omega
      have hlow := h.1
      have hfit : base.toNat + 73 ≤ 2 ^ 64 := by have := h.2.1; omega
      refine ⟨?_, ?_, ?_⟩
      · change ¬(q - base).toNat < 73
        exact beforeFetch hfit (by omega)
      · intro hr
        change (0x1000 ≤ q.toNat ∧ q.toNat < 0x1010) ∨
          (0x1198 ≤ q.toNat ∧ q.toNat < 0x11a0) at hr
        omega
      · intro hw
        change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2008 at hw
        omega
    · intro q hw
      change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2008 at hw
      have hlow := h.1
      have hfit : base.toNat + 73 ≤ 2 ^ 64 := by have := h.2.1; omega
      change ¬(q - base).toNat < 73
      exact beforeFetch hfit (by omega)

end Lantern.Proofs.X86_64.lantern_node_store_slot

namespace Lantern.X86_64.lantern_node_store_slot

abbrev nodeMachine := Lantern.Proofs.X86_64.lantern_node_store_slot.machine

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.NodeStoreSlot.spec.entry m a ∧ nodeMachine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, _, _⟩ :=
    Lantern.Proofs.X86_64.lantern_node_store_slot.nonVacuityAt 0x4a19e0 0x4a18f5 (by decide)
  exact ⟨e, m, a, h, ha⟩

end Lantern.X86_64.lantern_node_store_slot
