import LanternProofs.X86_64.lantern_node_fork.Model

namespace Lantern.Proofs.X86_64.lantern_node_fork

open X86 Lantern.Models
open Lantern.Reference Lantern.Reference.NodeFork
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev PlacementRange (base resume : Val) : Prop :=
  0x4000 ≤ base.toNat ∧ base.toNat + 39 ≤ 2 ^ 47 ∧ canonical resume = true

abbrev PlacementWitness (preset : Preset) (base resume : Val) : Prop :=
  ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧ a.preset = preset ∧ e.base = base ∧
    e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) = resume

private def witnessArgs (p : Preset) : Args := ⟨p, 0x1000, 0x2000, 0x3000⟩
private def witnessSP : Val := 0x3008

private def witnessMem (p : Preset) (base resume : Val) : Mem :=
  (mkCodeMem base (presetBytes p)).writeSize .q witnessSP resume

private def witnessEnv (p : Preset) (base resume : Val) : Env := {
  base := base
  textSize := 39
  fetch := fetchAt (presetBytes p) (lantern_app_fork.instrAt p) base
  loaded := bytesLoaded (presetBytes p) base
  valid := True
  calleeName := fun _ => ""
  cpu := {
    regs := (((({} : Regs).set .rsp witnessSP).set .rdi 0x1000).set .rsi 0x2000).set .rdx 0x3000
    rip := base
    flags := {}
    mem := witnessMem p base resume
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

private theorem witnessLoaded (p : Preset) {base resume : Val} (h : PlacementRange base resume) :
    bytesLoaded (presetBytes p) base (witnessMem p base resume) := by
  have hfit : base.toNat + (presetBytes p).size ≤ 2 ^ 64 := by
    rw [bytesSize]
    have := h.2.1
    omega
  have b : bytesLoaded (presetBytes p) base (mkCodeMem base (presetBytes p)) :=
    mkCodeMem_bytesLoaded _ _ hfit (by simpa only [bytesSize] using h.2.1)
  refine ⟨b.1, fun i => ⟨(b.2 i).1, ?_⟩⟩
  have hi : i.val < 39 := by simpa only [bytesSize] using i.isLt
  have hp : (base + addr i.val).toNat = base.toNat + i.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlow := h.1
  change ((mkCodeMem base (presetBytes p)).writeSize .q (addr 0x3008) resume).read _ = _
  rw [writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x3008 8) _
    (by unfold Within; rw [hp]; omega)]
  exact (b.2 i).2

private theorem witnessReturn (p : Preset) (base resume : Val) :
    (witnessMem p base resume).readSize .q witnessSP = resume := by
  have hf : Fits 0x3008 8 := by unfold Fits; decide
  rw [show witnessSP = addr 0x3008 from rfl, readSize_q_eq_ofNat_u64At _ _ 0x3008 (fun _ => rfl) hf]
  change BitVec.ofNat 64
    (readLE ((mkCodeMem base (presetBytes p)).writeN (addr 0x3008) resume 8).read 0x3008 8) = resume
  rw [readLE_write8 _ _ _ hf]
  exact BitVec.ofNat_toNat 64 resume

theorem nonVacuityAt (p : Preset) (base resume : Val) (h : PlacementRange base resume) :
    PlacementWitness p base resume := by
  refine ⟨witnessEnv p base resume, (witnessMem p base resume).read, witnessArgs p, ?_, ?_, rfl, rfl,
    witnessReturn p base resume⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [witnessArgs, Fits, AppFork.scheduleBytes, Apart]
  · apply (admitted_iff _ _ _).mpr
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
    · change bytesLoaded (presetBytes p) base = bytesLoaded (lantern_app_fork.presetBytes p) base
      rw [sameBytes]
    · change fetchAt (presetBytes p) (lantern_app_fork.instrAt p) base =
        fetchAt (lantern_app_fork.presetBytes p) (lantern_app_fork.instrAt p) base
      rw [sameBytes]
    refine ⟨trivial, witnessLoaded p h, rfl, ?_, fun _ => rfl, (by change 3 ≤ 6; decide), (by change ∀ n ∈ [0x1000, 0x2000, 0x3000], n < 2 ^ 64; decide), ?_, rfl,
      (by change 0x3008 % 16 = 8; decide),
      (by change 8 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2 ^ 64; decide),
      ?_, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · change base = base + 0
      simp
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · change canonical ((witnessMem p base resume).readSize .q witnessSP) = true
      exact (congrArg canonical (witnessReturn p base resume)).trans h.2.2
    · intro q hs
      have hstack : stackLow (witnessEnv p base resume) = 0x3008#64 := by
        change (0x3008#64 + 8 - 8) = 0x3008#64
        decide
      have hs' : (q - 0x3008#64).toNat < 8 := by
        unfold stack at hs
        rw [hstack] at hs
        exact hs
      rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hs'
      have hq : 0x3008 ≤ q.toNat ∧ q.toNat < 0x3010 := by have := q.isLt; omega
      have hlow := h.1
      have hfit : base.toNat + 39 ≤ 2 ^ 64 := by have := h.2.1; omega
      refine ⟨?_, ?_, ?_⟩
      · change ¬(q - base).toNat < 39
        exact beforeFetch hfit (by omega)
      · intro hr
        change (0x1000 ≤ q.toNat ∧ q.toNat < 0x1008) ∨
          (0x2000 ≤ q.toNat ∧ q.toNat < 0x2078) at hr
        omega
      · intro hw
        change 0x3000 ≤ q.toNat ∧ q.toNat < 0x3008 at hw
        omega
    · intro q hw
      change 0x3000 ≤ q.toNat ∧ q.toNat < 0x3008 at hw
      have hlow := h.1
      have hfit : base.toNat + 39 ≤ 2 ^ 64 := by have := h.2.1; omega
      change ¬(q - base).toNat < 39
      exact beforeFetch hfit (by omega)

end Lantern.Proofs.X86_64.lantern_node_fork
