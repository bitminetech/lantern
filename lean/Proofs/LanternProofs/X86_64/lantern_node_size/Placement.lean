import LanternProofs.X86_64.lantern_node_size.Points

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false


/-- Placements in the lower canonical half that leave room for witness data. -/
abbrev PlacementRange (b : Nat) : Prop := 0x4000 ≤ b ∧ b + 508 ≤ 2 ^ 47

def PlacementWitness (preset : Preset) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = preset ∧ spec.entry m a ∧ machine.admissible e m a

private def sample (preset : Preset) : Args := ⟨preset, 0x2000, 0x2100⟩
private def sampleSp : Val := 0x3008
private def sampleMem (b : Nat) : Mem := mkCodeMem (addr b) bytes0
private def sampleEnv (preset : Preset) (b : Nat) : Env := {
  base := addr b
  textSize := 508
  fetch := fetchAt bytes0 instrAt (addr b)
  loaded := bytesLoaded bytes0 (addr b)
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr (sample preset).room)).set .rsi (addr (sample preset).size)
           rip := addr b, flags := {}, mem := sampleMem b, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem belowImage {b : Nat} (h : PlacementRange b) (q : Val) (hq : q.toNat < 0x4000) :
    ¬(q - addr b).toNat < 508 := by
  have hn : b < 2 ^ 64 := by have := h.2; omega
  rw [BitVec.toNat_sub, addr_exact hn]
  have := q.isLt
  have := h.1
  have := h.2
  omega

private theorem sampleReadBelow {b : Nat} (h : PlacementRange b) (p : Val) (hp : p.toNat < 0x4000) :
    (sampleMem b).read p = 0#8 := by
  have hnone : ((List.finRange bytes0.size).map fun i =>
      (addr b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat)).find?
      (fun x => x.1 == p) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [beq_iff_eq]
    intro heq
    apply belowImage h p hp
    have hi : i.val < 508 := by simpa only [imageSize] using i.isLt
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, addr_exact (by omega)]
    exact hi
  simp only [sampleMem, Mem.read, mkCodeMem]
  rw [hnone]
  rfl

set_option maxRecDepth 12000 in
/-- Each aligned-stack witness uses the image at the supplied linked address. -/
theorem nonVacuityAt (preset : Preset) (b : Nat) (h : PlacementRange b) :
    PlacementWitness preset b := by
  have hn : b < 2 ^ 64 := by have := h.2; omega
  have hcanon : (addr b).toNat + bytes0.size ≤ 2 ^ 47 := by
    rw [addr_exact hn, imageSize]
    exact h.2
  have hfit : (addr b).toNat + bytes0.size ≤ 2 ^ 64 := by omega
  have hret : (sampleMem b).readSize .q sampleSp = 0 := by
    have hrd : (sampleMem b).readN sampleSp 8 = ({} : Mem).readN sampleSp 8 := by
      apply readN_congr
      intro j hj
      have hlow : (sampleSp + addr j).toNat < 0x4000 := by
        rw [BitVec.toNat_add, addr_exact (by omega)]
        change (0x3008 + j) % (2 ^ 64) < 0x4000
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      exact sampleReadBelow h _ hlow
    exact hrd
  refine ⟨sampleEnv preset b, (sampleMem b).read, sample preset, addr_exact hn, rfl, ?_, ?_⟩
  · change entry (sampleMem b).read (sample preset)
    change 0x2000 % 8 = 0 ∧ Fits 0x2000 152 ∧ 0x2100 % 8 = 0 ∧ Fits 0x2100 8 ∧ Apart 0x2000 152 0x2100 8
    unfold Fits Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · cases preset
      · exact ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
      · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨trivial, mkCodeMem_bytesLoaded _ _ hfit hcanon, rfl, ?_,
        fun _ => rfl, by change 2 ≤ 6; decide, ?_, ?_, rfl, by change 0x3008 % 16 = 8; decide,
        by change 8 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2 ^ 64; decide, ?_, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · change addr b = addr b + 0
        simp
      · intro n hn'
        simp only [argsList, sample, List.mem_cons, List.not_mem_nil, or_false] at hn'
        rcases hn' with rfl | rfl <;> decide
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · change canonical ((sampleMem b).readSize .q sampleSp) = true
        rw [hret]
        decide
      · intro p hp
        have hlow : stackLow (sampleEnv preset b) = 0x3008#64 := by
          change sampleSp + 8 - 8 = 0x3008#64
          rfl
        unfold stack at hp
        rw [hlow] at hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨belowImage h p (by omega), ?_, ?_⟩
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2098 at h
          omega
        · intro h
          change 0x2100 ≤ p.toNat ∧ p.toNat < 0x2108 at h
          omega
      · intro p hp
        change 0x2100 ≤ p.toNat ∧ p.toNat < 0x2108 at hp
        exact belowImage h p (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, he, ha⟩ := nonVacuityAt .minimal 0x4000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_node_size
