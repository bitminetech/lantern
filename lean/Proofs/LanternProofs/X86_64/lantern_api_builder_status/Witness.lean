import LanternProofs.X86_64.lantern_api_builder_status.Replay

noncomputable section

namespace Lantern.Proofs.X86_64.lantern_api_builder_status

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_api_builder_status
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

private def sample : Args := ⟨0x2000, 0x2100, 0x2200⟩
private def sampleBase : Val := 0x4886a0
private def sampleSp : Val := 0x3008
private def sampleMem : Mem := mkCodeMem sampleBase bytes0
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 42
  fetch := fetchAt bytes0 instrAt sampleBase
  loaded := bytesLoaded bytes0 sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := (((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.builder)).set .rsi (addr sample.epoch)).set .rdx (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    exact ⟨by decide, by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · refine ⟨trivial, mkCodeMem_bytesLoaded _ _ (by decide) (by decide), rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | i + 3 => change i + 3 < 3 at hi; omega
      · intro p hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 42 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4886a0 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          rcases h with h | h
          · change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2060 at h
            omega
          · change 0x2100 ≤ p.toNat ∧ p.toNat < 0x2108 at h
            omega
        · intro h
          change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at h
          omega
      · intro p hp hc
        change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at hp
        change (p - sampleBase).toNat < 42 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4886a0 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_api_builder_status
