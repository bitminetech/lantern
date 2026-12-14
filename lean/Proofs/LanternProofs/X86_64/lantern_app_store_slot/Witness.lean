import LanternProofs.X86_64.lantern_app_store_slot.Replay

noncomputable section

namespace Lantern.Proofs.X86_64.lantern_app_store_slot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

private def sample : Args := ⟨0x2000, 0x2200⟩
private def sampleBase : Val := 0x47e360
private def sampleSp : Val := 0x3008
private def sampleReturn : Val := 0x486051
private def sampleMem : Mem := (mkCodeMem sampleBase bytes).writeSize .q sampleSp sampleReturn

private theorem sampleLoaded : bytesLoaded bytes sampleBase sampleMem := by
  have h := mkCodeMem_bytesLoaded sampleBase bytes (by decide) (by decide)
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  unfold sampleMem
  rw [show sampleSp = addr 0x3008 from rfl, writeSize_q_unchanged _ _ _ (by unfold Fits; decide)]
  · exact (h.2 k).2
  · unfold Within
    have hi : k.val < 73 := k.isLt
    rw [BitVec.toNat_add, show sampleBase.toNat = 0x47e360 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 73
  fetch := fetchAt bytes instrAt sampleBase
  loaded := bytesLoaded bytes sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.timeView)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · refine ⟨trivial, sampleLoaded, rfl, by decide,
        fun _ => rfl, by decide, by decide, ?_, rfl, by decide, by decide, by decide, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => change i + 2 < 2 at hi; omega
      · intro p hp
        change (p - 0x3008#64).toNat < 8 at hp
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp
        have hp' : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by have := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - sampleBase).toNat < 73 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x47e360 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          rcases h with h | h
          · change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2010 at h
            omega
          · change 0x2198 ≤ p.toNat ∧ p.toNat < 0x21a0 at h
            omega
        · intro h
          change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at h
          omega
      · intro p hp hc
        change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at hp
        change (p - sampleBase).toNat < 73 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x47e360 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_app_store_slot
