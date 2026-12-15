import LanternProofs.X86_64.lantern_payload_vote.Replay

noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

private def sample : Args := ⟨.mainnet,0x2000, 0x2200⟩
private def sampleBase : Val := 0x57f3b0
private def sampleSp : Val := 0x3008
private def sampleReturn : Val := 0x57f8ba
private def sampleMem : Mem := ((((((((mkCodeMem sampleBase (bytes .mainnet)).writeSize .q (addr 0x2000) 0x5555555555555555).writeSize .q (addr 0x2008) 0x3333333333333333).writeSize .q (addr 0x2010) 0xf0f0f0f0f0f0f0f).writeSize .q (addr 0x2018) 0xff00ff00ff00ff).writeSize .q (addr 0x2020) 0x0).writeSize .q (addr 0x2028) 0x0).writeSize .q (addr 0x2030) 0x100).writeSize .q sampleSp sampleReturn

private theorem sampleLoaded : bytesLoaded (bytes .mainnet) sampleBase sampleMem := by
  have h := mkCodeMem_bytesLoaded sampleBase (bytes .mainnet) (by decide) (by decide)
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  unfold sampleMem
  rw [show sampleSp = addr 0x3008 from rfl, writeSize_q_unchanged _ _ _ (by unfold Fits; decide)]
  · have hi : k.val < 882 := k.isLt
    rw [writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide),
        writeSize_q_unchanged _ _ _ (by unfold Fits; decide)]
    · exact (h.2 k).2
    all_goals
      unfold Within
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show sampleBase.toNat = 0x57f3b0 from rfl]
      omega
  · unfold Within
    have hi : k.val < 882 := k.isLt
    rw [BitVec.toNat_add, show sampleBase.toNat = 0x57f3b0 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega

private def sampleEnv : Env := {
  base := sampleBase
  textSize := 882
  fetch := fetchAt (bytes .mainnet) (instrAt .mainnet) sampleBase
  loaded := bytesLoaded (bytes .mainnet) sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.view)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun _ h l => False.elim (Nat.not_lt_of_ge (show 512 ≤ _ from h) l)⟩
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
          change (p - sampleBase).toNat < 882 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x57f3b0 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x20b8 at h
          omega
        · intro h
          change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at h
          omega
      · intro p hp hc
        change 0x2200 ≤ p.toNat ∧ p.toNat < 0x2208 at hp
        change (p - sampleBase).toNat < 882 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x57f3b0 from rfl] at hc
        have := p.isLt
        omega

end Lantern.Proofs.X86_64.lantern_payload_vote
