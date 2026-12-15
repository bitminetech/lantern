import LanternProofs.X86_64.RlpHeader.Replay

noncomputable section
set_option maxRecDepth 4096

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

namespace HeadWitness

private def sample : Args := ⟨.mainnet,0x2000, 0x2800⟩
private def sampleBase : Val := 0x58bb60
private def sampleSp : Val := 0x3008
private def sampleReturn : Val := 0x58bcce
private def sampleMem : Mem := (((mkCodeMem sampleBase (bytes true)).writeSize .q (addr 0x2000) 24).writeSize .q (addr 0x2008) 128).writeSize .q sampleSp sampleReturn

private theorem sampleLoaded : bytesLoaded (bytes true) sampleBase sampleMem := by
  have h := mkCodeMem_bytesLoaded sampleBase (bytes true) (by decide) (by decide)
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  unfold sampleMem
  have hi : k.val < 63 := k.isLt
  have high : 0x58bb60 ≤ (sampleBase + addr k.val).toNat := by
    rw [BitVec.toNat_add, show sampleBase.toNat = 0x58bb60 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show sampleSp = addr 0x3008 from rfl,
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega)]
  exact (h.2 k).2

private def sampleEnv : Env := {
  base := sampleBase
  textSize := 63
  fetch := fetchAt (bytes true) (instrAt true) sampleBase
  loaded := bytesLoaded (bytes true) sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.view)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, (spec true).entry m a ∧ (machine true).admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide,Or.inl (by decide)⟩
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
          change (p - sampleBase).toNat < 63 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x58bb60 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2010 at h
          omega
        · intro h
          change 0x2800 ≤ p.toNat ∧ p.toNat < 0x2818 at h
          omega
      · intro p hp hc
        change 0x2800 ≤ p.toNat ∧ p.toNat < 0x2818 at hp
        change (p - sampleBase).toNat < 63 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x58bb60 from rfl] at hc
        have := p.isLt
        omega

end HeadWitness

namespace PrefixWitness

private def sample : Args := ⟨.mainnet,0x2000, 0x2800⟩
private def sampleBase : Val := 0x58bba0
private def sampleSp : Val := 0x3008
private def sampleReturn : Val := 0x58c170
private def sampleMem : Mem := (((mkCodeMem sampleBase (bytes false)).writeSize .q (addr 0x2000) 24).writeSize .q (addr 0x2008) 128).writeSize .q sampleSp sampleReturn

private theorem sampleLoaded : bytesLoaded (bytes false) sampleBase sampleMem := by
  have h := mkCodeMem_bytesLoaded sampleBase (bytes false) (by decide) (by decide)
  refine ⟨h.1, fun k => ⟨(h.2 k).1, ?_⟩⟩
  unfold sampleMem
  have hi : k.val < 63 := k.isLt
  have high : 0x58bba0 ≤ (sampleBase + addr k.val).toNat := by
    rw [BitVec.toNat_add, show sampleBase.toNat = 0x58bba0 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show sampleSp = addr 0x3008 from rfl,
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits;decide) (sampleBase + addr k.val) (by unfold Within;omega)]
  exact (h.2 k).2

private def sampleEnv : Env := {
  base := sampleBase
  textSize := 63
  fetch := fetchAt (bytes false) (instrAt false) sampleBase
  loaded := bytesLoaded (bytes false) sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.view)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m a, (spec false).entry m a ∧ (machine false).admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, ?_, ?_⟩
  · change Entry sampleMem.read sample
    exact ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; decide,Or.inl (by decide)⟩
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
          change (p - sampleBase).toNat < 63 at hc
          rw [BitVec.toNat_sub, show sampleBase.toNat = 0x58bba0 from rfl] at hc
          have := p.isLt
          omega
        · intro h
          change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2010 at h
          omega
        · intro h
          change 0x2800 ≤ p.toNat ∧ p.toNat < 0x2818 at h
          omega
      · intro p hp hc
        change 0x2800 ≤ p.toNat ∧ p.toNat < 0x2818 at hp
        change (p - sampleBase).toNat < 63 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x58bba0 from rfl] at hc
        have := p.isLt
        omega

end PrefixWitness

theorem nonVacuity (forward : Bool) :
    ∃ e m a, (spec forward).entry m a ∧ (machine forward).admissible e m a := by
  cases forward
  · exact PrefixWitness.nonVacuity
  · exact HeadWitness.nonVacuity

end Lantern.Proofs.X86_64.RlpHeader
