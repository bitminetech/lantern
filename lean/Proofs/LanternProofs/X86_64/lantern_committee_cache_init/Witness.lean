import LanternProofs.X86_64.lantern_committee_cache_init.Program
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096

private def sample (p : Preset) (f : Fork) : Args := ⟨p, f, 0x2000, 0x4000, 20088⟩

def PlacementRange (b ret : Nat) : Prop :=
  0x9000 ≤ b ∧ b + 105 ≤ 2^47 ∧ ret < 2^47

def PlacementWitness (p : Preset) (f : Fork) (b ret : Nat) : Prop :=
  ∃ e m a, e.base.toNat = b ∧ e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) = addr ret ∧
    a.preset = p ∧ a.fork = f ∧ spec.entry m a ∧ machine.admissible e m a

private def sampleSp : Val := 0x3008
private def sampleCode (p : Preset) (b : Nat) : Mem := mkCodeMem (addr b) (presetBytes p)
private def sampleMem (p : Preset) (b ret : Nat) : Mem :=
  ((sampleCode p b).writeN sampleSp (addr ret) 8).writeN (addr 0x4000) (addr 20088) 8

private theorem sampleLoaded {p : Preset} {b ret : Nat} (hb : (addr b).toNat = b)
    (lo : 0x9000 ≤ b) (hi : b + 105 ≤ 2^47) :
    bytesLoaded (presetBytes p) (addr b) (sampleMem p b ret) := by
  obtain ⟨hfit, hwords⟩ := mkCodeMem_bytesLoaded (addr b) (presetBytes p)
    (by rw [hb, imageSize]; omega) (by rwa [hb, imageSize])
  refine ⟨hfit, fun k => ⟨(hwords k).1, ?_⟩⟩
  have hk : k.val < 105 := by simpa only [imageSize] using k.isLt
  have ha : (addr b + addr k.val).toNat = b + k.val := by
    rw [BitVec.toNat_add, hb]
    change (b + k.val % (2^64)) % (2^64) = b + k.val
    rw [Nat.mod_eq_of_lt (show k.val < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  change (((sampleCode p b).writeN (addr 0x3008) (addr ret) 8).writeN (addr 0x4000) (addr 20088) 8).read _ = _
  rw [writeN_read_outside_within _ _ 8 0x4000 (by decide), writeN_read_outside_within _ _ 8 0x3008 (by decide)]
  · exact (hwords k).2
  · unfold Within
    rw [ha]
    omega
  · unfold Within
    rw [ha]
    omega

private def sampleEnv (p : Preset) (f : Fork) (b ret : Nat) : Env := {
  base := (addr b)
  textSize := 105
  fetch := fetchAt (presetBytes p) (instrAt p) (addr b)
  loaded := bytesLoaded (presetBytes p) (addr b)
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr (sample p f).validators)).set .rsi (addr (sample p f).cache)
           rip := (addr b), flags := {}, mem := sampleMem p b ret, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 32
  entryOffset := 0
}

private theorem sampleReturn (p : Preset) (b ret : Nat) :
    (sampleMem p b ret).readSize .q sampleSp = addr ret := by
  let saved := (sampleCode p b).writeN sampleSp (addr ret) 8
  have fit : Fits 0x3008 8 := by unfold Fits; decide
  have read : u64At (sampleMem p b ret).read 0x3008 = (addr ret).toNat := by
    rw [← readLE_write8 (sampleCode p b) 0x3008 (addr ret) fit]
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    change (saved.writeN (addr 0x4000) (addr 20088) 8).read (addr (0x3008 + j)) = _
    apply writeN_read_outside_within _ _ 8 0x4000 (by decide)
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  change (sampleMem p b ret).readSize .q (addr 0x3008) = _
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit, read]
  exact BitVec.ofNat_toNat 64 _

theorem nonVacuityAt (p : Preset) (f : Fork) (b ret : Nat) (h : PlacementRange b ret) :
    PlacementWitness p f b ret := by
  obtain ⟨lo, hi, hret⟩ := h
  have hb : (addr b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreturn := sampleReturn p b ret
  refine ⟨sampleEnv p f b ret, (sampleMem p b ret).read, sample p f, hb, hreturn, rfl, rfl, ?_, ?_⟩
  · change 0x2000 % 8 = 0 ∧ Fits 0x2000 8 ∧ 0x4000 % 8 = 0 ∧ 8 ≤ 20088 ∧
      Fits 0x4000 20088 ∧ Apart 0x4000 20088 0x2000 8 ∧
      u64At (sampleMem p b ret).read 0x4000 = 20088
    refine ⟨by decide, by unfold Fits; decide, by decide, by decide, by unfold Fits; decide,
      by unfold Apart; decide, ?_⟩
    change readLE (((sampleCode p b).writeN sampleSp (addr ret) 8).writeN (addr 0x4000) (addr 20088) 8).read 0x4000 8 = 20088
    rw [readLE_write8 _ _ _ (by unfold Fits; decide : Fits 0x4000 8)]
    rfl
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · refine ⟨⟨none, p, some f, if p = .mainnet then 0 else 1⟩, ?_, rfl, rfl, ?_⟩
      · cases p <;> cases f <;> decide
      · cases p <;> rfl
    · refine ⟨trivial, sampleLoaded hb lo hi, rfl, by change addr b = addr b + 0; simp,
        fun _ => rfl, by change 2 ≤ 6; decide, ?_, ?_, rfl, by change 0x3008 % 16 = 8; decide,
        by change 32 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2^64; decide, ?_, ?_, ?_,
        fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
        fun _ _ => ⟨trivial, trivial⟩⟩
      · intro q hq
        simp [argsList, sample] at hq
        rcases hq with rfl | rfl <;> decide
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => simp [argsList] at hi; omega
      · change canonical ((sampleMem p b ret).readSize .q sampleSp) = true
        rw [hreturn]
        unfold canonical
        have hn : (addr ret).toNat = ret := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hz : addr ret >>> 47 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero, hn]
          exact Nat.div_eq_of_lt hret
        simp [hz]
      · intro q hp
        have hlow : stackLow (sampleEnv p f b ret) = 0x2ff0#64 := by
          change sampleSp + 8 - 32 = 0x2ff0#64
          rfl
        unfold stack at hp
        rw [hlow] at hp
        change (q - 0x2ff0#64).toNat < 32 at hp
        rw [BitVec.toNat_sub, show (0x2ff0#64).toNat = 0x2ff0 from rfl] at hp
        have hp' : 0x2ff0 ≤ q.toNat ∧ q.toNat < 0x3010 := by have := q.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (q - (addr b)).toNat < 105 at hc
          rw [BitVec.toNat_sub, hb] at hc
          have := q.isLt
          omega
        · intro h
          rcases h with hw | hw
          · change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2008 at hw
            omega
          · change 0x4000 ≤ q.toNat ∧ q.toNat < 0x4008 at hw
            omega
        · intro hw
          change 0x4000 ≤ q.toNat ∧ q.toNat < 0x4000 + 20088 at hw
          omega
      · intro q hp hc
        change 0x4000 ≤ q.toNat ∧ q.toNat < 0x4000 + 20088 at hp
        change (q - (addr b)).toNat < 105 at hc
        rw [BitVec.toNat_sub, hb] at hc
        have := q.isLt
        omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, he, ha⟩ := nonVacuityAt .minimal .phase0 0x4bf4e0 0x47e605 (by unfold PlacementRange; decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_committee_cache_init
