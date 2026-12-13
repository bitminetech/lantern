import LanternProofs.ARM64.lantern_committee_cache_init.Program
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open lantern_committee_cache_size (mkEvent r)

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

private def sample (p : Preset) (f : Fork) : Args := ⟨p, f, 0x2000, 0x4000, 20088⟩

def PlacementRange (base : Nat) : Prop :=
  0x9000 ≤ base ∧ base % 4 = 0 ∧ base + 112 ≤ 2^64

def PlacementWitness (p : Preset) (f : Fork) (b ret : Nat) : Prop :=
  ∃ e m a, e.base.toNat = b ∧ e.state.readReg64 (r 30) = addr ret ∧ a.preset = p ∧ a.fork = f ∧
    spec.entry m a ∧ machine.admissible e m a

private def sampleSp : BitVec 64 := 0x3000
private def sampleProg (p : Preset) (b : Nat) : Program := Program.ofWords (addr b) (presetWords p).toList
private def sampleData : Lantern.Reference.Memory := writeWord (fun _ => 0) 0x4000 20088
private def sampleMem (p : Preset) (b : Nat) : Arm64.Memory :=
  { cells := fun q =>
      (mkCodeMem (addr b) (sampleProg p b)).cells q |>.orElse (fun _ => some (some Perm.rw, sampleData q)) }
private def sampleEnv (p : Preset) (f : Fork) (b ret : Nat) : Env :=
  { state := { regs := { regs := fun k => if k = 0#5 then addr (sample p f).validators else
                 if k = 1#5 then addr (sample p f).cache else if k = 30#5 then (addr ret) else 0#64 }
               sp := sampleSp, pc := (addr b), mem := sampleMem p b, status := .Running }
    prog := sampleProg p b, base := (addr b), textBytes := 112, calleeName := fun _ => ""
    mkEvent := mkEvent, stackBytes := 32, entryOffset := 0 }

private theorem samplePermission {p : Preset} {f : Fork} {b ret : Nat} (q : Lantern.Reference.Address)
    (h : ¬image (sampleEnv p f b ret) q) :
    (sampleMem p b).canRead q 1 = true ∧ (sampleMem p b).canWrite q 1 = true := by
  have he : (mkCodeMem (addr b) (sampleProg p b)).cells q = none := by
    have hn : ¬((addr b).toNat ≤ q.toNat ∧ q.toNat < (addr b).toNat + (sampleProg p b).code.length) := by
      have hlen : (sampleProg p b).code.length = 112 := by
        simp [sampleProg, ofWords_code_length, wordCount]
      rw [hlen]
      exact h
    simp only [mkCodeMem, hn, dite_false]
  have hz : (sampleMem p b).cells q = some (some Perm.rw, sampleData q) := by simp [sampleMem, he]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hz, Perm.rw]
  exact ⟨rfl, rfl, rfl⟩

theorem nonVacuityAt (p : Preset) (f : Fork) (b ret : Nat) (h : PlacementRange b) :
    PlacementWitness p f b ret := by
  obtain ⟨lo, algn, fit⟩ := h
  have hb : (addr b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sampleEnv p f b ret, (sampleMem p b).read8, sample p f, hb, rfl, rfl, rfl, ?_, ?_⟩
  · change 8192 % 8 = 0 ∧ Fits 8192 8 ∧ 16384 % 8 = 0 ∧ 8 ≤ 20088 ∧ Fits 16384 20088 ∧
      Apart 16384 20088 8192 8 ∧ u64At (sampleMem p b).read8 16384 = 20088
    refine ⟨by decide, by unfold Fits; decide, by decide, by decide, by unfold Fits; decide, by unfold Apart; decide, ?_⟩
    rw [← show u64At sampleData 16384 = 20088 by decide]
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hq : (addr (16384 + j)).toNat = 16384 + j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ho : ¬((addr b).toNat ≤ (addr (16384 + j)).toNat ∧
        (addr (16384 + j)).toNat < (addr b).toNat + (sampleProg p b).code.length) := by
      rw [hb, hq]
      omega
    simp only [Arm64.Memory.read8, sampleMem, mkCodeMem, ho, dite_false]
    rfl
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩, ?_⟩
    · refine ⟨⟨none, p, some f, if p = .mainnet then 0 else 1⟩, ?_, rfl, rfl, ?_⟩
      · cases p <;> cases f <;> decide
      · cases p <;> rfl
    · refine ⟨?_, ?_, rfl, by change addr b = addr b + 0; simp, fun _ => rfl, by change 2 ≤ 8; decide, ?_, ?_, by change 0x3000 % 16 = 0; decide, rfl,
        by change 32 ≤ 0x3000; decide, ?_, ?_, ?_, ?_, ?_⟩
      · change (sampleProg p b).CodeLoaded (sampleMem p b)
        have H : (sampleProg p b).CodeLoaded (mkCodeMem (addr b) (sampleProg p b)) :=
          mkCodeMem_codeLoaded (addr b) (presetWords p) (by rwa [hb]) (by simpa only [hb, wordCount] using fit)
        rw [Program.CodeLoaded] at H ⊢
        refine ⟨H.1, H.2.1, fun i hi => ?_⟩
        let q := (sampleProg p b).base + addr i
        have hp := (H.2.2 i hi).2.1
        have he : (sampleMem p b).cells q = (mkCodeMem (addr b) (sampleProg p b)).cells q := by
          have hc : (mkCodeMem (addr b) (sampleProg p b)).cells q ≠ none := by
            intro hc
            change (mkCodeMem (addr b) (sampleProg p b)).perm q = some Perm.rx at hp
            simp [Arm64.Memory.perm, hc] at hp
          cases hh : (mkCodeMem (addr b) (sampleProg p b)).cells q with
          | none => contradiction
          | some x => simp [sampleMem, hh]
        obtain ⟨r, perm, n⟩ := H.2.2 i hi
        change (sampleMem p b).read8 q = (sampleProg p b).code[i] ∧ (sampleMem p b).perm q = some Perm.rx ∧
          (sampleMem p b).isLazyFree q = false
        change (mkCodeMem (addr b) (sampleProg p b)).read8 q = (sampleProg p b).code[i] at r
        change (mkCodeMem (addr b) (sampleProg p b)).perm q = some Perm.rx at perm
        change (mkCodeMem (addr b) (sampleProg p b)).isLazyFree q = false at n
        exact ⟨by simpa only [Arm64.Memory.read8, he] using r,
          by simpa only [Arm64.Memory.perm, he] using perm,
          by simpa only [Arm64.Memory.isLazyFree, he] using n⟩
      · change (addr b).toNat + 112 ≤ 2^64
        rwa [hb]
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => simp [argsList] at hi; omega
      · intro q hq
        simp [argsList, sample] at hq
        rcases hq with rfl | rfl <;> decide
      · intro q hs
        change 12288 - 32 ≤ q.toNat ∧ q.toNat < 12288 at hs
        change ¬Within (addr b).toNat 112 q ∧ ¬(Within 8192 8 q ∨ Within 16384 8 q) ∧ ¬Within 16384 20088 q
        rw [hb]
        unfold Within
        omega
      · intro q hq
        change Within 16384 20088 q at hq
        change ¬Within (addr b).toNat 112 q
        rw [hb]
        unfold Within at *
        omega
      · intro q hs
        apply samplePermission (f := f) (ret := ret)
        change 12288 - 32 ≤ q.toNat ∧ q.toNat < 12288 at hs
        change ¬Within (addr b).toNat 112 q
        rw [hb]
        unfold Within
        omega
      · intro q hs
        apply (samplePermission (f := f) (ret := ret) q ?_).1
        change Within 8192 8 q ∨ Within 16384 8 q at hs
        change ¬Within (addr b).toNat 112 q
        rw [hb]
        unfold Within at *
        rcases hs with hs | hs <;> omega
      · intro q hs
        apply samplePermission (f := f) (ret := ret)
        change Within 16384 20088 q at hs
        change ¬Within (addr b).toNat 112 q
        rw [hb]
        unfold Within at *
        omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, he, ha⟩ := nonVacuityAt .minimal .phase0 0x478420 0x438cf0 (by unfold PlacementRange; decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.ARM64.lantern_committee_cache_init
