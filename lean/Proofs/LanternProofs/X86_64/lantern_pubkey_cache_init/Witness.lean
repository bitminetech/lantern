import LanternProofs.X86_64.lantern_pubkey_cache_init.Complete
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Models.X86_64.lantern_pubkey_cache_init

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def sample (p : Preset) (f : Fork) (extent : Nat) : Args :=
  ⟨p, f, 0x2000, 0x100000000000, extent⟩

private def sampleMem (base : Val) (p : Preset) (n extent : Nat) : Mem :=
  (((mkCodeMem base (presetBytes p)).writeSize .q (addr 0x2000) (addr n)).writeSize .q (addr 0x100000000000)
    (addr extent)).writeSize .q (addr 0x3008) 0

private def sampleEnv (base : Val) (p : Preset) (n extent : Nat) : Env := {
  base := base
  textSize := 133
  fetch := fetchAt (presetBytes p) (instrAt p) base
  loaded := bytesLoaded (presetBytes p) base
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp 0x3008).set .rdi 0x2000).set .rsi 0x100000000000
           rip := base, flags := {}, mem := sampleMem base p n extent, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem hasVariant (p : Preset) (f : Fork) :
    ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p := by
  cases p <;> cases f <;> decide

private theorem writeSelf (m : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    u64At (m.writeSize .q (addr a) v).read a = v.toNat := by
  rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ hfit]

private theorem writeElsewhere (m : Mem) {a b : Nat} (v : Val) (hf : Fits a 8) (hb : Fits b 8)
    (hd : Apart a 8 b 8) : u64At (m.writeSize .q (addr a) v).read b = u64At m.read b := by
  apply SaturatingSub.u64At_of_sameBytes
  intro j hj
  apply writeSize_q_unchanged _ _ _ hf
  have hr : b + j < 2 ^ 64 := by unfold Fits at hb; omega
  unfold Within Apart at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  omega

private theorem sampleLoaded (base : Val) (p : Preset) (n extent : Nat)
    (hlo : 0x10000 ≤ base.toNat) (hhi : base.toNat ≤ 0x200000000) :
    bytesLoaded (presetBytes p) base (sampleMem base p n extent) := by
  have hlen := imageSize p
  have hf : base.toNat + (presetBytes p).size ≤ 2 ^ 64 := by omega
  have hc : base.toNat + (presetBytes p).size ≤ 2 ^ 47 := by omega
  obtain ⟨_, hread⟩ := mkCodeMem_bytesLoaded base (presetBytes p) hf hc
  refine ⟨hf, fun k => ⟨(hread k).1, ?_⟩⟩
  have hk := k.isLt
  let q := base + BitVec.ofNat 64 k.val
  have hq : q.toNat = base.toNat + k.val := by
    unfold q
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdiff (a : Nat) (h : a = 0x2000 ∨ a = 0x3008 ∨ a = 0x100000000000) : ¬Within a 8 q := by
    unfold Within
    rw [hq]
    rcases h with rfl | rfl | rfl <;> omega
  change (sampleMem base p n extent).read q = _
  unfold sampleMem
  rw [writeSize_q_unchanged _ 0x3008 0 (by unfold Fits; decide) q (hdiff _ (Or.inr (Or.inl rfl))),
    writeSize_q_unchanged _ 0x100000000000 (addr extent) (by unfold Fits; decide) q (hdiff _ (Or.inr (Or.inr rfl))),
    writeSize_q_unchanged _ 0x2000 (addr n) (by unfold Fits; decide) q (hdiff _ (Or.inl rfl))]
  exact (hread k).2

private theorem sampleCount (base : Val) (p : Preset) (n extent : Nat) (hn : n < 2 ^ 64) :
    u64At (sampleMem base p n extent).read 0x2000 = n := by
  unfold sampleMem
  rw [writeElsewhere _ _ (by unfold Fits; decide) (by unfold Fits; decide) (by right; decide : Apart 0x3008 8 0x2000 8),
    writeElsewhere _ _ (by unfold Fits; decide) (by unfold Fits; decide) (by right; decide : Apart 0x100000000000 8 0x2000 8),
    writeSelf _ _ _ (by unfold Fits; decide)]
  exact Nat.mod_eq_of_lt hn

private theorem sampleEntry (base : Val) (p : Preset) (f : Fork) (n extent : Nat)
    (hmin : 8 ≤ extent) (hmax : extent ≤ 2 ^ 32) :
    Entry (sampleMem base p n extent).read (sample p f extent) := by
  refine ⟨by change 0x2000 % 8 = 0; decide, by change Fits 0x2000 8; unfold Fits; decide,
    by change 0x100000000000 % 8 = 0; decide, ?_, hmin, by left; change 0x2000 + 8 ≤ 0x100000000000; decide, ?_⟩
  · change 0x100000000000 + extent ≤ 2 ^ 64
    omega
  · change u64At (sampleMem base p n extent).read 0x100000000000 = extent
    unfold sampleMem
    rw [writeElsewhere _ _ (by unfold Fits; decide) (by unfold Fits; decide) (by left; decide : Apart 0x3008 8 0x100000000000 8),
      writeSelf _ _ _ (by unfold Fits; decide)]
    exact Nat.mod_eq_of_lt (by omega : extent < 2 ^ 64)

private theorem sampleAdmitted (base : Val) (p : Preset) (f : Fork) (n extent : Nat)
    (hlo : 0x10000 ≤ base.toNat) (hhi : base.toNat ≤ 0x200000000)
    (hmax : extent ≤ 2 ^ 32) :
    admitted (sampleEnv base p n extent) (sampleMem base p n extent).read (sample p f extent) := by
  let e := sampleEnv base p n extent
  let m := sampleMem base p n extent
  let a := sample p f extent
  refine ⟨⟨hasVariant p f, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine ⟨trivial, sampleLoaded base p n extent hlo hhi, rfl, ?_, fun _ => rfl, by change 2 ≤ 6; decide,
    ?_, ?_, rfl, by change 0x3008 % 16 = 8; decide,
    by change 8 ≤ 0x3008 + 8 ∧ 0x3008 + 8 ≤ 2 ^ 64; decide, ?_, ?_, ?_,
    fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial,
    fun _ _ => ⟨trivial, trivial⟩⟩
  · change base = base + 0#64
    rw [BitVec.add_zero]
  · intro x hx
    simp only [argsList, sample, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => change i + 2 < 2 at hi; omega
  · change canonical (m.readSize .q (addr 0x3008)) = true
    have hzero : m.readSize .q (addr 0x3008) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [readSize_q_u64At _ _ _ (fun _ => rfl) (by unfold Fits; decide : Fits 0x3008 8)]
      unfold m sampleMem
      exact writeSelf _ 0x3008 0 (by unfold Fits; decide : Fits 0x3008 8)
    rw [hzero]
    decide
  · intro q h
    have hlow : stackLow (sampleEnv base p n extent) = 0x3008 := by
      unfold stackLow
      change 0x3008#64 + 8 - 8#64 = 0x3008#64
      bv_omega
    unfold stack at h
    rw [hlow] at h
    change (q - 0x3008#64).toNat < 8 at h
    rw [BitVec.toNat_sub] at h
    have hp := q.isLt
    rw [show (0x3008#64).toNat = 0x3008 from rfl] at h
    have hp' : 0x3008 ≤ q.toNat ∧ q.toNat < 0x3010 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      change (q - base).toNat < 133 at hc
      rw [BitVec.toNat_sub] at hc
      omega
    · intro hr
      change Within 0x2000 8 q ∨ Within 0x100000000000 8 q at hr
      unfold Within at hr
      omega
    · intro hw
      change Within 0x100000000000 extent q at hw
      unfold Within at hw
      omega
  · intro q hw hc
    change Within 0x100000000000 extent q at hw
    change (q - base).toNat < 133 at hc
    unfold Within at hw
    rw [BitVec.toNat_sub] at hc
    have hp := q.isLt
    omega

theorem placedWitness (base : Val) (p : Preset) (f : Fork) (n extent : Nat)
    (hlo : 0x10000 ≤ base.toNat) (hhi : base.toNat ≤ 0x200000000)
    (hn : n < 2 ^ 64) (hmin : 8 ≤ extent) (hmax : extent ≤ 2 ^ 32) :
    ∃ (e : Env) (m : Memory) (a : Args), e.base = base ∧ a.preset = p ∧ a.fork = f ∧
      u64At m a.validators = n ∧ a.extent = extent ∧ spec.entry m a ∧ machine.admissible e m a := by
  exact ⟨sampleEnv base p n extent, (sampleMem base p n extent).read, sample p f extent, rfl, rfl,
    rfl, sampleCount base p n extent hn, rfl, sampleEntry base p f n extent hmin hmax,
    sampleAdmitted base p f n extent hlo hhi hmax⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, _, he, ha⟩ := placedWitness 0x10000 .minimal .phase0 1 (2 ^ 26)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init
