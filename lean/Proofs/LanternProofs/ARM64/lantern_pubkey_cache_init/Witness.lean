import LanternProofs.ARM64.lantern_pubkey_cache_init.Replay
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Models.ARM64.lantern_pubkey_cache_init
open lantern_pubkey_cache_size (Addr BytesRelation wordWrite canRead_of_perm_mono canWrite_of_perm_eq)

set_option maxHeartbeats 4000000

private def sample (p : Preset) (f : Fork) (extent : Nat) : Args := ⟨p, f, 0x2000, 0x100000000000, extent⟩

private def sampleProg (base : Addr) (p : Preset) : Program := .ofWords base (presetWords p).toList

private def samplePrim (base : Addr) (p : Preset) : Arm64.Memory := {
  cells := fun q => if base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + 156 then
    some (some Perm.rx, (sampleProg base p).code[(q - base).toNat]!)
  else some (some Perm.rw, 0)
}

private def sampleCountMem (base : Addr) (p : Preset) (n : Nat) :=
  (samplePrim base p).write64 (addr 0x2000) (addr n)

private def sampleMem (base : Addr) (p : Preset) (n extent : Nat) :=
  (sampleCountMem base p n).write64 (addr 0x100000000000) (addr extent)

private def sampleEnv (base : Addr) (p : Preset) (n extent : Nat) : Env := {
  state := {
    pc := base
    sp := 0x3000
    regs := (RegFile.empty.write 0 (addr 0x2000)).write 1 (addr 0x100000000000)
    mem := sampleMem base p n extent
    status := .Running }
  prog := sampleProg base p
  base := base
  textBytes := 156
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem hasVariant (p : Preset) (f : Fork) :
    ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageWords v.imageIdx = presetWords p := by
  cases p <;> cases f <;> decide

private theorem primLoaded (base : Addr) (p : Preset) (hal : base.toNat % 4 = 0)
    (hhi : base.toNat ≤ 0x200000000) : (sampleProg base p).CodeLoaded (samplePrim base p) := by
  have hlen : (sampleProg base p).code.length = 156 := by
    unfold sampleProg
    rw [ofWords_code_length, Array.length_toList, wordsSize]
  unfold Program.CodeLoaded
  refine ⟨hal, ?_, ?_⟩
  · change base.toNat + (sampleProg base p).code.length ≤ 2 ^ 64
    omega
  · intro i hi
    have hni : i < 156 := by omega
    have hp : (base + addr i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hi' : (base + addr i - base).toNat = i := by
      rw [show base + addr i - base = addr i by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc : (samplePrim base p).cells (base + addr i) =
        some (some Perm.rx, (sampleProg base p).code[i]) := by
      simp only [samplePrim, hp, hi']
      rw [ite_eq_left (by omega : base.toNat ≤ base.toNat + i ∧ base.toNat + i < base.toNat + 156),
        getElem!_pos (sampleProg base p).code i hi]
    change (samplePrim base p).read8 (base + addr i) = _ ∧
      (samplePrim base p).perm (base + addr i) = some Perm.rx ∧
        (samplePrim base p).isLazyFree (base + addr i) = false
    simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private def dataWords (q : Addr) : Prop := Within 0x2000 8 q ∨ Within 0x100000000000 8 q

private theorem sampleWrites (base : Addr) (p : Preset) (n extent : Nat) :
    BytesRelation (samplePrim base p) (sampleMem base p n extent) dataWords := by
  have h1 : BytesRelation (samplePrim base p) (sampleCountMem base p n) (Within 0x2000 8) :=
    wordWrite _ (addr 0x2000) (by unfold Fits; decide) (addr n)
  have h2 : BytesRelation (sampleCountMem base p n) (sampleMem base p n extent) (Within 0x100000000000 8) :=
    wordWrite _ (addr 0x100000000000) (by unfold Fits; decide) (addr extent)
  exact (h1.mono (fun _ h => .inl h)).trans (h2.mono (fun _ h => .inr h))

private theorem samplePerm (base : Addr) (p : Preset) (n extent : Nat) (q : Addr)
    (hq : ¬Within base.toNat 156 q) :
    (sampleMem base p n extent).canRead q 1 = true ∧ (sampleMem base p n extent).canWrite q 1 = true := by
  have hc : (samplePrim base p).cells q = some (some Perm.rw, 0#8) := by
    unfold samplePrim
    exact ite_eq_right hq
  have before : (samplePrim base p).canRead q 1 = true ∧ (samplePrim base p).canWrite q 1 = true := by
    simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
    exact ⟨rfl, rfl⟩
  have w := sampleWrites base p n extent
  exact ⟨canRead_of_perm_mono w.perm w.lazy _ _ before.1, (canWrite_of_perm_eq w.perm _ _).trans before.2⟩

private theorem sampleCount (base : Addr) (p : Preset) (n extent : Nat) (hn : n < 2 ^ 64) :
    u64At (sampleMem base p n extent).read8 0x2000 = n := by
  have same : u64At (sampleMem base p n extent).read8 0x2000 =
      u64At (sampleCountMem base p n).read8 0x2000 := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    change ((sampleCountMem base p n).write64 (addr 0x100000000000) (addr extent)).read8 _ = _
    apply read8_write64_outside _ _ (by unfold Fits; decide) _
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [same]
  exact (readLE_write64 _ _ _ (by unfold Fits; decide : Fits 0x2000 8)).trans (Nat.mod_eq_of_lt hn)

theorem placedWitness (base : Addr) (p : Preset) (f : Fork) (n extent : Nat)
    (hlo : 0x10000 ≤ base.toNat) (hhi : base.toNat ≤ 0x200000000) (hal : base.toNat % 4 = 0)
    (hn : n < 2 ^ 64) (hmin : 8 ≤ extent) (hmax : extent ≤ 2 ^ 32) :
    ∃ (e : Env) (m : Reference.Memory) (a : Args), e.base = base ∧ a.preset = p ∧ a.fork = f ∧
      u64At m a.validators = n ∧ a.extent = extent ∧ spec.entry m a ∧ machine.admissible e m a := by
  let e := sampleEnv base p n extent
  let a := sample p f extent
  let m := (sampleMem base p n extent).read8
  have fits : base.toNat + 156 ≤ 2 ^ 64 := by omega
  have matchp : Match e p f := ⟨hasVariant p f, rfl, rfl, rfl, rfl⟩
  have away {q : Addr} (h : dataWords q) : ¬Within base.toNat 156 q := by
    unfold dataWords Within at *
    rcases h with h | h <;> omega
  refine ⟨e, m, a, rfl, rfl, rfl, sampleCount base p n extent hn, rfl, ?_, matchp, ?_⟩
  · refine ⟨by change 0x2000 % 8 = 0; decide, by change 0x2000 + 8 ≤ 2 ^ 64; decide,
      by change 0x100000000000 % 8 = 0; decide, ?_, hmin, ?_, ?_⟩
    · change 0x100000000000 + extent ≤ 2 ^ 64
      omega
    · left
      change 0x2000 + 8 ≤ 0x100000000000
      decide
    · exact (readLE_write64 _ _ _ (by change 0x100000000000 + 8 ≤ 2 ^ 64; decide)).trans
        (Nat.mod_eq_of_lt (by omega : extent < 2 ^ 64))
  · refine {
      loaded := storesPreserveCode (sampleWrites base p n extent) matchp fits (fun _ h => away h)
        (primLoaded base p hal hhi)
      placed := fits
      running := rfl
      pc := ?_
      memory := fun _ => rfl
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x3000 % 16 = 0; decide
      stackBytes := rfl
      stackRoom := Nat.zero_le _
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
    · change base = base + 0#64
      rw [BitVec.add_zero]
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | i + 2 => change i + 2 < 2 at hi; omega
    · intro arg harg
      have hh : arg = 0x2000 ∨ arg = 0x100000000000 := by
        simpa only [a, sample, argsList, List.mem_cons, List.not_mem_nil, or_false] using harg
      rcases hh with rfl | rfl <;> decide
    · intro q h
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at h
      omega
    · intro q h hi
      change Within 0x100000000000 extent q at h
      change Within base.toNat 156 q at hi
      unfold Within at *
      omega
    · intro q h
      change 0x3000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000 at h
      omega
    · intro q h
      exact (samplePerm base p n extent q (away h)).1
    · intro q h
      change Within 0x100000000000 extent q at h
      apply samplePerm
      intro hi
      unfold Within at *
      omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, _, he, ha⟩ := placedWitness 0x10000 .minimal .phase0 1 (2 ^ 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
