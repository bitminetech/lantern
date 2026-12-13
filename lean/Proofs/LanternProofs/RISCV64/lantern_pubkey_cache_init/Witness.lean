import LanternProofs.RISCV64.lantern_pubkey_cache_init.Flow
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_init
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (wordIn)

set_option maxRecDepth 6000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

private def sample (p : Preset) (f : Fork) (extent : Nat) : Args :=
  ⟨p, f, 0x80002000, 0xa0000000, extent⟩

private def sampleCode (base : Addr) (p : Preset) : Reference.Memory := fun q =>
  if Within base.toNat 168 q then linkedByte p (q.toNat - base.toNat) else 0

private def sampleCount (base : Addr) (p : Preset) (n : Nat) : Reference.Memory :=
  store64Mem (sampleCode base p) (addr 0x80002000) (addr n)

private def sampleMem (base : Addr) (p : Preset) (n extent : Nat) : Reference.Memory :=
  store64Mem (sampleCount base p n) (addr 0xa0000000) (addr extent)

private def samplePerm (extent : Nat) (q : Addr) (n : Nat) : Bool :=
  decide (0x80002000 ≤ q.toNat ∧ q.toNat + n ≤ 0xa0000000 + extent)

private def sampleAddresses (extent : Nat) :=
  List.range' 0x80002000 (0xa0000000 + extent - 0x80002000)

private def sampleCpu (base : Addr) (p : Preset) (n extent : Nat) : CPU :=
  ⟨base, fun r => if r = 1 then addr 0x80004000 else if r = 2 then addr 0x80005000
      else if r = 10 then addr 0x80002000 else if r = 11 then addr 0xa0000000 else 0,
    sampleMem base p n extent⟩

private def sampleRam (base : Addr) (p : Preset) (n extent : Nat) :=
  Std.ExtHashMap.ofList ((sampleAddresses extent).map fun q => (q, sampleMem base p n extent (addr q)))

private def sampleSail (base : Addr) (p : Preset) (n extent : Nat) : SailMachine :=
  scalarStateInit base (sampleCpu base p n extent).regs (sampleRam base p n extent)

private def sampleEnv (base : Addr) (p : Preset) (n extent : Nat) : Env :=
  let mem := sampleMem base p n extent
  let sail := sampleSail base p n extent
  let cpu := sampleCpu base p n extent
  let perm := samplePerm extent
  ⟨sail, cpu, base, 168, 0, 0, fun _ => "", StateAgrees perm sail cpu, ScalarBoard sail,
    Placed perm p base mem, (∀ q, Within base.toNat 168 q → perm q 1 = true), perm, perm, SailWalk perm⟩

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem sampleAgreement (base : Addr) (p : Preset) (n extent : Nat) :
    RAMAgrees (samplePerm extent) (sampleMem base p n extent) (sampleSail base p n extent) := by
  intro q hq
  have range : 0x80002000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0xa0000000 + extent := decide_eq_true_eq.mp hq
  have entry : q.toNat ∈ sampleAddresses extent :=
    List.mem_range'.mpr ⟨q.toNat - 0x80002000, by omega, by omega⟩
  have kv : (q.toNat, sampleMem base p n extent q) ∈
      (sampleAddresses extent).map (fun j => (j, sampleMem base p n extent (addr j))) :=
    List.mem_map.mpr ⟨q.toNat, entry, by simp [addr]⟩
  have pair : ((sampleAddresses extent).map (fun j => (j, sampleMem base p n extent (addr j)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact rangePairwise _ _
  change (sampleRam base p n extent)[q.toNat]? = some (sampleMem base p n extent q)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true q.toNat) pair kv

private theorem sampleVariant (p : Preset) (f : Fork) :
    ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p := by
  have h : ∀ v : Variant, v ∈ variants → imageBytes v.imageIdx = presetBytes v.preset := variantBytes
  have hv : ∃ v ∈ variants, v.preset = p ∧ v.fork = some f := by cases p <;> cases f <;> decide
  obtain ⟨v, hv, hp, hf⟩ := hv
  exact ⟨v, hv, hp, hf, hp ▸ h v hv⟩

theorem placedWitness (base : Addr) (p : Preset) (f : Fork) (n extent : Nat)
    (low : 0x80100000 ≤ base.toNat) (high : base.toNat ≤ 0x90000000) (align : base.toNat % 4 = 0)
    (nFit : n < 2 ^ 64) (extentMin : 8 ≤ extent) (extentMax : extent ≤ 0x40000000) :
    ∃ e m a, e.base = base ∧ a.preset = p ∧ a.fork = f ∧
      u64At m a.validators = n ∧ a.extent = extent ∧ spec.entry m a ∧ machine.admissible e m a := by
  let e := sampleEnv base p n extent
  let m := sampleMem base p n extent
  let a := sample p f extent
  have valFit : Fits 0x80002000 8 := by unfold Fits; decide
  have headerFit : Fits 0xa0000000 8 := by unfold Fits; decide
  have hcode : BytesLoaded p base m := by
    intro i hi
    have hpc : (base + addr i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have noHead : ¬Within 0xa0000000 8 (base + addr i) := by unfold Within; rw [hpc]; omega
    have noVal : ¬Within 0x80002000 8 (base + addr i) := by unfold Within; rw [hpc]; omega
    have inCode : Within base.toNat 168 (base + addr i) := by unfold Within; rw [hpc]; omega
    change store64Mem (sampleCount base p n) (addr 0xa0000000) (addr extent) (base + addr i) = _
    rw [store64Mem_outside _ _ _ headerFit _ noHead]
    unfold sampleCount
    rw [store64Mem_outside _ _ _ valFit _ noVal]
    simp only [sampleCode, inCode, ite_true, hpc, Nat.add_sub_cancel_left]
  have cap : u64At m 0xa0000000 = extent := by
    change u64At (store64Mem _ (addr 0xa0000000) (addr extent)) _ = _
    rw [u64At_store64Mem _ _ _ headerFit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have cnt : u64At m 0x80002000 = n := by
    have same : u64At m 0x80002000 = u64At (sampleCount base p n) 0x80002000 := by
      apply SaturatingSub.u64At_of_sameBytes
      intro j hj
      have hin : Within 0x80002000 8 (addr (0x80002000 + j)) := by
        change Within 0x80002000 8 (BitVec.ofNat 64 (0x80002000 + j))
        rw [BitVec.ofNat_add]
        exact wordIn valFit hj
      have hno : ¬Within 0xa0000000 8 (addr (0x80002000 + j)) := by
        unfold Within at hin ⊢
        omega
      change store64Mem (sampleCount base p n) (addr 0xa0000000) (addr extent) _ = _
      exact store64Mem_outside _ _ _ headerFit _ hno
    rw [same, sampleCount, u64At_store64Mem _ _ _ valFit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit]
  have perm (q : Addr) (h₁ : 0x80002000 ≤ q.toNat) (h₂ : q.toNat < 0xa0000000 + extent) :
      samplePerm extent q 1 = true := decide_eq_true (by omega)
  have hImage (q : Addr) (hq : Within base.toNat 168 q) : samplePerm extent q 1 = true := by
    unfold Within at hq
    exact perm q (by omega) (by omega)
  refine ⟨e, m, a, rfl, rfl, rfl, cnt, rfl, ?_, ?_⟩
  · change Entry m a
    refine ⟨by change 0x80002000 % 8 = 0; decide, valFit, by change 0xa0000000 % 8 = 0; decide, ?_, extentMin, ?_, cap⟩
    · change Fits 0xa0000000 extent
      unfold Fits
      omega
    · change Apart 0x80002000 8 0xa0000000 extent
      unfold Apart
      exact Or.inl (by decide)
  · refine ⟨⟨sampleVariant p f, rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (sampleCpu base p n extent) _, sampleAgreement base p n extent⟩
        placed := ⟨⟨by omega, by omega⟩, align, hcode, hImage⟩
        imageRead := hImage
        memory := fun _ => rfl
        pc := by change base = base + addr 0; rw [show addr 0 = 0#64 from rfl, BitVec.add_zero]
        argCount := by change 2 ≤ 8; decide
        argRegs := ?_
        argFit := by change ∀ x ∈ [0x80002000, 0xa0000000], x < 2 ^ 64; decide
        spAligned := by change 0x80005000 % 16 = 0; decide
        stackBound := rfl
        stackRAM := by change 0x80000000 ≤ 0x80005000 ∧ 0x80005000 ≤ 0x100000000; decide
        raEven := by change 0x80004000 % 2 = 0; decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · have h : 0x80002000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0xa0000000 + extent := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80005000 - 0 ≤ q.toNat ∧ q.toNat < 0x80005000 at hq
      omega
    · intro q hw hi
      change Within 0xa0000000 extent q at hw
      change Within base.toNat 168 q at hi
      unfold Within at *
      omega
    · intro q hq
      change 0x80005000 - 0 ≤ q.toNat ∧ q.toNat < 0x80005000 at hq
      omega
    · intro q hq
      change Within 0x80002000 8 q ∨ Within 0xa0000000 8 q at hq
      unfold Within at hq
      exact perm q (by omega) (by omega)
    · intro q hq
      change Within 0xa0000000 extent q at hq
      unfold Within at hq
      exact ⟨perm q (by omega) (by omega), perm q (by omega) (by omega)⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, _, he, ha⟩ := placedWitness 0x80100000 .minimal .phase0 1 (2 ^ 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
