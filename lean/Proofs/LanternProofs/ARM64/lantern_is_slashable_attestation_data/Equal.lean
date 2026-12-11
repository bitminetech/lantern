import LanternReference.IsSlashableAttestationData
import LanternModels.ARM64.lantern_is_slashable_attestation_dataImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_slashable_attestation_data` on ARM64 (`Armv8.0-A`, AAPCS64),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8 across all 8 forks and both presets
(`mainnet`, `minimal`).
-/
namespace Lantern.ARM64.lantern_is_slashable_attestation_data

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_slashable_attestation_data
open Lantern.Reference
open Lantern.Reference.IsSlashableAttestationData
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsSlashableAttestationData.spec
abbrev argsList := Lantern.Reference.IsSlashableAttestationData.argsList

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

/-! ## Concrete instructions & decodes -/

private def i0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
private def i1  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0
private def i2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 4#5) .UXTX 0)
private def i3  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.RegOffset (.gpr 1#5) (.gpr 4#5) .UXTX 0)
private def i4  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 6#5) .LSL 0
private def i5  : Arm64.Instr := .bCond .NE 0x14#64
private def i6  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 8#12 false
private def i7  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x80#12 false
private def i8  : Arm64.Instr := .bCond .CC 0xffffffffffffffe8#64
private def i9  : Arm64.Instr := .b 0x1c#64
private def i10 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x58#64)
private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 1#5) 0x58#64)
private def i12 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 6#5) .LSL 0
private def i13 : Arm64.Instr := .bCond .NE 0xc#64
private def i14 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 1#16 0
private def i15 : Arm64.Instr := .b 0x24#64
private def i16 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x30#64)
private def i17 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 1#5) 0x30#64)
private def i18 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 6#5) .LSL 0
private def i19 : Arm64.Instr := .bCond .CS 0x14#64
private def i20 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 0x58#64)
private def i21 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x58#64)
private def i22 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 6#5) .LSL 0
private def i23 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .CS
private def i24 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
private def i25 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i26 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15 : Arm64.decode words0[15] = some i15 := by decide
private theorem dec16 : Arm64.decode words0[16] = some i16 := by decide
private theorem dec17 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18 : Arm64.decode words0[18] = some i18 := by decide
private theorem dec19 : Arm64.decode words0[19] = some i19 := by decide
private theorem dec20 : Arm64.decode words0[20] = some i20 := by decide
private theorem dec21 : Arm64.decode words0[21] = some i21 := by decide
private theorem dec22 : Arm64.decode words0[22] = some i22 := by decide
private theorem dec23 : Arm64.decode words0[23] = some i23 := by decide
private theorem dec24 : Arm64.decode words0[24] = some i24 := by decide
private theorem dec25 : Arm64.decode words0[25] = some i25 := by decide
private theorem dec26 : Arm64.decode words0[26] = some i26 := by decide

private theorem words0_size : words0.size = 27 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 126

/-! ## Raw reads & exact step model -/

private def rawRead8 (a : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr a + BitVec.ofNat 64 j

private theorem rawRead8_within {base off total : Nat} (hfit : Fits base total)
    (hoff : off + 8 ≤ total) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 (base + off)) : Within base total p := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  exact ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
         by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

private theorem rawRead8_mem_within {a : Nat} (hfit : Fits a 8) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 a) : Within a 8 p := by
  simpa using rawRead8_within hfit (off := 0) (by omega) hp

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | k, r + 1 =>
    rawRead8 (a.data1 + 8 * k) ++ rawRead8 (a.data2 + 8 * k) ++
      if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
        loopRawReads m a (k + 1) r
      else []

private def tail3RawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  rawRead8 (a.data1 + 0x30) ++ rawRead8 (a.data2 + 0x30) ++
    if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then
      rawRead8 (a.data2 + 0x58) ++ rawRead8 (a.data1 + 0x58)
    else []

private def postRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  if wordsEqual m a.data1 a.data2 then tail3RawReads m a
  else
    rawRead8 (a.data1 + 0x58) ++ rawRead8 (a.data2 + 0x58) ++
      if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then []
      else tail3RawReads m a

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  loopRawReads m a 0 16 ++ postRawReads m a

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | k, r + 1 =>
    if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
      if r = 0 then 8 else 7 + loopSteps m a (k + 1) r
    else 4

private def tail3Steps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then 8 else 4

private def postSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if wordsEqual m a.data1 a.data2 then tail3Steps m a
  else if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then 6
  else 4 + tail3Steps m a

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  2 + loopSteps m a 0 16 + postSteps m a + 3

private theorem within_add_off {base off total j : Nat} (hfit : Fits base total)
    (hoff : off + 8 ≤ total) (hj : j < 8) : Within base total (addr (base + off + j)) := by
  unfold Fits at hfit; unfold Within addr
  have hlt : base + off + j < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_128 {base off j : Nat} (hfit : Fits base 128)
    (hoff : off + 8 ≤ 128) (hj : j < 8) :
    Within base ATTESTATION_DATA_BYTES (addr (base + off + j)) := by
  change Within base 128 (addr (base + off + j))
  exact within_add_off hfit hoff hj

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (x : Nat) :
    ∀ w, (∀ i < w, m₁ (addr (x + i)) = m₂ (addr (x + i))) → readLE m₁ x w = readLE m₂ x w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : byteAt m₁ x = byteAt m₂ x := by
      unfold byteAt; rw [show x = x + 0 by rfl, h 0 (Nat.zero_lt_succ w)]
    have hrest : readLE m₁ (x + 1) w = readLE m₂ (x + 1) w := by
      apply readLE_congr_mem m₁ m₂ (x + 1) w
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    simp only [readLE, h0, hrest]

private theorem u64At_congr_within {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {base : Nat} (hbase : base = a.data1 ∨ base = a.data2) (hfit : Fits base 128)
    {off : Nat} (hoff : off + 8 ≤ 128) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  apply readLE_congr_mem
  intro i hi
  have hwin : Within base 128 (addr (base + off + i)) := within_add_off hfit hoff hi
  exact hagree (addr (base + off + i)) (by rcases hbase with rfl | rfl; exact Or.inl hwin; exact Or.inr hwin)

private theorem loopRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopRawReads m₁ a k r = loopRawReads m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopRawReads, hu1, hu2]
    split
    · rw [loopRawReads_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem loopSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopSteps m₁ a k r = loopSteps m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopSteps, hu1, hu2]
    split
    · rw [loopSteps_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem wordsEqual_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    wordsEqual m₁ a.data1 a.data2 = wordsEqual m₂ a.data1 a.data2 := by
  apply Bool.eq_iff_iff.mpr
  rw [wordsEqual_eq_true_iff, wordsEqual_eq_true_iff]
  constructor <;> intro h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [← hu1, ← hu2]; exact h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [hu1, hu2]; exact h i hi

private theorem expectedRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedRawReads m₁ a = expectedRawReads m₂ a := by
  have h1 := loopRawReads_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedRawReads, postRawReads, tail3RawReads, h1, hw, hs1, hs2, ht1, ht2]

private theorem expectedSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedSteps m₁ a = expectedSteps m₂ a := by
  have h1 := loopSteps_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedSteps, postSteps, tail3Steps, h1, hw, hs1, hs2, ht1, ht2]

private theorem loopRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → ∀ p ∈ loopRawReads m a k r, spec.readable m a p
  | _, 0, _, _, hp => by simp [loopRawReads] at hp
  | k, r + 1, hkr, p, hp => by
    simp only [loopRawReads, List.mem_append] at hp
    rcases hp with (h1 | h2) | hrest
    · exact Or.inl (rawRead8_within hfit1 (off := 8 * k) (by omega) h1)
    · exact Or.inr (rawRead8_within hfit2 (off := 8 * k) (by omega) h2)
    · split at hrest
      · exact loopRawReads_readable hfit1 hfit2 (k + 1) r (by omega) p hrest
      · simp at hrest

private theorem expectedRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    {p : Lantern.Reference.Address} (hp : p ∈ expectedRawReads m a) :
    spec.readable m a p := by
  simp only [expectedRawReads, List.mem_append] at hp
  rcases hp with hl | hp
  · exact loopRawReads_readable hfit1 hfit2 0 16 (by omega) p hl
  · have htail : ∀ q ∈ tail3RawReads m a, spec.readable m a q := by
      intro q hq
      simp only [tail3RawReads, List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x30) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x30) (by omega) h2)
      · split at h3
        · rcases List.mem_append.mp h3 with h3a | h3b
          · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h3a)
          · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h3b)
        · simp at h3
    simp only [postRawReads] at hp
    split at hp
    · exact htail p hp
    · simp only [List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h2)
      · split at h3
        · simp at h3
        · exact htail p h3

private theorem expectedSteps_le_bound {m : Lantern.Reference.Memory} {a : Args} :
    expectedSteps m a ≤ stepBound m a := by
  have hgen : ∀ k r, 0 < r → loopSteps m a k r ≤ 7 * r + 1 := by
    intro k r hr
    induction r generalizing k with
    | zero => omega
    | succ r ih =>
      unfold loopSteps
      split
      · by_cases hr0 : r = 0
        · simp [hr0]
        · have ih' := ih (k + 1) (by omega)
          simp only [hr0, ↓reduceIte]
          omega
      · omega
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have h6 := (wordsEqual_eq_true_iff m a.data1 a.data2).mp hw 6 (by decide)
    have h30 : u64At m (a.data1 + 0x30) = u64At m (a.data2 + 0x30) := by simpa using h6
    have hlt_irrefl : ¬(u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) := by
      rw [h30]; exact Nat.lt_irrefl _
    have hloop := hgen 0 16 (by decide)
    simp only [expectedSteps, postSteps, tail3Steps, hw, hlt_irrefl, ↓reduceIte, stepBound]
    omega
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hfalse : ∀ k r, k + r = 16 →
        (∃ j, k ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) →
        loopSteps m a k r ≤ 7 * r - 3 := by
      intro k r
      induction r generalizing k with
      | zero => rintro hkr ⟨j, hkj, hj16, _⟩; omega
      | succ r ih =>
        rintro hkr ⟨j, hkj, hj16, hjne⟩
        unfold loopSteps
        split
        · rename_i heq
          have hjne_k : j ≠ k := fun h => hjne (by rw [h]; exact heq)
          have hr_pos : r ≠ 0 := by omega
          have h1 := ih (k + 1) (by omega) ⟨j, by omega, hj16, hjne⟩
          simp only [hr_pos, ↓reduceIte]
          omega
        · omega
    have hex : ∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j) := by
      rcases Classical.em (∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) with hex | hnone
      · exact hex
      · exfalso
        have hall : ∀ j < 16, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases h : u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)
          · exact h
          · exact absurd ⟨j, Nat.zero_le _, hj, h⟩ hnone
        have ht := (wordsEqual_eq_true_iff m a.data1 a.data2).mpr hall
        rw [ht] at hwf
        cases hwf
    have hloop := hfalse 0 16 (by omega) hex
    simp only [expectedSteps, postSteps, hwf, Bool.false_eq_true, ↓reduceIte, stepBound]
    split
    · omega
    · unfold tail3Steps; split <;> omega

/-! ## Instruction-level & DSeg helpers -/

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s t u : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (hrun : s.status = .Running)
      (hfetch : prog.fetchMem s.mem s.pc = some i)
      (hret : isReturn i = false)
      (hcall : isCall i = false)
      (hs1 : t = prog.evalInst i s)
      (hrest : DSeg prog mkEv t u evs) :
      DSeg prog mkEv s u (mkEv i s :: evs)

private theorem DSeg.append {prog mkEv s t u evs₁ evs₂}
    (a : DSeg prog mkEv s t evs₁) (b : DSeg prog mkEv t u evs₂) :
    DSeg prog mkEv s u (evs₁ ++ evs₂) := by
  induction a with
  | nil _ => exact b
  | step r f' nr nc hs1 _ ih => exact DSeg.step r f' nr nc hs1 (ih b)

private theorem DSeg.toDWalk {prog mkEv s t f evs₁ evs₂}
    (a : DSeg prog mkEv s t evs₁) (b : DWalk prog mkEv 0 t f evs₂) :
    DWalk prog mkEv 0 s f (evs₁ ++ evs₂) := by
  induction a with
  | nil _ => exact b
  | step r f' nr nc hs1 _ ih => exact dwalk_flat_step_eq r f' nr nc hs1 (ih b)

private theorem advancePC_readReg64 (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hx := x.isLt; have hy := y.isLt
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem step_movz (prog : Arm64.Program) (ins : Arm64.Instr) (rd : BitVec 5) (imm : BitVec 16)
    (s : Arm64.State) (hins : ins = .moveWide .W64 .MOVZ (.gpr rd) imm 0) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]
  simp

private theorem step_ldr_off (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_reg (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn rm : BitVec 5) (ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0))
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval_addr : (Arm64.evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)).1 = ea := by
    simp [Arm64.evalAddrMode, Arm64.extendVal, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, heval_addr, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_cmp_rr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rn rm : BitVec 5)
    (hins : ins = .addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, sub_carry64_z _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_add_imm (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd rn : BitVec 5) (imm : BitVec 12)
    (hins : ins = .addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (imm.zeroExtend 64) false).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]

private theorem step_cmp_imm (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rn : BitVec 5) (imm : BitVec 12)
    (hins : ins = .addSubImm .W64 .SUBS .xzr (.gpr rn) imm false) :
    let x := s.readReg64 (.gpr rn)
    let y := imm.zeroExtend 64
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr rn) imm false) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm.zeroExtend 64)) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_bCond (prog : Arm64.Program) (ins : Arm64.Instr) (c : CondCode) (off : BitVec 64)
    (s : Arm64.State) (hins : ins = .bCond c off) :
    let s' := prog.evalInst ins s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [heval]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (ins : Arm64.Instr) (off : BitVec 64) (s : Arm64.State)
    (hins : ins = .b off) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_csinc_xzr_cs (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i23 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = (if s.pstate.c then 0#64 else 1#64) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i23, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.writeReg, Arm64.State.advancePC, ConditionHolds]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]
  simp only [Arm64.State.readReg, Arm64.State.readReg64]
  by_cases hc : s.pstate.c = true <;> simp [hc]

private theorem step_str (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = dst) (hx3 : s.readReg64 (.gpr 3#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i24 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i24, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx2, BitVec.add_zero, hcan, hx3,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i26 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i26, Arm64.execInstWithSvc, hx30]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Contract trace & permission helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  rcases hpub with ⟨hb, ht, _, hsb, _, hsp, _⟩
  simp [pubFilter, stack, image, Within, hb, ht, hsb, hsp]

private theorem dataBytes_append (e : Env) (w : Bool) (evs₁ evs₂ : List Event) :
    dataBytes e w (evs₁ ++ evs₂) = dataBytes e w evs₁ ++ dataBytes e w evs₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem canRead8_within {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {b : Nat} (hfit : Fits b 8) (hrd : ∀ j < 8, spec.readable m a (addr (b + j))) :
    e.state.mem.canRead (addr b) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  rw [addr_add_nat b j (by unfold Fits at hfit; omega)]
  exact hrd j hj

private theorem canWrite8_within {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {b : Nat} (hfit : Fits b 8) (hwr : ∀ j < 8, spec.writable m a (addr (b + j))) :
    e.state.mem.canWrite (addr b) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  refine (hadm.writePerm _ ?_).2
  rw [addr_add_nat b j (by unfold Fits at hfit; omega)]
  exact hwr j hj

private theorem read64_eq_iff_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a1 a2 : Nat) :
    decide (mem.read64 (addr a1) = mem.read64 (addr a2)) = decide (u64At m a1 = u64At m a2) := by
  have h1 := read64_toNat_eq_u64At mem m hm a1
  have h2 := read64_toNat_eq_u64At mem m hm a2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ← h1, ← h2]
  exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

private theorem read64_le_iff_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a1 a2 : Nat) :
    decide ((mem.read64 (addr a2)).toNat ≤ (mem.read64 (addr a1)).toNat) =
      decide (u64At m a2 ≤ u64At m a1) := by
  rw [read64_toNat_eq_u64At mem m hm a1, read64_toNat_eq_u64At mem m hm a2]

private theorem dataBytes_ldr_read (e : Env) (i : Arm64.Instr) (s : Arm64.State) (b : Nat)
    (hmk : e.mkEvent = mkEv) (hacc : dataAccesses i s = [⟨false, addr b, 8⟩]) :
    dataBytes e false [e.mkEvent i s] = (rawRead8 b).filter (pubFilter e) ∧
    dataBytes e true [e.mkEvent i s] = [] := by
  rw [hmk]
  constructor
  · simp [dataBytes, mkEv, hacc, DataAccess.addresses, rawRead8]; rfl
  · simp [dataBytes, mkEv, hacc]

private theorem fetch_word (e : Env) (s : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hload : e.prog.CodeLoaded e.state.mem) (hmem : s.mem = e.state.mem)
    (k : Fin 27) (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * k.val))
    {ins : Arm64.Instr} (hdec : Arm64.decode words0[k.val] = some ins) :
    e.prog.fetchMem s.mem s.pc = some ins := by
  rw [hmem, hpc, hprog]
  have hload' : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hload
  have hf := fetch_word_at e.base words0 e.state.mem hload' ⟨k.val, by rw [words0_size]; exact k.isLt⟩
  rw [hf, hdec]

/-! ## Loop evaluation (`word 2` .. `word 9`) -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ r k, k + r = 16 → 0 < r → ∀ (s : Arm64.State),
      s.status = .Running → s.mem = e.state.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 2) → s.sp = e.state.sp →
      s.readReg64 (.gpr 0#5) = addr a.data1 →
      s.readReg64 (.gpr 1#5) = addr a.data2 →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = 0#64 →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * k) →
      (∀ c, 19 ≤ c → c ≤ 29 → s.readReg64 (argReg c) = e.state.readReg64 (argReg c)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) →
      (∀ j < k, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)) →
      ∃ s_out evs,
        DSeg e.prog e.mkEvent s s_out evs ∧
        s_out.status = .Running ∧
        s_out.mem = e.state.mem ∧
        s_out.pc = e.base + BitVec.ofNat 64 (if wordsEqual m a.data1 a.data2 then 4 * 16 else 4 * 10) ∧
        s_out.sp = e.state.sp ∧
        s_out.readReg64 (.gpr 0#5) = addr a.data1 ∧
        s_out.readReg64 (.gpr 1#5) = addr a.data2 ∧
        s_out.readReg64 (.gpr 2#5) = addr a.out ∧
        s_out.readReg64 (.gpr 3#5) = 0#64 ∧
        (∀ c, 19 ≤ c → c ≤ 29 → s_out.readReg64 (argReg c) = e.state.readReg64 (argReg c)) ∧
        s_out.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s_out.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
        dataBytes e false evs = (loopRawReads m a k r).filter (pubFilter e) ∧
        dataBytes e true evs = [] ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        evs.length = loopSteps m a k r := by
  intro r
  induction r with
  | zero => intro _ _ hr; omega
  | succ r' ih =>
    intro k hkr _ s hrun hmem hpc hsp hx0 hx1 hx2 hx3 hx4 hcs_hi hcs_18 hx30 hinv
    have hk16 : k < 16 := by omega
    have hfit_k1 : Fits (a.data1 + 8 * k) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit_k2 : Fits (a.data2 + 8 * k) 8 := by unfold Fits at hfit2 ⊢; omega
    have hcr1 : e.state.mem.canRead (addr (a.data1 + 8 * k)) 8 = true :=
      canRead8_within hadm hfit_k1 fun j hj => Or.inl (within_128 hfit1 (by omega) hj)
    have hcr2 : e.state.mem.canRead (addr (a.data2 + 8 * k)) 8 = true :=
      canRead8_within hadm hfit_k2 fun j hj => Or.inr (within_128 hfit2 (by omega) hj)
    have hea1 : s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 4#5) = addr (a.data1 + 8 * k) := by
      rw [hx0, hx4, addr_add_nat a.data1 (8 * k) (by unfold Fits at hfit1; omega)]
    -- word 2: ldr x5, [x0, x4]
    have hf2 : e.prog.fetchMem s.mem s.pc = some i2 :=
      fetch_word e s hprog hadm.loaded hmem ⟨2, by decide⟩ hpc dec2
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hst1 := step_ldr_reg e.prog i2 s 5#5 0#5 4#5 (addr (a.data1 + 8 * k)) rfl (by decide) hea1
      (by rw [hmem]; exact hcr1)
    rw [← hs1_eq] at hst1
    rcases hst1 with ⟨hs1_pc, hs1_mem, hs1_run, hs1_sp, hs1_x5, hs1_regs⟩
    have hs1_pc3 : s1.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs1_pc, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hea2 : s1.readReg64 (.gpr 1#5) + s1.readReg64 (.gpr 4#5) = addr (a.data2 + 8 * k) := by
      rw [hs1_regs 1#5 (by decide), hs1_regs 4#5 (by decide), hx1, hx4,
        addr_add_nat a.data2 (8 * k) (by unfold Fits at hfit2; omega)]
    -- word 3: ldr x6, [x1, x4]
    have hf3 : e.prog.fetchMem s1.mem s1.pc = some i3 :=
      fetch_word e s1 hprog hadm.loaded (hs1_mem.trans hmem) ⟨3, by decide⟩ hs1_pc3 dec3
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i3 s1 := ⟨_, rfl⟩
    have hst2 := step_ldr_reg e.prog i3 s1 6#5 1#5 4#5 (addr (a.data2 + 8 * k)) rfl (by decide) hea2
      (by rw [hs1_mem, hmem]; exact hcr2)
    rw [← hs2_eq] at hst2
    rcases hst2 with ⟨hs2_pc, hs2_mem, hs2_run, hs2_sp, hs2_x6, hs2_regs⟩
    have hs2_pc4 : s2.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs2_pc, hs1_pc3, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- word 4: subs xzr, x5, x6
    have hf4 : e.prog.fetchMem s2.mem s2.pc = some i4 :=
      fetch_word e s2 hprog hadm.loaded (hs2_mem.trans (hs1_mem.trans hmem)) ⟨4, by decide⟩ hs2_pc4 dec4
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i4 s2 := ⟨_, rfl⟩
    have hst3 := step_cmp_rr e.prog i4 s2 5#5 6#5 rfl
    rw [← hs3_eq] at hst3
    rcases hst3 with ⟨hs3_pc, hs3_mem, hs3_run, hs3_sp, _, hs3_z, hs3_regs⟩
    have hs3_pc5 : s3.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs3_pc, hs2_pc4, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hzeq : s3.pstate.z = decide (u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)) := by
      rw [hs3_z, hs2_regs 5#5 (by decide), hs1_x5, hs2_x6, hs1_mem, hmem]
      exact read64_eq_iff_u64At e.state.mem m hadm.memory _ _
    have hacc2 : dataAccesses i2 s = [⟨false, addr (a.data1 + 8 * k), 8⟩] := by
      simp [dataAccesses, i2, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes, hea1]
    have hacc3 : dataAccesses i3 s1 = [⟨false, addr (a.data2 + 8 * k), 8⟩] := by
      simp [dataAccesses, i3, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes, hea2]
    have hdb2 := dataBytes_ldr_read e i2 s (a.data1 + 8 * k) hmk hacc2
    have hdb3 := dataBytes_ldr_read e i3 s1 (a.data2 + 8 * k) hmk hacc3
    -- word 5: b.ne +0x14 (-> word 10)
    have hf5 : e.prog.fetchMem s3.mem s3.pc = some i5 :=
      fetch_word e s3 hprog hadm.loaded (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hmem))) ⟨5, by decide⟩ hs3_pc5 dec5
    by_cases heq_w : u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)
    · have hne_false : ConditionHolds .NE s3.pstate = false := by simp [ConditionHolds, hzeq, heq_w]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i5 s3 := ⟨_, rfl⟩
      have hst4 := step_bCond e.prog i5 .NE 0x14#64 s3 rfl
      rw [← hs4_eq] at hst4
      rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
      have hs4_pc6 : s4.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs4_pc]; simp only [hne_false, Bool.false_eq_true, ↓reduceIte, hs3_pc5, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- word 6: add x4, x4, #8
      have hf6 : e.prog.fetchMem s4.mem s4.pc = some i6 :=
        fetch_word e s4 hprog hadm.loaded
          (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hmem)))) ⟨6, by decide⟩ hs4_pc6 dec6
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i6 s4 := ⟨_, rfl⟩
      have hst5 := step_add_imm e.prog i6 s4 4#5 4#5 8#12 rfl (by decide)
      rw [← hs5_eq] at hst5
      rcases hst5 with ⟨hs5_pc, hs5_mem, hs5_run, hs5_sp, hs5_x4, hs5_regs⟩
      have hs5_pc7 : s5.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs5_pc, hs4_pc6, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_x4_val : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hs5_x4, hs4_regs 4#5, hs3_regs 4#5, hs2_regs 4#5 (by decide), hs1_regs 4#5 (by decide), hx4]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      -- word 7: subs xzr, x4, #0x80
      have hf7 : e.prog.fetchMem s5.mem s5.pc = some i7 :=
        fetch_word e s5 hprog hadm.loaded
          (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hmem)))))
          ⟨7, by decide⟩ hs5_pc7 dec7
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i7 s5 := ⟨_, rfl⟩
      have hst6 := step_cmp_imm e.prog i7 s5 4#5 0x80#12 rfl
      rw [← hs6_eq] at hst6
      rcases hst6 with ⟨hs6_pc, hs6_mem, hs6_run, hs6_sp, hs6_c, hs6_regs⟩
      have hs6_pc8 : s6.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs6_pc, hs5_pc7, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hcc_val : ConditionHolds .CC s6.pstate = decide (8 * (k + 1) < 0x80) := by
        simp only [ConditionHolds, hs6_c, hs5_x4_val, BitVec.toNat_ofNat]
        rw [show ((0x80#12 : BitVec 12).zeroExtend 64).toNat = 0x80 by decide,
          Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64)]
        by_cases hlt : 8 * (k + 1) < 0x80 <;> simp [hlt] <;> omega
      -- word 8: b.cc -0x18 (-> word 2)
      have hf8 : e.prog.fetchMem s6.mem s6.pc = some i8 :=
        fetch_word e s6 hprog hadm.loaded
          (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hmem))))))
          ⟨8, by decide⟩ hs6_pc8 dec8
      have hrun_s : s.status = .Running := hrun
      have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun_s]
      have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
      have hrun_3 : s3.status = .Running := by rw [hs3_run, hrun_2]
      have hrun_4 : s4.status = .Running := by rw [hs4_run, hrun_3]
      have hrun_5 : s5.status = .Running := by rw [hs5_run, hrun_4]
      have hrun_6 : s6.status = .Running := by rw [hs6_run, hrun_5]
      have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp]
      have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hsp_1]
      have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hsp_2]
      have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hsp_3]
      have hsp_5 : s5.sp = e.state.sp := by rw [hs5_sp, hsp_4]
      have hsp_6 : s6.sp = e.state.sp := by rw [hs6_sp, hsp_5]
      have hmem_6 : s6.mem = e.state.mem := by
        rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem]
      have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.data1 := by
        rw [hs6_regs 0#5, hs5_regs 0#5 (by decide), hs4_regs 0#5, hs3_regs 0#5,
          hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), hx0]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.data2 := by
        rw [hs6_regs 1#5, hs5_regs 1#5 (by decide), hs4_regs 1#5, hs3_regs 1#5,
          hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out := by
        rw [hs6_regs 2#5, hs5_regs 2#5 (by decide), hs4_regs 2#5, hs3_regs 2#5,
          hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = 0#64 := by
        rw [hs6_regs 3#5, hs5_regs 3#5 (by decide), hs4_regs 3#5, hs3_regs 3#5,
          hs2_regs 3#5 (by decide), hs1_regs 3#5 (by decide), hx3]
      have hs6_x30 : s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hs6_regs 30#5, hs5_regs 30#5 (by decide), hs4_regs 30#5, hs3_regs 30#5,
          hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30]
      have hs6_cs18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg]
        rw [hs6_regs 18#5, hs5_regs 18#5 (by decide), hs4_regs 18#5, hs3_regs 18#5,
          hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
        exact hcs_18
      have hs6_cshi : ∀ c, 19 ≤ c → c ≤ 29 → s6.readReg64 (argReg c) = e.state.readReg64 (argReg c) := by
        intro c hc1 hc2
        have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne4 : BitVec.ofNat 5 c ≠ 4#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        dsimp only [argReg]
        rw [hs6_regs _, hs5_regs _ hne4, hs4_regs _, hs3_regs _,
          hs2_regs _ hne6, hs1_regs _ hne5]
        exact hcs_hi c hc1 hc2
      cases r' with
      | zero =>
        have hcc_false : ConditionHolds .CC s6.pstate = false := by
          rw [hcc_val]; simp; omega
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i8 s6 := ⟨_, rfl⟩
        have hst7 := step_bCond e.prog i8 .CC 0xffffffffffffffe8#64 s6 rfl
        rw [← hs7_eq] at hst7
        rcases hst7 with ⟨hs7_pc, hs7_mem, hs7_run, hs7_sp, hs7_regs⟩
        have hs7_pc9 : s7.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
          rw [hs7_pc]; simp only [hcc_false, Bool.false_eq_true, ↓reduceIte, hs6_pc8, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- word 9: b +0x1c (-> word 16)
        have hrun_7 : s7.status = .Running := by rw [hs7_run, hrun_6]
        have hmem_7 : s7.mem = e.state.mem := by rw [hs7_mem, hmem_6]
        have hsp_7 : s7.sp = e.state.sp := by rw [hs7_sp, hsp_6]
        have hf9 : e.prog.fetchMem s7.mem s7.pc = some i9 :=
          fetch_word e s7 hprog hadm.loaded hmem_7 ⟨9, by decide⟩ hs7_pc9 dec9
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i9 s7 := ⟨_, rfl⟩
        have hst8 := step_b e.prog i9 0x1c#64 s7 rfl
        rw [← hs8_eq] at hst8
        rcases hst8 with ⟨hs8_pc, hs8_mem, hs8_run, hs8_sp, hs8_regs⟩
        have hw_true : wordsEqual m a.data1 a.data2 = true := by
          rw [wordsEqual_eq_true_iff]
          intro j hj
          by_cases hjk : j < k
          · exact hinv j hjk
          · have hjk_eq : j = k := by omega
            rw [hjk_eq]; exact heq_w
        have hseg : DSeg e.prog e.mkEvent s s8
            [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
             e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6, e.mkEvent i9 s7] :=
          .step hrun_s hf2 rfl rfl hs1_eq
            (.step hrun_1 hf3 rfl rfl hs2_eq
              (.step hrun_2 hf4 rfl rfl hs3_eq
                (.step hrun_3 hf5 rfl rfl hs4_eq
                  (.step hrun_4 hf6 rfl rfl hs5_eq
                    (.step hrun_5 hf7 rfl rfl hs6_eq
                      (.step hrun_6 hf8 rfl rfl hs7_eq
                        (.step hrun_7 hf9 rfl rfl hs8_eq (.nil s8))))))))
        refine ⟨s8, _, hseg, by rw [hs8_run, hrun_7], by rw [hs8_mem, hmem_7], ?_,
          by rw [hs8_sp, hsp_7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hw_true, ↓reduceIte]
          rw [hs8_pc, hs7_pc9, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        · rw [hs8_regs 0#5, hs7_regs 0#5, hs6_x0]
        · rw [hs8_regs 1#5, hs7_regs 1#5, hs6_x1]
        · rw [hs8_regs 2#5, hs7_regs 2#5, hs6_x2]
        · rw [hs8_regs 3#5, hs7_regs 3#5, hs6_x3]
        · intro c hc1 hc2; dsimp only [argReg]; rw [hs8_regs _, hs7_regs _]; exact hs6_cshi c hc1 hc2
        · dsimp only [argReg]; rw [hs8_regs 18#5, hs7_regs 18#5]; exact hs6_cs18
        · rw [hs8_regs 30#5, hs7_regs 30#5, hs6_x30]
        · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
                e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6, e.mkEvent i9 s7] =
              [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++
                [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
                 e.mkEvent i8 s6, e.mkEvent i9 s7] by rfl]
          rw [dataBytes_append, dataBytes_append, hdb2.1, hdb3.1]
          have hnil : dataBytes e false
              [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
               e.mkEvent i8 s6, e.mkEvent i9 s7] = [] := by
            apply dataBytes_eq_nil_of_all
            intro ev hev
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hmk, mkEv, i4, i5, i6, i7, i8, i9, dataAccesses]
          rw [hnil, List.append_nil, ← List.filter_append]
          simp [loopRawReads, heq_w]
        · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
                e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6, e.mkEvent i9 s7] =
              [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++
                [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
                 e.mkEvent i8 s6, e.mkEvent i9 s7] by rfl]
          rw [dataBytes_append, dataBytes_append, hdb2.2, hdb3.2]
          apply dataBytes_eq_nil_of_all
          intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, i4, i5, i6, i7, i8, i9, dataAccesses]
        · intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hmk] <;> dsimp only [mkEv]
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp_1, rfl⟩
          · exact ⟨hsp_2, rfl⟩
          · exact ⟨hsp_3, rfl⟩
          · exact ⟨hsp_4, rfl⟩
          · exact ⟨hsp_5, rfl⟩
          · exact ⟨hsp_6, rfl⟩
          · exact ⟨hsp_7, rfl⟩
        · simp [loopSteps, heq_w]
      | succ r'' =>
        have hlt_80 : 8 * (k + 1) < 0x80 := by omega
        have hcc_true : ConditionHolds .CC s6.pstate = true := by rw [hcc_val]; simp [hlt_80]
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i8 s6 := ⟨_, rfl⟩
        have hst7 := step_bCond e.prog i8 .CC 0xffffffffffffffe8#64 s6 rfl
        rw [← hs7_eq] at hst7
        rcases hst7 with ⟨hs7_pc, hs7_mem, hs7_run, hs7_sp, hs7_regs⟩
        have hs7_pc2 : s7.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
          rw [hs7_pc]; simp only [hcc_true, ↓reduceIte, hs6_pc8, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        have hinv' : ∀ j < k + 1, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases hjk : j < k
          · exact hinv j hjk
          · have hjk_eq : j = k := by omega
            rw [hjk_eq]; exact heq_w
        obtain ⟨s_out, ev_rest, hseg_rest, hro, hmo, hpco, hspo, ho0, ho1, ho2, ho3, hocshi,
          hocs18, ho30, hreads_rest, hwrites_rest, hmeta_rest, hlen_rest⟩ :=
          ih (k + 1) (by omega) (Nat.succ_pos r'') s7
            (by rw [hs7_run, hrun_6]) (by rw [hs7_mem, hmem_6]) hs7_pc2 (by rw [hs7_sp, hsp_6])
            (by rw [hs7_regs 0#5, hs6_x0]) (by rw [hs7_regs 1#5, hs6_x1])
            (by rw [hs7_regs 2#5, hs6_x2]) (by rw [hs7_regs 3#5, hs6_x3])
            (by rw [hs7_regs 4#5, hs6_regs 4#5, hs5_x4_val])
            (fun c hc1 hc2 => by dsimp only [argReg]; rw [hs7_regs _]; exact hs6_cshi c hc1 hc2)
            (by dsimp only [argReg]; rw [hs7_regs 18#5]; exact hs6_cs18)
            (by rw [hs7_regs 30#5, hs6_x30]) hinv'
        have hseg : DSeg e.prog e.mkEvent s s_out
            ([e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
              e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6] ++ ev_rest) :=
          .step hrun_s hf2 rfl rfl hs1_eq
            (.step hrun_1 hf3 rfl rfl hs2_eq
              (.step hrun_2 hf4 rfl rfl hs3_eq
                (.step hrun_3 hf5 rfl rfl hs4_eq
                  (.step hrun_4 hf6 rfl rfl hs5_eq
                    (.step hrun_5 hf7 rfl rfl hs6_eq
                      (.step hrun_6 hf8 rfl rfl hs7_eq hseg_rest))))))
        refine ⟨s_out, _, hseg, hro, hmo, hpco, hspo, ho0, ho1, ho2, ho3, hocshi, hocs18, ho30,
          ?_, ?_, ?_, ?_⟩
        · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
                e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6] ++ ev_rest =
              [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++
                [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
                 e.mkEvent i8 s6] ++ ev_rest by simp]
          rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb2.1, hdb3.1, hreads_rest]
          have hnil : dataBytes e false
              [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
               e.mkEvent i8 s6] = [] := by
            apply dataBytes_eq_nil_of_all
            intro ev hev
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl <;>
              simp [hmk, mkEv, i4, i5, i6, i7, i8, dataAccesses]
          rw [hnil, List.append_nil, ← List.filter_append, ← List.filter_append]
          simp [loopRawReads, heq_w, List.append_assoc]
        · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3,
                e.mkEvent i6 s4, e.mkEvent i7 s5, e.mkEvent i8 s6] ++ ev_rest =
              [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++
                [e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5,
                 e.mkEvent i8 s6] ++ ev_rest by simp]
          rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb2.2, hdb3.2, hwrites_rest,
            List.nil_append, List.nil_append, List.append_nil]
          apply dataBytes_eq_nil_of_all
          intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, i4, i5, i6, i7, i8, dataAccesses]
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with hev | hev
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rw [hmk] <;> dsimp only [mkEv]
            · exact ⟨hsp, rfl⟩
            · exact ⟨hsp_1, rfl⟩
            · exact ⟨hsp_2, rfl⟩
            · exact ⟨hsp_3, rfl⟩
            · exact ⟨hsp_4, rfl⟩
            · exact ⟨hsp_5, rfl⟩
            · exact ⟨hsp_6, rfl⟩
          · exact hmeta_rest ev hev
        · simp [hlen_rest, loopSteps, heq_w, Nat.add_assoc]; omega
    · -- b.ne taken -> word 10
      have hne_true : ConditionHolds .NE s3.pstate = true := by simp [ConditionHolds, hzeq, heq_w]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i5 s3 := ⟨_, rfl⟩
      have hst4 := step_bCond e.prog i5 .NE 0x14#64 s3 rfl
      rw [← hs4_eq] at hst4
      rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
      have hwf : wordsEqual m a.data1 a.data2 = false := wordsEqual_eq_false_of_ne m a.data1 a.data2 k hk16 heq_w
      have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun]
      have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
      have hrun_3 : s3.status = .Running := by rw [hs3_run, hrun_2]
      have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp]
      have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hsp_1]
      have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hsp_2]
      have hseg : DSeg e.prog e.mkEvent s s4
          [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3] :=
        .step hrun hf2 rfl rfl hs1_eq
          (.step hrun_1 hf3 rfl rfl hs2_eq
            (.step hrun_2 hf4 rfl rfl hs3_eq
              (.step hrun_3 hf5 rfl rfl hs4_eq (.nil s4))))
      refine ⟨s4, _, hseg, by rw [hs4_run, hrun_3],
        by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem], ?_, by rw [hs4_sp, hsp_3],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hwf, Bool.false_eq_true, ↓reduceIte]
        rw [hs4_pc]; simp only [hne_true, ↓reduceIte, hs3_pc5, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      · rw [hs4_regs 0#5, hs3_regs 0#5, hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), hx0]
      · rw [hs4_regs 1#5, hs3_regs 1#5, hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1]
      · rw [hs4_regs 2#5, hs3_regs 2#5, hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2]
      · rw [hs4_regs 3#5, hs3_regs 3#5, hs2_regs 3#5 (by decide), hs1_regs 3#5 (by decide), hx3]
      · intro c hc1 hc2
        have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        dsimp only [argReg]
        rw [hs4_regs _, hs3_regs _, hs2_regs _ hne6, hs1_regs _ hne5]
        exact hcs_hi c hc1 hc2
      · dsimp only [argReg]
        rw [hs4_regs 18#5, hs3_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
        exact hcs_18
      · rw [hs4_regs 30#5, hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30]
      · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3] =
            [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++ [e.mkEvent i4 s2, e.mkEvent i5 s3] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb2.1, hdb3.1]
        have hnil : dataBytes e false [e.mkEvent i4 s2, e.mkEvent i5 s3] = [] := by
          apply dataBytes_eq_nil_of_all; intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl <;> simp [hmk, mkEv, i4, i5, dataAccesses]
        rw [hnil, List.append_nil, ← List.filter_append]
        simp [loopRawReads, heq_w]
      · rw [show [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3] =
            [e.mkEvent i2 s] ++ [e.mkEvent i3 s1] ++ [e.mkEvent i4 s2, e.mkEvent i5 s3] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb2.2, hdb3.2]
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i4, i5, dataAccesses]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨hsp, rfl⟩
        · exact ⟨hsp_1, rfl⟩
        · exact ⟨hsp_2, rfl⟩
        · exact ⟨hsp_3, rfl⟩
      · simp [loopSteps, heq_w]

/-! ## Tail3 evaluation (`word 16` .. `word 23` -> `word 24`) -/

private theorem eval_tail3 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State) (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 16)) (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (.gpr 0#5) = addr a.data1)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.data2)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = 0#64)
    (hcs_hi : ∀ c, 19 ≤ c → c ≤ 29 → s.readReg64 (argReg c) = e.state.readReg64 (argReg c))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ s_out evs,
      DSeg e.prog e.mkEvent s s_out evs ∧
      s_out.status = .Running ∧
      s_out.mem = e.state.mem ∧
      s_out.pc = e.base + BitVec.ofNat 64 (4 * 24) ∧
      s_out.sp = e.state.sp ∧
      s_out.readReg64 (.gpr 2#5) = addr a.out ∧
      s_out.readReg64 (.gpr 3#5) =
        (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
            u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then 1#64 else 0#64) ∧
      (∀ c, 19 ≤ c → c ≤ 29 → s_out.readReg64 (argReg c) = e.state.readReg64 (argReg c)) ∧
      s_out.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s_out.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      dataBytes e false evs = (tail3RawReads m a).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs.length = tail3Steps m a := by
  have hfit_s1 : Fits (a.data1 + 0x30) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit_s2 : Fits (a.data2 + 0x30) 8 := by unfold Fits at hfit2 ⊢; omega
  have hfit_t1 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit_t2 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
  have hcr_s1 : e.state.mem.canRead (addr (a.data1 + 0x30)) 8 = true :=
    canRead8_within hadm hfit_s1 fun j hj => Or.inl (within_128 hfit1 (by omega) hj)
  have hcr_s2 : e.state.mem.canRead (addr (a.data2 + 0x30)) 8 = true :=
    canRead8_within hadm hfit_s2 fun j hj => Or.inr (within_128 hfit2 (by omega) hj)
  have hea16 : s.readReg64 (.gpr 0#5) + 0x30#64 = addr (a.data1 + 0x30) := by
    rw [hx0, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl,
      addr_add_nat a.data1 0x30 (by unfold Fits at hfit1; omega)]
  -- word 16: ldr x5, [x0, #0x30]
  have hf16 : e.prog.fetchMem s.mem s.pc = some i16 :=
    fetch_word e s hprog hadm.loaded hmem ⟨16, by decide⟩ hpc dec16
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i16 s := ⟨_, rfl⟩
  have hst1 := step_ldr_off e.prog i16 s 5#5 0#5 0x30#64 (addr (a.data1 + 0x30)) rfl (by decide) hea16
    (by rw [hmem]; exact hcr_s1)
  rw [← hs1_eq] at hst1
  rcases hst1 with ⟨hs1_pc, hs1_mem, hs1_run, hs1_sp, hs1_x5, hs1_regs⟩
  have hs1_pc17 : s1.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
    rw [hs1_pc, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hea17 : s1.readReg64 (.gpr 1#5) + 0x30#64 = addr (a.data2 + 0x30) := by
    rw [hs1_regs 1#5 (by decide), hx1, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl,
      addr_add_nat a.data2 0x30 (by unfold Fits at hfit2; omega)]
  -- word 17: ldr x6, [x1, #0x30]
  have hf17 : e.prog.fetchMem s1.mem s1.pc = some i17 :=
    fetch_word e s1 hprog hadm.loaded (hs1_mem.trans hmem) ⟨17, by decide⟩ hs1_pc17 dec17
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i17 s1 := ⟨_, rfl⟩
  have hst2 := step_ldr_off e.prog i17 s1 6#5 1#5 0x30#64 (addr (a.data2 + 0x30)) rfl (by decide) hea17
    (by rw [hs1_mem, hmem]; exact hcr_s2)
  rw [← hs2_eq] at hst2
  rcases hst2 with ⟨hs2_pc, hs2_mem, hs2_run, hs2_sp, hs2_x6, hs2_regs⟩
  have hs2_pc18 : s2.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
    rw [hs2_pc, hs1_pc17, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- word 18: subs xzr, x5, x6
  have hf18 : e.prog.fetchMem s2.mem s2.pc = some i18 :=
    fetch_word e s2 hprog hadm.loaded (hs2_mem.trans (hs1_mem.trans hmem)) ⟨18, by decide⟩ hs2_pc18 dec18
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i18 s2 := ⟨_, rfl⟩
  have hst3 := step_cmp_rr e.prog i18 s2 5#5 6#5 rfl
  rw [← hs3_eq] at hst3
  rcases hst3 with ⟨hs3_pc, hs3_mem, hs3_run, hs3_sp, hs3_c, _, hs3_regs⟩
  have hs3_pc19 : s3.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
    rw [hs3_pc, hs2_pc18, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hcs1_val : ConditionHolds .CS s3.pstate = decide (u64At m (a.data2 + 0x30) ≤ u64At m (a.data1 + 0x30)) := by
    simp only [ConditionHolds]
    rw [hs3_c, hs2_regs 5#5 (by decide), hs1_x5, hs2_x6, hs1_mem, hmem]
    exact read64_le_iff_u64At e.state.mem m hadm.memory _ _
  have hacc16 : dataAccesses i16 s = [⟨false, addr (a.data1 + 0x30), 8⟩] := by
    simp [dataAccesses, i16, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea16]
  have hacc17 : dataAccesses i17 s1 = [⟨false, addr (a.data2 + 0x30), 8⟩] := by
    simp [dataAccesses, i17, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea17]
  have hdb16 := dataBytes_ldr_read e i16 s (a.data1 + 0x30) hmk hacc16
  have hdb17 := dataBytes_ldr_read e i17 s1 (a.data2 + 0x30) hmk hacc17
  have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun]
  have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
  have hrun_3 : s3.status = .Running := by rw [hs3_run, hrun_2]
  have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp]
  have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hsp_1]
  have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hsp_2]
  have hmem_3 : s3.mem = e.state.mem := by rw [hs3_mem, hs2_mem, hs1_mem, hmem]
  -- word 19: b.cs +0x14 (-> word 24)
  have hf19 : e.prog.fetchMem s3.mem s3.pc = some i19 :=
    fetch_word e s3 hprog hadm.loaded hmem_3 ⟨19, by decide⟩ hs3_pc19 dec19
  by_cases hs_lt : u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)
  · have hcs_false : ConditionHolds .CS s3.pstate = false := by rw [hcs1_val]; simp; omega
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i19 s3 := ⟨_, rfl⟩
    have hst4 := step_bCond e.prog i19 .CS 0x14#64 s3 rfl
    rw [← hs4_eq] at hst4
    rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
    have hs4_pc20 : s4.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
      rw [hs4_pc]; simp only [hcs_false, Bool.false_eq_true, ↓reduceIte, hs3_pc19, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hrun_4 : s4.status = .Running := by rw [hs4_run, hrun_3]
    have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hsp_3]
    have hmem_4 : s4.mem = e.state.mem := by rw [hs4_mem, hmem_3]
    have hcr_t2 : e.state.mem.canRead (addr (a.data2 + 0x58)) 8 = true :=
      canRead8_within hadm hfit_t2 fun j hj => Or.inr (within_128 hfit2 (by omega) hj)
    have hcr_t1 : e.state.mem.canRead (addr (a.data1 + 0x58)) 8 = true :=
      canRead8_within hadm hfit_t1 fun j hj => Or.inl (within_128 hfit1 (by omega) hj)
    have hea20 : s4.readReg64 (.gpr 1#5) + 0x58#64 = addr (a.data2 + 0x58) := by
      rw [hs4_regs 1#5, hs3_regs 1#5, hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1,
        show (0x58#64 : BitVec 64) = BitVec.ofNat 64 0x58 from rfl,
        addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)]
    -- word 20: ldr x5, [x1, #0x58]
    have hf20 : e.prog.fetchMem s4.mem s4.pc = some i20 :=
      fetch_word e s4 hprog hadm.loaded hmem_4 ⟨20, by decide⟩ hs4_pc20 dec20
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i20 s4 := ⟨_, rfl⟩
    have hst5 := step_ldr_off e.prog i20 s4 5#5 1#5 0x58#64 (addr (a.data2 + 0x58)) rfl (by decide) hea20
      (by rw [hmem_4]; exact hcr_t2)
    rw [← hs5_eq] at hst5
    rcases hst5 with ⟨hs5_pc, hs5_mem, hs5_run, hs5_sp, hs5_x5, hs5_regs⟩
    have hs5_pc21 : s5.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
      rw [hs5_pc, hs4_pc20, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hrun_5 : s5.status = .Running := by rw [hs5_run, hrun_4]
    have hsp_5 : s5.sp = e.state.sp := by rw [hs5_sp, hsp_4]
    have hmem_5 : s5.mem = e.state.mem := by rw [hs5_mem, hmem_4]
    have hea21 : s5.readReg64 (.gpr 0#5) + 0x58#64 = addr (a.data1 + 0x58) := by
      rw [hs5_regs 0#5 (by decide), hs4_regs 0#5, hs3_regs 0#5, hs2_regs 0#5 (by decide),
        hs1_regs 0#5 (by decide), hx0,
        show (0x58#64 : BitVec 64) = BitVec.ofNat 64 0x58 from rfl,
        addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)]
    -- word 21: ldr x6, [x0, #0x58]
    have hf21 : e.prog.fetchMem s5.mem s5.pc = some i21 :=
      fetch_word e s5 hprog hadm.loaded hmem_5 ⟨21, by decide⟩ hs5_pc21 dec21
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i21 s5 := ⟨_, rfl⟩
    have hst6 := step_ldr_off e.prog i21 s5 6#5 0#5 0x58#64 (addr (a.data1 + 0x58)) rfl (by decide) hea21
      (by rw [hmem_5]; exact hcr_t1)
    rw [← hs6_eq] at hst6
    rcases hst6 with ⟨hs6_pc, hs6_mem, hs6_run, hs6_sp, hs6_x6, hs6_regs⟩
    have hs6_pc22 : s6.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
      rw [hs6_pc, hs5_pc21, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hrun_6 : s6.status = .Running := by rw [hs6_run, hrun_5]
    have hsp_6 : s6.sp = e.state.sp := by rw [hs6_sp, hsp_5]
    have hmem_6 : s6.mem = e.state.mem := by rw [hs6_mem, hmem_5]
    -- word 22: subs xzr, x5, x6
    have hf22 : e.prog.fetchMem s6.mem s6.pc = some i22 :=
      fetch_word e s6 hprog hadm.loaded hmem_6 ⟨22, by decide⟩ hs6_pc22 dec22
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i22 s6 := ⟨_, rfl⟩
    have hst7 := step_cmp_rr e.prog i22 s6 5#5 6#5 rfl
    rw [← hs7_eq] at hst7
    rcases hst7 with ⟨hs7_pc, hs7_mem, hs7_run, hs7_sp, hs7_c, _, hs7_regs⟩
    have hs7_pc23 : s7.pc = e.base + BitVec.ofNat 64 (4 * 23) := by
      rw [hs7_pc, hs6_pc22, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hrun_7 : s7.status = .Running := by rw [hs7_run, hrun_6]
    have hsp_7 : s7.sp = e.state.sp := by rw [hs7_sp, hsp_6]
    have hmem_7 : s7.mem = e.state.mem := by rw [hs7_mem, hmem_6]
    have hcs2_val : s7.pstate.c = decide (u64At m (a.data1 + 0x58) ≤ u64At m (a.data2 + 0x58)) := by
      rw [hs7_c, hs6_regs 5#5 (by decide), hs5_x5, hs6_x6, hmem_5, hmem_4]
      exact read64_le_iff_u64At e.state.mem m hadm.memory _ _
    -- word 23: csinc x3, xzr, xzr, cs
    have hf23 : e.prog.fetchMem s7.mem s7.pc = some i23 :=
      fetch_word e s7 hprog hadm.loaded hmem_7 ⟨23, by decide⟩ hs7_pc23 dec23
    obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i23 s7 := ⟨_, rfl⟩
    have hst8 := step_csinc_xzr_cs e.prog s7
    rw [← hs8_eq] at hst8
    rcases hst8 with ⟨hs8_pc, hs8_mem, hs8_run, hs8_sp, hs8_x3, hs8_regs⟩
    have hacc20 : dataAccesses i20 s4 = [⟨false, addr (a.data2 + 0x58), 8⟩] := by
      simp [dataAccesses, i20, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea20]
    have hacc21 : dataAccesses i21 s5 = [⟨false, addr (a.data1 + 0x58), 8⟩] := by
      simp [dataAccesses, i21, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea21]
    have hdb20 := dataBytes_ldr_read e i20 s4 (a.data2 + 0x58) hmk hacc20
    have hdb21 := dataBytes_ldr_read e i21 s5 (a.data1 + 0x58) hmk hacc21
    have hseg : DSeg e.prog e.mkEvent s s8
        [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3,
         e.mkEvent i20 s4, e.mkEvent i21 s5, e.mkEvent i22 s6, e.mkEvent i23 s7] :=
      .step hrun hf16 rfl rfl hs1_eq
        (.step hrun_1 hf17 rfl rfl hs2_eq
          (.step hrun_2 hf18 rfl rfl hs3_eq
            (.step hrun_3 hf19 rfl rfl hs4_eq
              (.step hrun_4 hf20 rfl rfl hs5_eq
                (.step hrun_5 hf21 rfl rfl hs6_eq
                  (.step hrun_6 hf22 rfl rfl hs7_eq
                    (.step hrun_7 hf23 rfl rfl hs8_eq (.nil s8))))))))
    refine ⟨s8, _, hseg, by rw [hs8_run, hrun_7], by rw [hs8_mem, hmem_7],
      by rw [hs8_pc, hs7_pc23, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide),
      by rw [hs8_sp, hsp_7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs8_regs 2#5 (by decide), hs7_regs 2#5, hs6_regs 2#5 (by decide), hs5_regs 2#5 (by decide),
        hs4_regs 2#5, hs3_regs 2#5, hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2]
    · rw [hs8_x3, hcs2_val]
      by_cases ht : u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58)
      · have hnotle : ¬(u64At m (a.data1 + 0x58) ≤ u64At m (a.data2 + 0x58)) := by omega
        simp [hs_lt, ht, hnotle]
      · have hle : u64At m (a.data1 + 0x58) ≤ u64At m (a.data2 + 0x58) := by omega
        simp [hs_lt, ht, hle]
    · intro c hc1 hc2
      have hne3 : BitVec.ofNat 5 c ≠ 3#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
      have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
      have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
      dsimp only [argReg]
      rw [hs8_regs _ hne3, hs7_regs _, hs6_regs _ hne6, hs5_regs _ hne5, hs4_regs _,
        hs3_regs _, hs2_regs _ hne6, hs1_regs _ hne5]
      exact hcs_hi c hc1 hc2
    · dsimp only [argReg]
      rw [hs8_regs 18#5 (by decide), hs7_regs 18#5, hs6_regs 18#5 (by decide), hs5_regs 18#5 (by decide),
        hs4_regs 18#5, hs3_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
      exact hcs_18
    · rw [hs8_regs 30#5 (by decide), hs7_regs 30#5, hs6_regs 30#5 (by decide), hs5_regs 30#5 (by decide),
        hs4_regs 30#5, hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30]
    · rw [show [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3,
            e.mkEvent i20 s4, e.mkEvent i21 s5, e.mkEvent i22 s6, e.mkEvent i23 s7] =
          [e.mkEvent i16 s] ++ [e.mkEvent i17 s1] ++
            [e.mkEvent i18 s2, e.mkEvent i19 s3] ++ [e.mkEvent i20 s4] ++ [e.mkEvent i21 s5] ++
            [e.mkEvent i22 s6, e.mkEvent i23 s7] by rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdb16.1, hdb17.1, hdb20.1, hdb21.1]
      have hnil1 : dataBytes e false [e.mkEvent i18 s2, e.mkEvent i19 s3] = [] := by
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i18, i19, dataAccesses]
      have hnil2 : dataBytes e false [e.mkEvent i22 s6, e.mkEvent i23 s7] = [] := by
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i22, i23, dataAccesses]
      rw [hnil1, hnil2, List.append_nil, List.append_nil]
      simp [tail3RawReads, hs_lt, List.filter_append, List.append_assoc]
    · rw [show [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3,
            e.mkEvent i20 s4, e.mkEvent i21 s5, e.mkEvent i22 s6, e.mkEvent i23 s7] =
          [e.mkEvent i16 s] ++ [e.mkEvent i17 s1] ++
            [e.mkEvent i18 s2, e.mkEvent i19 s3] ++ [e.mkEvent i20 s4] ++ [e.mkEvent i21 s5] ++
            [e.mkEvent i22 s6, e.mkEvent i23 s7] by rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdb16.2, hdb17.2, hdb20.2, hdb21.2]
      have hnil1 : dataBytes e true [e.mkEvent i18 s2, e.mkEvent i19 s3] = [] := by
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i18, i19, dataAccesses]
      have hnil2 : dataBytes e true [e.mkEvent i22 s6, e.mkEvent i23 s7] = [] := by
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i22, i23, dataAccesses]
      rw [hnil1, hnil2]; rfl
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
      · exact ⟨hsp, rfl⟩
      · exact ⟨hsp_1, rfl⟩
      · exact ⟨hsp_2, rfl⟩
      · exact ⟨hsp_3, rfl⟩
      · exact ⟨hsp_4, rfl⟩
      · exact ⟨hsp_5, rfl⟩
      · exact ⟨hsp_6, rfl⟩
      · exact ⟨hsp_7, rfl⟩
    · simp [tail3Steps, hs_lt]
  · -- b.cs taken -> word 24
    have hcs_true : ConditionHolds .CS s3.pstate = true := by rw [hcs1_val]; simp; omega
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i19 s3 := ⟨_, rfl⟩
    have hst4 := step_bCond e.prog i19 .CS 0x14#64 s3 rfl
    rw [← hs4_eq] at hst4
    rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
    have hseg : DSeg e.prog e.mkEvent s s4
        [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3] :=
      .step hrun hf16 rfl rfl hs1_eq
        (.step hrun_1 hf17 rfl rfl hs2_eq
          (.step hrun_2 hf18 rfl rfl hs3_eq
            (.step hrun_3 hf19 rfl rfl hs4_eq (.nil s4))))
    refine ⟨s4, _, hseg, by rw [hs4_run, hrun_3], by rw [hs4_mem, hmem_3], ?_, by rw [hs4_sp, hsp_3],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs4_pc]; simp only [hcs_true, ↓reduceIte, hs3_pc19, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    · rw [hs4_regs 2#5, hs3_regs 2#5, hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2]
    · rw [hs4_regs 3#5, hs3_regs 3#5, hs2_regs 3#5 (by decide), hs1_regs 3#5 (by decide), hx3]
      simp [hs_lt]
    · intro c hc1 hc2
      have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
      have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
      dsimp only [argReg]
      rw [hs4_regs _, hs3_regs _, hs2_regs _ hne6, hs1_regs _ hne5]
      exact hcs_hi c hc1 hc2
    · dsimp only [argReg]
      rw [hs4_regs 18#5, hs3_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
      exact hcs_18
    · rw [hs4_regs 30#5, hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30]
    · rw [show [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3] =
          [e.mkEvent i16 s] ++ [e.mkEvent i17 s1] ++ [e.mkEvent i18 s2, e.mkEvent i19 s3] by rfl]
      rw [dataBytes_append, dataBytes_append, hdb16.1, hdb17.1]
      have hnil : dataBytes e false [e.mkEvent i18 s2, e.mkEvent i19 s3] = [] := by
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i18, i19, dataAccesses]
      rw [hnil, List.append_nil, ← List.filter_append]
      simp [tail3RawReads, hs_lt]
    · rw [show [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3] =
          [e.mkEvent i16 s] ++ [e.mkEvent i17 s1] ++ [e.mkEvent i18 s2, e.mkEvent i19 s3] by rfl]
      rw [dataBytes_append, dataBytes_append, hdb16.2, hdb17.2]
      apply dataBytes_eq_nil_of_all; intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> simp [hmk, mkEv, i18, i19, dataAccesses]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
      · exact ⟨hsp, rfl⟩
      · exact ⟨hsp_1, rfl⟩
      · exact ⟨hsp_2, rfl⟩
      · exact ⟨hsp_3, rfl⟩
    · simp [tail3Steps, hs_lt]

/-! ## Post-loop evaluation (`word 10`/`word 16` -> `word 24`) -/

private theorem eval_post (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State) (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (if wordsEqual m a.data1 a.data2 then 4 * 16 else 4 * 10))
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (.gpr 0#5) = addr a.data1)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.data2)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = 0#64)
    (hcs_hi : ∀ c, 19 ≤ c → c ≤ 29 → s.readReg64 (argReg c) = e.state.readReg64 (argReg c))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ s_out evs,
      DSeg e.prog e.mkEvent s s_out evs ∧
      s_out.status = .Running ∧
      s_out.mem = e.state.mem ∧
      s_out.pc = e.base + BitVec.ofNat 64 (4 * 24) ∧
      s_out.sp = e.state.sp ∧
      s_out.readReg64 (.gpr 2#5) = addr a.out ∧
      s_out.readReg64 (.gpr 3#5) = (if ref m a then 1#64 else 0#64) ∧
      (∀ c, 19 ≤ c → c ≤ 29 → s_out.readReg64 (argReg c) = e.state.readReg64 (argReg c)) ∧
      s_out.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s_out.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      dataBytes e false evs = (postRawReads m a).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs.length = postSteps m a := by
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have hpc16 : s.pc = e.base + BitVec.ofNat 64 (4 * 16) := by simpa [hw] using hpc
    obtain ⟨s_out, evs, hseg, hro, hmo, hpco, hspo, ho2, ho3, hocshi, hocs18, ho30,
      hreads, hwrites, hmeta, hlen⟩ :=
      eval_tail3 e m a hfit1 hfit2 hprog hmk hadm s hrun hmem hpc16 hsp hx0 hx1 hx2 hx3 hcs_hi hcs_18 hx30
    have href_eq : (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
          u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then (1#64 : BitVec 64) else 0#64) =
        (if ref m a then 1#64 else 0#64) := by
      rw [ref_eq]
      simp [hw, ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
      by_cases h1 : u64At m (a.data1 + 48) < u64At m (a.data2 + 48) <;>
        by_cases h2 : u64At m (a.data2 + 88) < u64At m (a.data1 + 88) <;>
        simp [h1, h2]
    refine ⟨s_out, evs, hseg, hro, hmo, hpco, hspo, ho2, ho3.trans href_eq, hocshi, hocs18, ho30,
      ?_, hwrites, hmeta, ?_⟩
    · simp only [postRawReads, hw, ↓reduceIte]; exact hreads
    · simp only [postSteps, hw, ↓reduceIte]; exact hlen
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hpc10 : s.pc = e.base + BitVec.ofNat 64 (4 * 10) := by simpa [hwf] using hpc
    have hfit_t1 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit_t2 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
    have hcr_t1 : e.state.mem.canRead (addr (a.data1 + 0x58)) 8 = true :=
      canRead8_within hadm hfit_t1 fun j hj => Or.inl (within_128 hfit1 (by omega) hj)
    have hcr_t2 : e.state.mem.canRead (addr (a.data2 + 0x58)) 8 = true :=
      canRead8_within hadm hfit_t2 fun j hj => Or.inr (within_128 hfit2 (by omega) hj)
    have hea10 : s.readReg64 (.gpr 0#5) + 0x58#64 = addr (a.data1 + 0x58) := by
      rw [hx0, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 0x58 from rfl,
        addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)]
    -- word 10: ldr x5, [x0, #0x58]
    have hf10 : e.prog.fetchMem s.mem s.pc = some i10 :=
      fetch_word e s hprog hadm.loaded hmem ⟨10, by decide⟩ hpc10 dec10
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i10 s := ⟨_, rfl⟩
    have hst1 := step_ldr_off e.prog i10 s 5#5 0#5 0x58#64 (addr (a.data1 + 0x58)) rfl (by decide) hea10
      (by rw [hmem]; exact hcr_t1)
    rw [← hs1_eq] at hst1
    rcases hst1 with ⟨hs1_pc, hs1_mem, hs1_run, hs1_sp, hs1_x5, hs1_regs⟩
    have hs1_pc11 : s1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs1_pc, hpc10, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hea11 : s1.readReg64 (.gpr 1#5) + 0x58#64 = addr (a.data2 + 0x58) := by
      rw [hs1_regs 1#5 (by decide), hx1, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 0x58 from rfl,
        addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)]
    -- word 11: ldr x6, [x1, #0x58]
    have hf11 : e.prog.fetchMem s1.mem s1.pc = some i11 :=
      fetch_word e s1 hprog hadm.loaded (hs1_mem.trans hmem) ⟨11, by decide⟩ hs1_pc11 dec11
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i11 s1 := ⟨_, rfl⟩
    have hst2 := step_ldr_off e.prog i11 s1 6#5 1#5 0x58#64 (addr (a.data2 + 0x58)) rfl (by decide) hea11
      (by rw [hs1_mem, hmem]; exact hcr_t2)
    rw [← hs2_eq] at hst2
    rcases hst2 with ⟨hs2_pc, hs2_mem, hs2_run, hs2_sp, hs2_x6, hs2_regs⟩
    have hs2_pc12 : s2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs2_pc, hs1_pc11, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- word 12: subs xzr, x5, x6
    have hf12 : e.prog.fetchMem s2.mem s2.pc = some i12 :=
      fetch_word e s2 hprog hadm.loaded (hs2_mem.trans (hs1_mem.trans hmem)) ⟨12, by decide⟩ hs2_pc12 dec12
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i12 s2 := ⟨_, rfl⟩
    have hst3 := step_cmp_rr e.prog i12 s2 5#5 6#5 rfl
    rw [← hs3_eq] at hst3
    rcases hst3 with ⟨hs3_pc, hs3_mem, hs3_run, hs3_sp, _, hs3_z, hs3_regs⟩
    have hs3_pc13 : s3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs3_pc, hs2_pc12, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hzeq : s3.pstate.z = decide (u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)) := by
      rw [hs3_z, hs2_regs 5#5 (by decide), hs1_x5, hs2_x6, hs1_mem, hmem]
      exact read64_eq_iff_u64At e.state.mem m hadm.memory _ _
    have hacc10 : dataAccesses i10 s = [⟨false, addr (a.data1 + 0x58), 8⟩] := by
      simp [dataAccesses, i10, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea10]
    have hacc11 : dataAccesses i11 s1 = [⟨false, addr (a.data2 + 0x58), 8⟩] := by
      simp [dataAccesses, i11, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hea11]
    have hdb10 := dataBytes_ldr_read e i10 s (a.data1 + 0x58) hmk hacc10
    have hdb11 := dataBytes_ldr_read e i11 s1 (a.data2 + 0x58) hmk hacc11
    have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun]
    have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
    have hrun_3 : s3.status = .Running := by rw [hs3_run, hrun_2]
    have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp]
    have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hsp_1]
    have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hsp_2]
    have hmem_3 : s3.mem = e.state.mem := by rw [hs3_mem, hs2_mem, hs1_mem, hmem]
    -- word 13: b.ne +0xc (-> word 16)
    have hf13 : e.prog.fetchMem s3.mem s3.pc = some i13 :=
      fetch_word e s3 hprog hadm.loaded hmem_3 ⟨13, by decide⟩ hs3_pc13 dec13
    by_cases ht_eq : u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)
    · have hne_false : ConditionHolds .NE s3.pstate = false := by simp [ConditionHolds, hzeq, ht_eq]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i13 s3 := ⟨_, rfl⟩
      have hst4 := step_bCond e.prog i13 .NE 0xc#64 s3 rfl
      rw [← hs4_eq] at hst4
      rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
      have hs4_pc14 : s4.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4_pc]; simp only [hne_false, Bool.false_eq_true, ↓reduceIte, hs3_pc13, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hrun_4 : s4.status = .Running := by rw [hs4_run, hrun_3]
      have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hsp_3]
      have hmem_4 : s4.mem = e.state.mem := by rw [hs4_mem, hmem_3]
      -- word 14: movz x3, #1
      have hf14 : e.prog.fetchMem s4.mem s4.pc = some i14 :=
        fetch_word e s4 hprog hadm.loaded hmem_4 ⟨14, by decide⟩ hs4_pc14 dec14
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i14 s4 := ⟨_, rfl⟩
      have hst5 := step_movz e.prog i14 3#5 1#16 s4 rfl (by decide)
      rw [← hs5_eq] at hst5
      rcases hst5 with ⟨hs5_pc, hs5_mem, hs5_run, hs5_sp, hs5_x3, hs5_regs⟩
      have hs5_pc15 : s5.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        rw [hs5_pc, hs4_pc14, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hrun_5 : s5.status = .Running := by rw [hs5_run, hrun_4]
      have hsp_5 : s5.sp = e.state.sp := by rw [hs5_sp, hsp_4]
      have hmem_5 : s5.mem = e.state.mem := by rw [hs5_mem, hmem_4]
      -- word 15: b +0x24 (-> word 24)
      have hf15 : e.prog.fetchMem s5.mem s5.pc = some i15 :=
        fetch_word e s5 hprog hadm.loaded hmem_5 ⟨15, by decide⟩ hs5_pc15 dec15
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i15 s5 := ⟨_, rfl⟩
      have hst6 := step_b e.prog i15 0x24#64 s5 rfl
      rw [← hs6_eq] at hst6
      rcases hst6 with ⟨hs6_pc, hs6_mem, hs6_run, hs6_sp, hs6_regs⟩
      have href_true : ref m a = true := by
        rw [ref_eq]; simp [hwf, ht_eq, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
      have hseg : DSeg e.prog e.mkEvent s s6
          [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2,
           e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] :=
        .step hrun hf10 rfl rfl hs1_eq
          (.step hrun_1 hf11 rfl rfl hs2_eq
            (.step hrun_2 hf12 rfl rfl hs3_eq
              (.step hrun_3 hf13 rfl rfl hs4_eq
                (.step hrun_4 hf14 rfl rfl hs5_eq
                  (.step hrun_5 hf15 rfl rfl hs6_eq (.nil s6))))))
      refine ⟨s6, _, hseg, by rw [hs6_run, hrun_5], by rw [hs6_mem, hmem_5],
        by rw [hs6_pc, hs5_pc15, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide),
        by rw [hs6_sp, hsp_5], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs6_regs 2#5, hs5_regs 2#5 (by decide), hs4_regs 2#5, hs3_regs 2#5,
          hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2]
      · rw [hs6_regs 3#5, hs5_x3, href_true]; rfl
      · intro c hc1 hc2
        have hne3 : BitVec.ofNat 5 c ≠ 3#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        dsimp only [argReg]
        rw [hs6_regs _, hs5_regs _ hne3, hs4_regs _, hs3_regs _,
          hs2_regs _ hne6, hs1_regs _ hne5]
        exact hcs_hi c hc1 hc2
      · dsimp only [argReg]
        rw [hs6_regs 18#5, hs5_regs 18#5 (by decide), hs4_regs 18#5, hs3_regs 18#5,
          hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]
        exact hcs_18
      · rw [hs6_regs 30#5, hs5_regs 30#5 (by decide), hs4_regs 30#5, hs3_regs 30#5,
          hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30]
      · rw [show [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2,
              e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] =
            [e.mkEvent i10 s] ++ [e.mkEvent i11 s1] ++
              [e.mkEvent i12 s2, e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb10.1, hdb11.1]
        have hnil : dataBytes e false
            [e.mkEvent i12 s2, e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] = [] := by
          apply dataBytes_eq_nil_of_all; intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, i12, i13, i14, i15, dataAccesses]
        rw [hnil, List.append_nil, ← List.filter_append]
        simp [postRawReads, hwf, ht_eq]
      · rw [show [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2,
              e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] =
            [e.mkEvent i10 s] ++ [e.mkEvent i11 s1] ++
              [e.mkEvent i12 s2, e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb10.2, hdb11.2]
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;>
          simp [hmk, mkEv, i12, i13, i14, i15, dataAccesses]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨hsp, rfl⟩
        · exact ⟨hsp_1, rfl⟩
        · exact ⟨hsp_2, rfl⟩
        · exact ⟨hsp_3, rfl⟩
        · exact ⟨hsp_4, rfl⟩
        · exact ⟨hsp_5, rfl⟩
      · simp [postSteps, hwf, ht_eq]
    · -- b.ne taken -> word 16
      have hne_true : ConditionHolds .NE s3.pstate = true := by simp [ConditionHolds, hzeq, ht_eq]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i13 s3 := ⟨_, rfl⟩
      have hst4 := step_bCond e.prog i13 .NE 0xc#64 s3 rfl
      rw [← hs4_eq] at hst4
      rcases hst4 with ⟨hs4_pc, hs4_mem, hs4_run, hs4_sp, hs4_regs⟩
      have hs4_pc16 : s4.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        rw [hs4_pc]; simp only [hne_true, ↓reduceIte, hs3_pc13, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hrun_4 : s4.status = .Running := by rw [hs4_run, hrun_3]
      have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hsp_3]
      have hmem_4 : s4.mem = e.state.mem := by rw [hs4_mem, hmem_3]
      have hcs_hi_4 : ∀ c, 19 ≤ c → c ≤ 29 → s4.readReg64 (argReg c) = e.state.readReg64 (argReg c) := by
        intro c hc1 hc2
        have hne5 : BitVec.ofNat 5 c ≠ 5#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        have hne6 : BitVec.ofNat 5 c ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
        dsimp only [argReg]
        rw [hs4_regs _, hs3_regs _, hs2_regs _ hne6, hs1_regs _ hne5]
        exact hcs_hi c hc1 hc2
      obtain ⟨s_out, ev_tail, hseg_tail, hro, hmo, hpco, hspo, ho2, ho3, hocshi, hocs18, ho30,
        hreads_tail, hwrites_tail, hmeta_tail, hlen_tail⟩ :=
        eval_tail3 e m a hfit1 hfit2 hprog hmk hadm s4 hrun_4 hmem_4 hs4_pc16 hsp_4
          (by rw [hs4_regs 0#5, hs3_regs 0#5, hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), hx0])
          (by rw [hs4_regs 1#5, hs3_regs 1#5, hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1])
          (by rw [hs4_regs 2#5, hs3_regs 2#5, hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2])
          (by rw [hs4_regs 3#5, hs3_regs 3#5, hs2_regs 3#5 (by decide), hs1_regs 3#5 (by decide), hx3])
          hcs_hi_4
          (by dsimp only [argReg]; rw [hs4_regs 18#5, hs3_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)]; exact hcs_18)
          (by rw [hs4_regs 30#5, hs3_regs 30#5, hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide), hx30])
      have href_eq : (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
            u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then (1#64 : BitVec 64) else 0#64) =
          (if ref m a then 1#64 else 0#64) := by
        rw [ref_eq]
        simp [hwf, ht_eq, ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
        by_cases h1 : u64At m (a.data1 + 48) < u64At m (a.data2 + 48) <;>
          by_cases h2 : u64At m (a.data2 + 88) < u64At m (a.data1 + 88) <;>
          simp [h1, h2]
      have hseg : DSeg e.prog e.mkEvent s s_out
          ([e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2, e.mkEvent i13 s3] ++ ev_tail) :=
        .step hrun hf10 rfl rfl hs1_eq
          (.step hrun_1 hf11 rfl rfl hs2_eq
            (.step hrun_2 hf12 rfl rfl hs3_eq
              (.step hrun_3 hf13 rfl rfl hs4_eq hseg_tail)))
      refine ⟨s_out, _, hseg, hro, hmo, hpco, hspo, ho2, ho3.trans href_eq, hocshi, hocs18, ho30,
        ?_, ?_, ?_, ?_⟩
      · rw [show [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2, e.mkEvent i13 s3] ++ ev_tail =
            [e.mkEvent i10 s] ++ [e.mkEvent i11 s1] ++ [e.mkEvent i12 s2, e.mkEvent i13 s3] ++ ev_tail by simp]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb10.1, hdb11.1, hreads_tail]
        have hnil : dataBytes e false [e.mkEvent i12 s2, e.mkEvent i13 s3] = [] := by
          apply dataBytes_eq_nil_of_all; intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl <;> simp [hmk, mkEv, i12, i13, dataAccesses]
        rw [hnil, List.append_nil, ← List.filter_append, ← List.filter_append]
        simp [postRawReads, hwf, ht_eq, List.append_assoc]
      · rw [show [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2, e.mkEvent i13 s3] ++ ev_tail =
            [e.mkEvent i10 s] ++ [e.mkEvent i11 s1] ++ [e.mkEvent i12 s2, e.mkEvent i13 s3] ++ ev_tail by simp]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb10.2, hdb11.2, hwrites_tail,
          List.nil_append, List.nil_append, List.append_nil]
        apply dataBytes_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, i12, i13, dataAccesses]
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp_1, rfl⟩
          · exact ⟨hsp_2, rfl⟩
          · exact ⟨hsp_3, rfl⟩
        · exact hmeta_tail ev hev
      · simp [hlen_tail, postSteps, hwf, ht_eq]; omega

/-! ## Epilogue (`word 24` .. `word 26`) -/

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_out : Fits a.out 8)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (htext : e.textBytes = 4 * words0.size)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State) (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 24)) (hsp : s.sp = e.state.sp)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx3 : s.readReg64 (.gpr 3#5) = if ref m a then 1#64 else 0#64)
    (hcs_hi : ∀ c, 19 ≤ c → c ≤ 29 → s.readReg64 (argReg c) = e.state.readReg64 (argReg c))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      f.mem = e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64) ∧
      Returned e f ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = (rawRead8 a.out).filter (pubFilter e) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs.length = 3 := by
  have hcw : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_within hadm hfit_out fun j hj => by
      change Within a.out 8 (addr (a.out + j))
      exact within_add_off hfit_out (off := 0) (by omega) hj
  -- word 24: str x3, [x2, #0]
  have hf24 : e.prog.fetchMem s.mem s.pc = some i24 :=
    fetch_word e s hprog hadm.loaded hmem ⟨24, by decide⟩ hpc dec24
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i24 s := ⟨_, rfl⟩
  have hst1 := step_str e.prog s (addr a.out) (if ref m a then 1#64 else 0#64) hx2 hx3
    (by rw [hmem]; exact hcw)
  rw [← hs1_eq] at hst1
  rcases hst1 with ⟨hs1_pc, hs1_mem, hs1_run, hs1_sp, hs1_regs⟩
  have hs1_pc25 : s1.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
    rw [hs1_pc, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem_eq : s1.mem = e.state.mem.write64 (addr a.out) (if ref m a then 1#64 else 0#64) := by
    rw [hs1_mem, hmem]
  have hload1 : e.prog.CodeLoaded s1.mem := by
    have hload0 := hadm.loaded
    rw [hprog, Arm64.Program.CodeLoaded] at hload0 ⊢
    rcases hload0 with ⟨halign, hfit, hbytes⟩
    refine ⟨halign, hfit, fun k hk => ?_⟩
    have hk0 := hbytes k hk
    rw [hs1_mem_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [read8_write64_outside e.state.mem a.out hfit_out _ _]
      · exact hk0.1
      · intro hw
        apply hadm.dataApart _ hw
        unfold image Within
        have hlen : (Arm64.Program.ofWords e.base words0.toList).code.length = 4 * words0.size := by
          simpa [Array.length_toList] using ofWords_code_length e.base words0.toList
        have hk_lt : k < 2 ^ 64 := by
          have hp := hadm.placed; rw [htext] at hp; omega
        have hadd : ((Arm64.Program.ofWords e.base words0.toList).base + BitVec.ofNat 64 k).toNat =
            e.base.toNat + k := by
          change (e.base + BitVec.ofNat 64 k).toNat = e.base.toNat + k
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt]
          have hp := hadm.placed; rw [htext] at hp; rw [hlen] at hk; omega
        rw [hadd, htext]
        rw [hlen] at hk
        exact ⟨Nat.le_add_right _ _, by omega⟩
    · rw [perm_write64]; exact hk0.2.1
    · exact isLazyFree_write64_false _ _ _ _ hk0.2.2
  -- word 25: movz x0, #0
  have hf25 : e.prog.fetchMem s1.mem s1.pc = some i25 := by
    rw [hs1_pc25, hprog]
    have hload1' : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s1.mem := by
      rw [← hprog]; exact hload1
    have hf := fetch_word_at e.base words0 s1.mem hload1' ⟨25, by rw [words0_size]; decide⟩
    rw [hf, dec25]
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i25 s1 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog i25 0#5 0#16 s1 rfl (by decide)
  rw [← hs2_eq] at hst2
  rcases hst2 with ⟨hs2_pc, hs2_mem, hs2_run, hs2_sp, hs2_x0, hs2_regs⟩
  have hs2_pc26 : s2.pc = e.base + BitVec.ofNat 64 (4 * 26) := by
    rw [hs2_pc, hs1_pc25, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- word 26: ret x30
  have hf26 : e.prog.fetchMem s2.mem s2.pc = some i26 := by
    rw [hs2_mem, hs2_pc26, hprog]
    have hload1' : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s1.mem := by
      rw [← hprog]; exact hload1
    have hf := fetch_word_at e.base words0 s1.mem hload1' ⟨26, by rw [words0_size]; decide⟩
    rw [hf, dec26]
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i26 s2 := ⟨_, rfl⟩
  have hst3 := step_ret e.prog s2 (e.state.readReg64 (.gpr 30#5))
    (by rw [hs2_regs 30#5 (by decide), hs1_regs 30#5, hx30])
  rw [← hf_eq] at hst3
  rcases hst3 with ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩
  have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun]
  have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
  have hrun_f : f.status = .Running := by rw [hf_run, hrun_2]
  have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp]
  have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hsp_1]
  have hw : DWalk e.prog e.mkEvent 0 s f [e.mkEvent i24 s, e.mkEvent i25 s1, e.mkEvent i26 s2] :=
    dwalk_flat_step_eq hrun hf24 rfl rfl hs1_eq
      (dwalk_flat_step_eq hrun_1 hf25 rfl rfl hs2_eq
        (by rw [hf_eq]; exact .last hrun_2 hf26 rfl (by rw [← hf_eq]; exact hrun_f)))
  have hacc24 : dataAccesses i24 s = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccesses, i24, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hx2]
  refine ⟨f, [e.mkEvent i24 s, e.mkEvent i25 s1, e.mkEvent i26 s2], hw, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, rfl⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = Status.OK
    rw [hf_regs 0#5, hs2_x0]; rfl
  · rw [hf_mem, hs2_mem, hs1_mem_eq]
  · exact hf_pc
  · rw [hf_sp, hsp_2]
  · intro c hc1 hc2
    have hne0 : BitVec.ofNat 5 c ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
    dsimp only [argReg]; rw [hf_regs _, hs2_regs _ hne0, hs1_regs _]; exact hcs_hi c hc1 hc2
  · dsimp only [argReg]; rw [hf_regs 18#5, hs2_regs 18#5 (by decide), hs1_regs 18#5]; exact hcs_18
  · rw [show [e.mkEvent i24 s, e.mkEvent i25 s1, e.mkEvent i26 s2] =
        [e.mkEvent i24 s] ++ [e.mkEvent i25 s1, e.mkEvent i26 s2] by rfl]
    rw [dataBytes_append]
    have hnil1 : dataBytes e false [e.mkEvent i24 s] = [] := by
      rw [hmk]; simp [dataBytes, mkEv, hacc24]
    have hnil2 : dataBytes e false [e.mkEvent i25 s1, e.mkEvent i26 s2] = [] := by
      apply dataBytes_eq_nil_of_all; intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> simp [hmk, mkEv, i25, i26, dataAccesses]
    rw [hnil1, hnil2]; rfl
  · rw [show [e.mkEvent i24 s, e.mkEvent i25 s1, e.mkEvent i26 s2] =
        [e.mkEvent i24 s] ++ [e.mkEvent i25 s1, e.mkEvent i26 s2] by rfl]
    rw [dataBytes_append]
    have hnil : dataBytes e true [e.mkEvent i25 s1, e.mkEvent i26 s2] = [] := by
      apply dataBytes_eq_nil_of_all; intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> simp [hmk, mkEv, i25, i26, dataAccesses]
    rw [hnil, List.append_nil, hmk]
    simp [dataBytes, mkEv, hacc24, DataAccess.addresses, rawRead8]; rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp, rfl⟩
    · exact ⟨hsp_1, rfl⟩
    · exact ⟨hsp_2, rfl⟩

/-! ## Top-level function evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f evs).writes = (rawRead8 a.out).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = expectedSteps m a := by
  rcases hent with ⟨_, _, _, hfit1, hfit2, hfit_out, _, _⟩
  rcases hfix with ⟨hprog, htext, hmk, hentry⟩
  have hrun := hadm.running
  have hpc : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hentry]
  have hm := hadm.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.data1 := by
    have h0 := hadm.argRegs 0 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, argReg, addr] using h0
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.data2 := by
    have h1 := hadm.argRegs 1 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, argReg, addr] using h1
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h2 := hadm.argRegs 2 (by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, argReg, addr] using h2
  -- word 0: movz x3, #0
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    fetch_word e e.state hprog hadm.loaded rfl ⟨0, by decide⟩ hpc dec0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst1 := step_movz e.prog i0 3#5 0#16 e.state rfl (by decide)
  rw [← hs1_eq] at hst1
  rcases hst1 with ⟨hs1_pc, hs1_mem, hs1_run, hs1_sp, hs1_x3, hs1_regs⟩
  have hs1_pc1 : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- word 1: movz x4, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 :=
    fetch_word e s1 hprog hadm.loaded hs1_mem ⟨1, by decide⟩ hs1_pc1 dec1
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog i1 4#5 0#16 s1 rfl (by decide)
  rw [← hs2_eq] at hst2
  rcases hst2 with ⟨hs2_pc, hs2_mem, hs2_run, hs2_sp, hs2_x4, hs2_regs⟩
  have hs2_pc2 : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc, hs1_pc1, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hrun_1 : s1.status = .Running := by rw [hs1_run, hrun]
  have hrun_2 : s2.status = .Running := by rw [hs2_run, hrun_1]
  have hs2_mem_eq : s2.mem = e.state.mem := by rw [hs2_mem, hs1_mem]
  have hs2_sp_eq : s2.sp = e.state.sp := by rw [hs2_sp, hs1_sp]
  have hs2_cshi : ∀ c, 19 ≤ c → c ≤ 29 → s2.readReg64 (argReg c) = e.state.readReg64 (argReg c) := by
    intro c hc1 hc2
    have hne3 : BitVec.ofNat 5 c ≠ 3#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
    have hne4 : BitVec.ofNat 5 c ≠ 4#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 32)] at this; omega
    dsimp only [argReg]; rw [hs2_regs _ hne4, hs1_regs _ hne3]
  have hseg_pre : DSeg e.prog e.mkEvent e.state s2 [e.mkEvent i0 e.state, e.mkEvent i1 s1] :=
    .step hrun hf0 rfl rfl hs1_eq (.step hrun_1 hf1 rfl rfl hs2_eq (.nil s2))
  -- Loop
  obtain ⟨s_mid, ev_loop, hseg_loop, hmr, hmm, hmpc, hmsp, hmx0, hmx1, hmx2, hmx3,
    hmcshi, hmcs18, hmx30, hmreads, hmwrites, hmmeta, hmlen⟩ :=
    eval_loop e m a hfit1 hfit2 hprog hmk hadm 16 0 (by omega) (by omega) s2
      hrun_2 hs2_mem_eq hs2_pc2 hs2_sp_eq
      (by rw [hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), hx0])
      (by rw [hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), hx1])
      (by rw [hs2_regs 2#5 (by decide), hs1_regs 2#5 (by decide), hx2])
      (by rw [hs2_regs 3#5 (by decide), hs1_x3]; rfl)
      (by rw [hs2_x4]; rfl)
      hs2_cshi
      (by dsimp only [argReg]; rw [hs2_regs 18#5 (by decide), hs1_regs 18#5 (by decide)])
      (by rw [hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide)])
      (fun _ hj => by omega)
  -- Post-loop
  obtain ⟨s_epi, ev_post, hseg_post, her, hem, hepc, hesp, hex2, hex3, hecshi, hecs18, hex30,
    hereads, hewrites, hemeta, helen⟩ :=
    eval_post e m a hfit1 hfit2 hprog hmk hadm s_mid hmr hmm hmpc hmsp
      hmx0 hmx1 hmx2 hmx3 hmcshi hmcs18 hmx30
  -- Epilogue
  obtain ⟨f, ev_epi, hwalk_epi, hfax, hfmem, hfret, hfreads, hfwrites, hfmeta, hflen⟩ :=
    eval_epilogue e m a hfit_out hprog htext hmk hadm s_epi her hem hepc hesp
      hex2 hex3 hecshi hecs18 hex30
  let evs := [e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ ev_loop ++ ev_post ++ ev_epi
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
    simpa [evs, List.append_assoc] using
      ((hseg_pre.append hseg_loop).append hseg_post).toDWalk hwalk_epi
  have hnil_pre_f : dataBytes e false [e.mkEvent i0 e.state, e.mkEvent i1 s1] = [] := by
    apply dataBytes_eq_nil_of_all; intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [hmk, mkEv, i0, i1, dataAccesses]
  have hnil_pre_t : dataBytes e true [e.mkEvent i0 e.state, e.mkEvent i1 s1] = [] := by
    apply dataBytes_eq_nil_of_all; intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> simp [hmk, mkEv, i0, i1, dataAccesses]
  have hreads_eq : (project e f evs).reads = (expectedRawReads m a).filter (pubFilter e) := by
    change dataBytes e false evs = _
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append,
      hnil_pre_f, hmreads, hereads, hfreads]
    rw [List.nil_append, List.append_nil, ← List.filter_append]; rfl
  have hwrites_eq : (project e f evs).writes = (rawRead8 a.out).filter (pubFilter e) := by
    change dataBytes e true evs = _
    dsimp only [evs]
    rw [dataBytes_append, dataBytes_append, dataBytes_append,
      hnil_pre_t, hmwrites, hewrites, hfwrites]
    simp
  have hall_meta : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev
    dsimp only [evs] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((rfl | rfl) | hev) | hev) | hev
    · rw [hmk]; exact ⟨rfl, rfl⟩
    · rw [hmk]; exact ⟨hs1_sp, rfl⟩
    · exact hmmeta ev hev
    · exact hemeta ev hev
    · exact hfmeta ev hev
  have hcalls_eq : (project e f evs).calls = [] :=
    calls_eq_nil_of_all e evs fun ev hev => (hall_meta ev hev).2
  have hstack_eq : (project e f evs).stack = 0 :=
    stackUse_eq_zero_of_sp e evs fun ev hev => (hall_meta ev hev).1
  have hsteps_eq : (project e f evs).steps = expectedSteps m a := by
    change evs.length = expectedSteps m a
    dsimp only [evs]
    simp only [List.length_append, List.length_cons, List.length_nil, hmlen, helen, hflen, expectedSteps]
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hfax, ?_⟩
      change (if ref m a then 1 else 0) < 2 ^ 64 ∧ u64At (fun p => f.mem.read8 p) a.out = (if ref m a then 1 else 0)
      refine ⟨by cases ref m a <;> decide, ?_⟩
      rw [hfmem, readLE_write64 e.state.mem a.out _ hfit_out]
      cases ref m a <;> decide
    · intro p hp
      rw [hwrites_eq, List.mem_filter] at hp
      left; exact rawRead8_mem_within hfit_out hp.1
    · intro p hp
      rw [hreads_eq, List.mem_filter] at hp
      left; exact expectedRawReads_readable hfit1 hfit2 hp.1
    · intro p hnw _ _
      change f.mem.read8 p = m p
      rw [hfmem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hm p]
    · intro hne
      exact absurd hfax hne
    · intro _; rfl
    · intro c hc; rw [hcalls_eq] at hc; cases hc
    · rw [hstack_eq]; exact Nat.zero_le _
    · rw [hsteps_eq]; exact expectedSteps_le_bound
    · rfl
  exact ⟨f, evs, hwalk, hguar, hfret, hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1, hw1, hproj1⟩
  rcases hex2 with ⟨evs2, hw2, hproj2⟩
  obtain ⟨f1', evs1', hw1', _, _, hreads1, hwrites1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2', hw2', _, _, hreads2, hwrites2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rw [hproj1, hproj2]
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp id
  have hfit1 : Fits a.data1 128 := hent1.2.2.2.1
  have hfit2 : Fits a.data2 128 := hent1.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreads1, hreads2, pubFilter_eq hpub, expectedRawReads_congr hagree hfit1 hfit2]
  · rw [hwrites1, hwrites2, pubFilter_eq hpub]
  · rw [hcalls1, hcalls2]
  · rw [heff1, heff2]
  · rw [hsteps1, hsteps2, expectedSteps_congr hagree hfit1 hfit2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let d1 : Nat := 0x2000
  let d2 : Nat := 0x3000
  let out : Nat := 0x4000
  let a : Args := ⟨d1, d2, out⟩
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if Within d1 128 p ∨ Within d2 128 p then some (some Perm.ro, 0#8)
        else if Within out 8 p then some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs0 := (({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr d1)).write 1#5 (addr d2)
  let regs := (regs0.write 2#5 (addr out)).write 30#5 0x20000#64
  let s : Arm64.State :=
    { regs := regs
      pc := base
      sp := 0x10000#64
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hload0 : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hlen : prog.code.length = 4 * words0.size := by
    simpa [prog, Array.length_toList] using ofWords_code_length base words0.toList
  have hsz : words0.size = 27 := words0_size
  have hload : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hload0 ⊢
    rcases hload0 with ⟨halign, hfit, hbytes⟩
    refine ⟨halign, hfit, fun k hk => ?_⟩
    have hk0 := hbytes k hk
    have hlt : k < 4 * 27 := by rw [hlen, hsz] at hk; exact hk
    have hp_lo : 0x1000 ≤ (prog.base + BitVec.ofNat 64 k).toNat ∧
        (prog.base + BitVec.ofNat 64 k).toNat < 0x106c := by
      change 0x1000 ≤ (base + BitVec.ofNat 64 k).toNat ∧ (base + BitVec.ofNat 64 k).toNat < 0x106c
      simp [base, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnot_d : ¬(Within d1 128 (prog.base + BitVec.ofNat 64 k) ∨
        Within d2 128 (prog.base + BitVec.ofNat 64 k)) := by
      rintro (h | h) <;> (dsimp only [Within, d1, d2] at h; omega)
    have hnot_o : ¬Within out 8 (prog.base + BitVec.ofNat 64 k) := by
      intro h; dsimp only [Within, out] at h; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 k) =
        codeMem.cells (prog.base + BitVec.ofNat 64 k) := by
      dsimp only [mem]
      simp only [hnot_d, hnot_o, ↓reduceIte]
    change mem.read8 _ = prog.code[k] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hk0
  refine ⟨e, fun p => mem.read8 p, a, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Fits, Apart, ATTESTATION_DATA_BYTES, a, d1, d2, out]
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hload
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := by simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList] at hi; exact hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, regs0, argReg, argsList, Lantern.Reference.IsSlashableAttestationData.argsList,
              a, d1, d2, out, addr, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, Lantern.Reference.IsSlashableAttestationData.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [stack, e, s] at hp; omega
        dataApart := fun p hp hc => by
          change Within out 8 p at hp
          dsimp only [Within, out] at hp
          dsimp only [image, Within] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * words0.size at hc
          rw [hsz] at hc
          omega
        stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
        readPerm := fun p hp => by
          have hp' : Within d1 128 p ∨ Within d2 128 p := hp
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp only [hp', ↓reduceIte]
          change Arm64.Memory.canRead mem p 1 = true
          simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Perm.ro]; rfl
        writePerm := fun p hp => by
          have hp' : Within out 8 p := hp
          have hnot_d : ¬(Within d1 128 p ∨ Within d2 128 p) := by
            dsimp only [Within, out, d1, d2] at hp' ⊢
            rintro (h | h) <;> omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp only [hnot_d, hp', ↓reduceIte]
          change Arm64.Memory.canRead mem p 1 = true ∧ Arm64.Memory.canWrite mem p 1 = true
          simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Perm.rw]
          decide }

end Lantern.ARM64.lantern_is_slashable_attestation_data
