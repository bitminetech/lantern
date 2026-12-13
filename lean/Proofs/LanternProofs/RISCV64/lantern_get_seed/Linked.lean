import LanternModels.RISCV64.lantern_get_seedImage
import LanternProofs.RISCV64.lantern_get_randao_mix.Equal
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-!
Linked caller and callees for the RV64GC seed routine on the scalar Sail RAM model.
Both calls in the seed body use an unrelaxed, signed AUIPC/JALR pair.
-/
set_option maxRecDepth 8192

noncomputable section

namespace Lantern.RISCV64.lantern_get_seed

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_seed
open Lantern.Proofs.RISCV64.Contract
open Lantern.Reference (Within)
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

def seedCodeSize : Nat := 116

def seedFetchSize : Nat := 118

structure Layout where
  base : Addr
  shortOffset : Nat
  callerOffset : Nat
  span : Nat

structure SeedEnv extends Env where
  shortOffset : Nat

instance : Coe SeedEnv Env := ⟨SeedEnv.toEnv⟩

def SeedEnv.layout (e : SeedEnv) : Layout :=
  ⟨e.base, e.shortOffset, e.entryOffset, e.textBytes⟩

def Layout.mix (layout : Layout) : Addr := layout.base
def Layout.short (layout : Layout) : Addr := layout.base + BitVec.ofNat 64 layout.shortOffset
def Layout.caller (layout : Layout) : Addr := layout.base + BitVec.ofNat 64 layout.callerOffset
def Layout.shortSpan (layout : Layout) : Nat := layout.span - layout.shortOffset
def Layout.cryptoOffset (layout : Layout) : Nat := layout.span - lantern_sha256_short.shaImageSize
def Layout.crypto (layout : Layout) : Addr := layout.base + BitVec.ofNat 64 layout.cryptoOffset

def Layout.mixDisp (layout : Layout) : Addr := layout.mix - (layout.caller + 42#64)
def Layout.shortDisp (layout : Layout) : Addr := layout.short - (layout.caller + 94#64)

def relocationHigh (displacement : Addr) : BitVec 20 :=
  (displacement + 2048#64).extractLsb' 12 20

def relocationLow (displacement : Addr) : BitVec 12 := displacement.setWidth 12

def signedDisplacement (displacement : Addr) : Addr :=
  (relocationHigh displacement ++ 0#12).signExtend 64 + (relocationLow displacement).signExtend 64

def callUpper (displacement : Addr) : BitVec 32 := relocationHigh displacement ++ 0x097#12
def callLower (displacement : Addr) : BitVec 32 := relocationLow displacement ++ 0x080e7#20

/-- The address computed by the instruction pair, including JALR's low-bit clear. -/
theorem signedCallTarget (site destination : Addr)
    (hAlign : destination.getLsbD 0 = false)
    (hDisp : signedDisplacement (destination - site) = destination - site) :
    (site + signedDisplacement (destination - site)) &&& 0xfffffffffffffffe#64 = destination := by
  rw [hDisp, show site + (destination - site) = destination by bv_omega]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    change (destination.getLsbD 0 && false) = destination.getLsbD 0
    rw [hAlign]; rfl
  | succ i =>
    have hMask : (0xfffffffffffffffe#64).getLsbD (i + 1) = true := by
      have hWord : (0xfffffffffffffffe#64) = BitVec.allOnes 63 ++ 0#1 := rfl
      rw [hWord, BitVec.getLsbD_append]
      simp only [show ¬ i + 1 < 1 by omega, ↓reduceIte]
      have hIndex : i + 1 - 1 = i := by omega
      rw [hIndex, BitVec.getLsbD_allOnes]
      exact decide_eq_true (by omega)
    rw [hMask, Bool.and_true]

def seedObjectBytes : Preset → List (BitVec 8)
  | .mainnet => bytes0.data.toList.map UInt8.toBitVec
  | .minimal => bytes1.data.toList.map UInt8.toBitVec

set_option maxRecDepth 8192 in
theorem seedObjectBytes_length (preset : Preset) : (seedObjectBytes preset).length = seedCodeSize := by
  cases preset <;> rfl

private def patchWord (bytes : List (BitVec 8)) (offset : Nat) (word : BitVec 32) : List (BitVec 8) :=
  (((bytes.set offset (word.extractLsb' 0 8)).set (offset + 1) (word.extractLsb' 8 8)).set
    (offset + 2) (word.extractLsb' 16 8)).set (offset + 3) (word.extractLsb' 24 8)

/-- Verbatim object bytes with just the five branch/call relocation words resolved. -/
def linkedSeedBytes (layout : Layout) (preset : Preset) : List (BitVec 8) :=
  let branch := patchWord (seedObjectBytes preset) 0x0e 0x04536f63#32
  let mixHi := patchWord branch 0x2a (callUpper layout.mixDisp)
  let mixLo := patchWord mixHi 0x2e (callLower layout.mixDisp)
  let shortHi := patchWord mixLo 0x5e (callUpper layout.shortDisp)
  patchWord shortHi 0x62 (callLower layout.shortDisp)

theorem linkedSeedBytes_length (layout : Layout) (preset : Preset) :
    (linkedSeedBytes layout preset).length = seedCodeSize := by
  simp only [linkedSeedBytes, patchWord, List.length_set, seedObjectBytes_length]

/-- Unrelocated instructions retain the object bytes verbatim. -/
theorem staticSeedByte (layout : Layout) (preset : Preset) (i : Nat)
    (hbranch : i < 0x0e ∨ 0x12 ≤ i)
    (hmix : i < 0x2a ∨ 0x32 ≤ i)
    (hshort : i < 0x5e ∨ 0x66 ≤ i) :
    (linkedSeedBytes layout preset)[i]! = (seedObjectBytes preset)[i]! := by
  simp only [linkedSeedBytes, patchWord, List.getElem!_eq_getElem?_getD,
    List.getElem?_set, List.length_set, seedObjectBytes_length]
  repeat rw [ite_eq_right (by omega)]

structure LoadedSeed (layout : Layout) (preset : Preset) (memory : Lantern.Reference.Memory) : Prop where
  caller : ∀ i, i < seedCodeSize → memory (layout.caller + BitVec.ofNat 64 i) =
    (linkedSeedBytes layout preset)[i]!
  mix : lantern_get_randao_mix.CodePlaced preset layout.mix memory
  short : lantern_sha256_short.CodeLoaded layout.short layout.shortSpan memory

structure Placement (layout : Layout) : Prop where
  ram : RAMWindow layout.base layout.span
  mixBeforeShort : lantern_get_randao_mix.fetchTextBytes .mainnet ≤ layout.shortOffset
  shortBeforeCaller : layout.shortOffset + 60 ≤ layout.callerOffset
  callerBeforeCrypto : layout.callerOffset + 116 + lantern_sha256_short.shaImageSize ≤ layout.span
  mixAligned : layout.mix.getLsbD 0 = false
  shortAligned : layout.short.toNat % 8 = 0
  callerAligned : layout.caller.toNat % 2 = 0
  mixSigned : signedDisplacement layout.mixDisp = layout.mixDisp
  shortSigned : signedDisplacement layout.shortDisp = layout.shortDisp
  cryptoAligned : (lantern_sha256_short.shaOffset layout.shortSpan) % 8 = 0
  cryptoSigned : 44#64 + lantern_sha256_short.callDisp layout.shortSpan =
    BitVec.ofNat 64 (lantern_sha256_short.shaOffset layout.shortSpan)

theorem Placement.mixTarget {layout : Layout} (h : Placement layout) :
    (layout.caller + 42#64 + signedDisplacement layout.mixDisp) &&& 0xfffffffffffffffe#64 = layout.mix :=
  signedCallTarget _ _ h.mixAligned h.mixSigned

theorem Placement.shortTarget {layout : Layout} (h : Placement layout) :
    (layout.caller + 94#64 + signedDisplacement layout.shortDisp) &&& 0xfffffffffffffffe#64 = layout.short := by
  apply signedCallTarget _ _ _ h.shortSigned
  have hh : layout.short.toNat % 2 = 0 := by have := h.shortAligned; omega
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hh]
  rfl

private theorem placedAddr_toNat {layout : Layout} (h : Placement layout)
    {offset : Nat} (hoff : offset ≤ layout.span) :
    (layout.base + BitVec.ofNat 64 offset).toNat = layout.base.toNat + offset := by
  have hfit := h.ram.noWrap
  have hlow := h.ram.1
  have hhigh := h.ram.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Placement.callerRAM {layout : Layout} (h : Placement layout) :
    RAMWindow layout.caller seedFetchSize := by
  exact h.ram.offset (by have := h.callerBeforeCrypto; unfold seedFetchSize lantern_sha256_short.shaImageSize at *; omega)

theorem Placement.shortRAM {layout : Layout} (h : Placement layout) :
    RAMWindow layout.short layout.shortSpan := by
  exact h.ram.offset (by
    have := h.shortBeforeCaller
    have := h.callerBeforeCrypto
    unfold Layout.shortSpan
    omega)

theorem Placement.mix_lt_short {layout : Layout} (h : Placement layout) :
    layout.mix.toNat < layout.short.toNat := by
  have hm := h.mixBeforeShort
  have hs := h.shortBeforeCaller
  have hc := h.callerBeforeCrypto
  change 60 ≤ layout.shortOffset at hm
  change layout.base.toNat < (layout.base + BitVec.ofNat 64 layout.shortOffset).toNat
  rw [placedAddr_toNat h (by omega)]
  omega

theorem Placement.mixSubset {e : SeedEnv} (h : Placement e.layout) {p : Preset} {q : Addr}
    (hq : Within e.layout.mix.toNat (lantern_get_randao_mix.presetTextBytes p) q) :
    image e q := by
  have hText : 60 ≤ e.textBytes := by
    have hm := h.mixBeforeShort
    have hs := h.shortBeforeCaller
    have hc := h.callerBeforeCrypto
    change 60 ≤ e.shortOffset at hm
    change e.shortOffset + 60 ≤ e.entryOffset at hs
    change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at hc
    omega
  have hf : lantern_get_randao_mix.presetTextBytes p ≤ 60 := by cases p <;> decide
  change Within e.base.toNat _ q at hq
  unfold image Within at *
  omega

theorem Placement.shortWithin {e : SeedEnv} (h : Placement e.layout) {q : Addr}
    (hq : Within e.layout.short.toNat e.layout.shortSpan q) : image e q := by
  have hoff : e.shortOffset ≤ e.textBytes := by
    have hs := h.shortBeforeCaller
    have hc := h.callerBeforeCrypto
    change e.shortOffset + 60 ≤ e.entryOffset at hs
    change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at hc
    omega
  unfold image Within at *
  change (e.base + BitVec.ofNat 64 e.shortOffset).toNat ≤ q.toNat ∧
    q.toNat < (e.base + BitVec.ofNat 64 e.shortOffset).toNat + (e.textBytes - e.shortOffset) at hq
  have ha := placedAddr_toNat h hoff
  change (e.base + BitVec.ofNat 64 e.shortOffset).toNat = e.base.toNat + e.shortOffset at ha
  rw [ha] at hq
  omega

theorem Placement.outsideCallees {layout : Layout} (h : Placement layout)
    {offset : Nat} (hoff : offset < seedCodeSize) :
    layout.caller + BitVec.ofNat 64 offset ≠ layout.mix ∧
    layout.caller + BitVec.ofNat 64 offset ≠ layout.short := by
  have hs := h.mixBeforeShort
  have hc := h.shortBeforeCaller
  have hspan := h.callerBeforeCrypto
  have hoff_n : layout.callerOffset + offset ≤ layout.span := by unfold seedCodeSize at hoff; omega
  have hshort_n : layout.shortOffset ≤ layout.span := by omega
  have hadd : layout.caller + BitVec.ofNat 64 offset =
      layout.base + BitVec.ofNat 64 (layout.callerOffset + offset) := by
    simp only [Layout.caller, BitVec.add_assoc, BitVec.ofNat_add]
  have hpc := placedAddr_toNat h hoff_n
  have hshort := placedAddr_toNat h hshort_n
  have h0 : 0 < layout.shortOffset := by change 60 ≤ layout.shortOffset at hs; omega
  constructor
  · intro he
    rw [hadd] at he
    have hnat := congrArg BitVec.toNat he
    change _ = layout.base.toNat at hnat
    rw [hpc] at hnat
    omega
  · intro he
    rw [hadd] at he
    have hnat := congrArg BitVec.toNat he
    change _ = (layout.base + BitVec.ofNat 64 layout.shortOffset).toNat at hnat
    rw [hpc, hshort] at hnat
    omega

def shortEnv (e : SeedEnv) (m : SailMachine) (s : CPU) : Env :=
  let layout := e.layout
  { e.toEnv with
    sail := m
    cpu := s
    base := layout.short
    textBytes := layout.shortSpan
    entryOffset := 0
    bound := 624
    calleeName := fun p => if p == layout.crypto then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred m s
    board := ScalarBoard m
    placed := RAMWindow layout.short layout.shortSpan
    imageRead := lantern_sha256_short.CodeLoaded layout.short layout.shortSpan s.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := lantern_sha256_short.SailWalk layout.shortSpan layout.short layout.crypto }

theorem Placement.cryptoAddress {e : SeedEnv} (h : Placement e.layout) (m : SailMachine) (s : CPU) :
    lantern_sha256_short.shaAddress (shortEnv e m s) = e.layout.crypto := by
  change e.base + BitVec.ofNat 64 e.shortOffset +
    BitVec.ofNat 64 (lantern_sha256_short.shaOffset e.layout.shortSpan) =
      e.base + BitVec.ofNat 64 e.layout.cryptoOffset
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 := h.shortBeforeCaller
  have h1 := h.callerBeforeCrypto
  change e.shortOffset + 60 ≤ e.entryOffset at h0
  change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at h1
  have hadd : e.shortOffset + lantern_sha256_short.shaOffset e.layout.shortSpan =
      e.layout.cryptoOffset := by
    change e.shortOffset + (e.textBytes - e.shortOffset - lantern_sha256_short.shaImageSize) =
      e.textBytes - lantern_sha256_short.shaImageSize
    omega
  rw [hadd]

theorem Placement.shortFix {e : SeedEnv} (h : Placement e.layout) (m : SailMachine) (s : CPU) :
    lantern_sha256_short.fixEnv (shortEnv e m s) := by
  unfold lantern_sha256_short.fixEnv
  rw [h.cryptoAddress]
  exact ⟨rfl, ⟨h.cryptoAligned, h.cryptoSigned⟩, h.shortAligned,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem placedByte_of_ram {e : SeedEnv} {offset : Nat} (h : Placement e.layout)
    (hoff : offset < e.textBytes) :
    image e (e.base + BitVec.ofNat 64 offset) := by
  have hno : offset ≤ e.layout.span := Nat.le_of_lt hoff
  have haddr := placedAddr_toNat h hno
  change (e.base + BitVec.ofNat 64 offset).toNat = e.base.toNat + offset at haddr
  unfold image Lantern.Reference.Within
  rw [haddr]
  omega

theorem LoadedSeed.of_image_eq {e : SeedEnv} {preset : Preset}
    {before after : Lantern.Reference.Memory} (h : Placement e.layout)
    (loaded : LoadedSeed e.layout preset before)
    (same : ∀ p, image e p → after p = before p) :
    LoadedSeed e.layout preset after := by
  have hMix := h.mixBeforeShort
  have hShort := h.shortBeforeCaller
  have hSeed := h.callerBeforeCrypto
  change 60 ≤ e.shortOffset at hMix
  change e.shortOffset + 60 ≤ e.entryOffset at hShort
  change e.entryOffset + 116 + lantern_sha256_short.shaImageSize ≤ e.textBytes at hSeed
  have hsize (p : Preset) : lantern_get_randao_mix.presetTextBytes p ≤ 60 := by
    cases p <;> decide
  refine ⟨?_, ⟨loaded.mix.1, loaded.mix.2.1, ?_⟩, ⟨loaded.short.room, ?_, ?_⟩⟩
  · intro i hi
    rw [same _ (by
      change image e (e.base + BitVec.ofNat 64 e.entryOffset + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact placedByte_of_ram h (by unfold seedCodeSize at hi; omega))]
    exact loaded.caller i hi
  · intro i hi
    change after (e.base + BitVec.ofNat 64 i) = _
    rw [same _ (placedByte_of_ram h (offset := i) (by have := hsize preset; omega))]
    exact loaded.mix.2.2 i hi
  · intro i hi
    rw [same _ (by
      change image e (e.base + BitVec.ofNat 64 e.shortOffset + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact placedByte_of_ram h (by unfold lantern_sha256_short.codeSize at hi; omega))]
    exact loaded.short.caller i hi
  · intro i hi
    rw [same _ (by
      change image e (e.base + BitVec.ofNat 64 e.shortOffset +
        BitVec.ofNat 64 (lantern_sha256_short.shaOffset (e.textBytes - e.shortOffset) + i))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply placedByte_of_ram h
      unfold lantern_sha256_short.shaOffset
      omega)]
    exact loaded.short.sha i hi

theorem callWordsDecode (displacement : Addr) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode (callUpper displacement)).run m =
      .ok (.Make_instruction_U (.UTYPE (relocationHigh displacement, .Regidx 1#5, .AUIPC))) m ∧
    (ext_decode (callLower displacement)).run m =
      .ok (.Make_instruction_J (.JALR (relocationLow displacement, .Regidx 1#5, .Regidx 1#5))) m :=
  ⟨lantern_sha256_short.decode_AUIPC m board _, lantern_sha256_short.decode_JALR m board _⟩

def seedWord (layout : Layout) (preset : Preset) (offset : Nat) : BitVec 32 :=
  let b := linkedSeedBytes layout preset
  ((b[offset + 3]! ++ b[offset + 2]!) ++ b[offset + 1]!) ++ b[offset]!

theorem linkedOverflowWord (layout : Layout) (preset : Preset) :
    seedWord layout preset 14 = 0x04536f63#32 := by
  simp (config := {decide := true}) only [seedWord, linkedSeedBytes, patchWord,
    List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    seedObjectBytes_length, seedCodeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

theorem seedHalf_eq_extract (layout : Layout) (preset : Preset) (off : Nat) :
    (seedWord layout preset off).extractLsb' 0 16 =
      (linkedSeedBytes layout preset)[off + 1]! ++ (linkedSeedBytes layout preset)[off]! := by
  unfold seedWord
  have assoc (a b c d : BitVec 8) : (((a ++ b) ++ c) ++ d) = (a ++ b) ++ (c ++ d) := by
    simpa only [BitVec.cast_eq] using (BitVec.append_assoc (x₁ := a ++ b) (x₂ := c) (x₃ := d))
  rw [assoc, BitVec.extractLsb'_append_eq_right]

set_option maxRecDepth 8192 in
theorem linkedCallWords (layout : Layout) (preset : Preset) :
    seedWord layout preset 0x2a = callUpper layout.mixDisp ∧
    seedWord layout preset 0x2e = callLower layout.mixDisp ∧
    seedWord layout preset 0x5e = callUpper layout.shortDisp ∧
    seedWord layout preset 0x62 = callLower layout.shortDisp := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp (config := {decide := true}) only [seedWord, linkedSeedBytes, patchWord,
      List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
      seedObjectBytes_length, seedCodeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
     rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
       BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
       BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
     simp)

end Lantern.RISCV64.lantern_get_seed

