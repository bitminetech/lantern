import LanternReference.GetSeed
import LanternProofs.ARM64.lantern_get_seed.Linked
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_sha256_short.Equal

/-!
Formal ARM64 equivalence, public trace, and non-vacuity for the linked scalar seed path.
-/
namespace Lantern.Proofs.ARM64.lantern_get_seed

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option maxErrors 120

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_seed
open Lantern.Reference
open Lantern.Reference.GetRandaoMix (epochsPerHistoricalVector randaoMixesOffset beaconStateMinBytes)
open Lantern.Reference.GetSeed
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetSeed.spec
abbrev argsList := Lantern.Reference.GetSeed.argsList
private abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 then 35 + 9000 else 9

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def machine : Lantern.Contract.Machine Args where
  Env := SeedEnv
  Final := Arm64.State
  admissible := fun e m a => HasImage e a.preset ∧
    Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m
  stack := fun e => stack e.toEnv
  exec := fun e => Exec e.toEnv
  returned := fun e => Returned e.toEnv
  samePublic := fun e f => SamePublic e.toEnv f.toEnv ∧ e.shortOffset = f.shortOffset

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def historyImmediate : Preset → BitVec 16 | .mainnet => 1#16 | .minimal => 64#16
private def historyShift : Preset → Nat | .mainnet => 16 | .minimal => 0
private def i3 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 10#5) (historyImmediate p) (historyShift p)
private def i4 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) .LSL 0
private def i5 : Arm64.Instr := .bCond .CS 0x48#64
private def iSubtract : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 2#12 false
private def i6  : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset .sp 0x40#64)
private def i7  : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset .sp 0x48#64)
private def i8  : Arm64.Instr := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 2#5) 0#64)
private def i9  : Arm64.Instr := .str .W32 (.gpr 10#5) (.Offset .sp 0x14#64)
private def i10 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 0x18#64)
private def i11 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0x40#12 false
private def i12 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 0x20#12 false
private abbrev i13 := mixCall
private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x14#12 false
private def i15 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 1#5) 0x2c#16 0
private def iStoreLength : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 0x40#64)
private abbrev iLengthAddress := i11
private def i16 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 0x48#64)
private abbrev i17 := shortCall
private def i18 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)
private def i19 : Arm64.Instr := .ret (.gpr 30#5)
private def i20 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i21 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)
private def i22 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_caller (e : SeedEnv) (p : Preset) (k : Fin 26) :
    decode (callerLinkedWords e p)[k.val]! =
      some (match k.val with
      | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 p | 4 => i4 | 5 => i5
      | 6 => iSubtract | 7 => i6 | 8 => i7 | 9 => i8 | 10 => i9 | 11 => i10 | 12 => i11
      | 13 => i12 | 14 => i13 e | 15 => i14 | 16 => i15 | 17 => iStoreLength | 18 => iLengthAddress
      | 19 => i16 | 20 => i17 e | 21 => i18 | 22 => i19 | 23 => i20 | 24 => i21 | _ => i22) := by
  have hk : k.val < 26 := k.isLt
  have hi : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16 ∨ k.val = 17 ∨ k.val = 18 ∨ k.val = 19 ∨ k.val = 20 ∨ k.val = 21 ∨ k.val = 22 ∨ k.val = 23 ∨ k.val = 24 ∨ k.val = 25 := by omega
  rcases hi with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25
  · rw [h0]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h1]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h2]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h3]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h4]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h5]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h6]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h7]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h8]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h9]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h10]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h11]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h12]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h13]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h14]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; exact decodeBl _)
  · rw [h15]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h16]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h17]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h18]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h19]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h20]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; exact decodeBl _)
  · rw [h21]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h22]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h23]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h24]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)
  · rw [h25]; cases p <;> (simp [callerLinkedWords, presetWords, words0, words1]; decide)

private def m_ldr : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def m_and_m : Arm64.Instr := .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffff#64
private def m_movz_m : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x148#16 0
private def m_movk_m : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def m_and_n : Arm64.Instr := .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0x3f#64
private def m_movz_n : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x1148#16 0
private def mt0 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
private def mt1 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 4#5) (.gpr 3#5) .LSL 5
private def mt2 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 4#5) 0#64)
private def mt3 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0#64)
private def mt4 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 4#5) 0x10#64)
private def mt5 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0x10#64)
private def mt6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def mt7 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_mix_m (k : Fin 12) :
    decode (mixWords .mainnet)[k.val] = some (match k.val with
      | 0 => m_ldr | 1 => m_and_m | 2 => m_movz_m | 3 => m_movk_m
      | 4 => mt0 | 5 => mt1 | 6 => mt2 | 7 => mt3
      | 8 => mt4 | 9 => mt5 | 10 => mt6 | _ => mt7) := by
  revert k; decide

private theorem dec_mix_n (k : Fin 11) :
    decode (mixWords .minimal)[k.val] = some (match k.val with
      | 0 => m_ldr | 1 => m_and_n | 2 => m_movz_n
      | 3 => mt0 | 4 => mt1 | 5 => mt2 | 6 => mt3
      | 7 => mt4 | 8 => mt5 | 9 => mt6 | _ => mt7) := by
  revert k; decide

/-! ## Program Splitting, `DWalk`, and Perm/LazyFree Preservation -/

private theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + (a.toNat - b.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem placedByte {e : SeedEnv} (hfit : e.base.toNat + e.textBytes ≤ 2^64)
    {off len : Nat} (hspan : off + len ≤ e.textBytes) {i : Nat} (hi : i < len) :
    image e (e.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold image Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem callerByte {e : SeedEnv} {p : Preset} (h : HasImage e p)
    (hfit : e.base.toNat + e.textBytes ≤ 2^64) {i : Nat} (hi : i < 104) :
    image e (caller e + BitVec.ofNat 64 i) :=
  placedByte hfit (by have := h.seedBeforeCrypto; omega) hi

private theorem mixCodeSize_le (p : Preset) : 4 * (mixWords p).length ≤ 48 := by
  cases p <;> decide

private theorem mixByte {e : SeedEnv} {p : Preset} (h : HasImage e p)
    (hfit : e.base.toNat + e.textBytes ≤ 2^64) {i : Nat} (hi : i < 48) :
    image e (mix e + BitVec.ofNat 64 i) := by
  have := h.mixBeforeShort
  have := h.shortBeforeSeed
  have := h.seedBeforeCrypto
  simpa [mix] using (placedByte hfit (off := 0) (by omega) hi)

private theorem shortByte {e : SeedEnv} {p : Preset} (h : HasImage e p)
    (hfit : e.base.toNat + e.textBytes ≤ 2^64) {i : Nat} (hi : i < 84) :
    image e (short e + BitVec.ofNat 64 i) :=
  placedByte hfit (by have := h.shortBeforeSeed; have := h.seedBeforeCrypto; omega) hi

private theorem cryptoByte {e : SeedEnv} {p : Preset} (h : HasImage e p)
    (hfit : e.base.toNat + e.textBytes ≤ 2^64) {i : Nat} (hi : i < 896) :
    image e (crypto e + BitVec.ofNat 64 i) :=
  placedByte hfit (by unfold cryptoOffset; have := h.seedBeforeCrypto; omega) hi

private theorem shortBaseNat {e : SeedEnv} {p : Preset} (h : HasImage e p)
    (hfit : e.base.toNat + e.textBytes ≤ 2^64) :
    (short e).toNat = e.base.toNat + e.shortOffset := by
  have := h.shortBeforeSeed
  have := h.seedBeforeCrypto
  unfold short
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofWords_noSyscalls_code_length (base : BitVec 64) (words : List (BitVec 32)) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).code.length = 4 * words.length :=
  ofWords_code_length base words

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32))
    (mem : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded mem ↔
      (Arm64.Program.ofWords base words).CodeLoaded mem := by
  simp [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem codeLoaded_append_split (base : BitVec 64) (w1 w2 : List (BitVec 32))
    (hfit : base.toNat + 4 * (w1.length + w2.length) ≤ 2 ^ 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base (w1 ++ w2) [] Arm64.noSyscalls).CodeLoaded mem) :
    (Arm64.Program.ofWords base w1 [] Arm64.noSyscalls).CodeLoaded mem ∧
    (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2 [] Arm64.noSyscalls).CodeLoaded mem := by
  rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded] at hcl
  obtain ⟨halign, hfit', hbytes⟩ := hcl
  have hbase_app : (Arm64.Program.ofWords base (w1 ++ w2)).base = base := rfl
  rw [hbase_app] at halign hfit' hbytes
  have hlen1 : (Arm64.Program.ofWords base w1).code.length = 4 * w1.length := ofWords_code_length base w1
  have hlen2 : (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code.length = 4 * w2.length :=
    ofWords_code_length _ w2
  have hlen12 : (Arm64.Program.ofWords base (w1 ++ w2)).code.length = 4 * w1.length + 4 * w2.length := by
    rw [ofWords_code_length, List.length_append]; omega
  have hcode_app : (Arm64.Program.ofWords base (w1 ++ w2)).code =
      (Arm64.Program.ofWords base w1).code ++ (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code := by
    simp [Arm64.Program.ofWords, List.flatMap_append]
  constructor
  · rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded]
    refine ⟨halign, ?_, fun i hi => ?_⟩
    · change base.toNat + (Arm64.Program.ofWords base w1).code.length ≤ 2 ^ 64
      rw [hlen1]; rw [hlen12] at hfit'; omega
    · have hi' : i < (Arm64.Program.ofWords base (w1 ++ w2)).code.length := by
        rw [hlen1] at hi; rw [hlen12]; omega
      have hget : (Arm64.Program.ofWords base (w1 ++ w2)).code[i]'hi' =
          (Arm64.Program.ofWords base w1).code[i]'hi := by
        simp only [hcode_app, List.getElem_append_left hi]
      change mem.read8 (base + BitVec.ofNat 64 i) = _ ∧ mem.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
        mem.isLazyFree (base + BitVec.ofNat 64 i) = false
      rw [← hget]
      exact hbytes i hi'
  · rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded]
    by_cases hw2 : w2.length = 0
    · have hw2_nil : w2 = [] := List.eq_nil_of_length_eq_zero hw2
      subst hw2_nil
      have halign2 : (base + BitVec.ofNat 64 (4 * w1.length)).toNat % 4 = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hb := base.isLt
        have hsum : (base.toNat + 4 * w1.length % 2 ^ 64) % 2 ^ 64 % 4 = 0 := by
          omega
        exact hsum
      refine ⟨halign2, ?_, fun i hi => by
        change i < (Arm64.Program.ofWords _ []).code.length at hi
        rw [ofWords_code_length] at hi; omega⟩
      change (base + BitVec.ofNat 64 (4 * w1.length)).toNat + 0 ≤ 2 ^ 64
      have := (base + BitVec.ofNat 64 (4 * w1.length)).isLt; omega
    · have hw1_lt : 4 * w1.length < 2 ^ 64 := by omega
      have hbase2_nat : (base + BitVec.ofNat 64 (4 * w1.length)).toNat = base.toNat + 4 * w1.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1_lt, Nat.mod_eq_of_lt (by omega)]
      have halign2 : (base + BitVec.ofNat 64 (4 * w1.length)).toNat % 4 = 0 := by rw [hbase2_nat]; omega
      refine ⟨halign2, ?_, fun i hi => ?_⟩
      · change (base + BitVec.ofNat 64 (4 * w1.length)).toNat +
            (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code.length ≤ 2 ^ 64
        rw [hlen2, hbase2_nat]; omega
      · have hidx : 4 * w1.length + i < (Arm64.Program.ofWords base (w1 ++ w2)).code.length := by
          rw [hlen2] at hi; rw [hlen12]; omega
        have haddr : base + BitVec.ofNat 64 (4 * w1.length) + BitVec.ofNat 64 i =
            base + BitVec.ofNat 64 (4 * w1.length + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hget : (Arm64.Program.ofWords base (w1 ++ w2)).code[4 * w1.length + i]'hidx =
            (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code[i]'hi := by
          simp only [hcode_app]
          have hge : (Arm64.Program.ofWords base w1).code.length ≤ 4 * w1.length + i := by rw [hlen1]; omega
          rw [List.getElem_append_right hge]
          congr 1; omega
        change mem.read8 ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = _ ∧
          mem.perm ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = some Perm.rx ∧
          mem.isLazyFree ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = false
        rw [haddr, ← hget]
        exact hbytes (4 * w1.length + i) hidx

private theorem fetch_word_list (base : BitVec 64) (words : List (BitVec 32)) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Nat) (hk : k < words.length) (inst : Arm64.Instr)
    (hdec : decode words[k] = some inst) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k)) =
      some inst := by
  have hcl' := (codeLoaded_ofWords_noSyscalls base words mem).mp hcl
  have hf := fetch_word_at base words.toArray mem (by simpa using hcl') ⟨k, by simpa using hk⟩
  simpa [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords] using hf.trans hdec

private theorem fetchMem_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).fetchMem m pc =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem evalInst_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).evalInst inst s =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).evalInst inst s := rfl

private theorem dwalk_ofWords_lift {b1 b2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls) mkEv d s t evs) :
    DWalk (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls) mkEv d s t evs := by
  induction hw with
  | @last s i run fetched isret alive =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [evalInst_ofWords_eq b1 b2 w1 w2] at alive ⊢
    exact .last run fetched isret alive
  | @step d s t i evs run fetched inner rest ih =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [← evalInst_ofWords_eq b2 b1 w2 w1 i s] at ih
    exact .step run fetched inner ih

private theorem dwalk_shift_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s m evs1) (w2 : DWalk prog mkEv k m f evs2) :
    DWalk prog mkEv (d + k + 1) s f (evs1 ++ evs2) := by
  induction w1 with
  | @last s i run fetched isret alive =>
    rw [List.singleton_append]
    have hdepth : depthAfter i (0 + k + 1) = k := by
      have hnc : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
      simp [depthAfter, isret, hnc]
    exact .step run fetched (by omega) (by rw [hdepth]; exact w2)
  | @step d s mid i evs run fetched inner rest ih =>
    rw [List.cons_append]
    have hdepth : depthAfter i (d + k + 1) = depthAfter i d + k + 1 := by
      have hsh := depthAfter_shift i d (k + 1) inner
      omega
    exact .step run fetched (by omega) (by rw [hdepth]; exact ih w2)

private theorem dwalk_bind0 {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv 0 s m evs1) (w2 : DWalk prog mkEv 0 m f evs2) :
    DWalk prog mkEv 1 s f (evs1 ++ evs2) :=
  dwalk_shift_bind w1 w2

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (hcells : ∀ i, i < prog.code.length → m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hcl ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hcl
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hcells i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j : Nat, j < 4 → m.canRead (a + BitVec.ofNat 64 j) 1 = true) :
    m.canRead a 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite4_of_canWrite1 (m : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j : Nat, j < 4 → m.canWrite (a + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite a 4 = true := by
  apply allPerm_of_forall 4
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem allPerm_eq {m1 m2 : Arm64.Memory} (hp : ∀ q, m2.perm q = m1.perm q)
    (pred : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m2.allPerm pred a n = m1.allPerm pred a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm, hp a, ih (a + 1#64)]

private theorem allNoLazyFree_mono {m1 m2 : Arm64.Memory}
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.allNoLazyFree a n = true) :
    m2.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hl a h.1, ih (a + 1#64) h.2⟩

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q)
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.canRead a n = true) :
    m2.canRead a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPerm_eq hp _ a n).trans h.1, allNoLazyFree_mono hl a n h.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  simp only [Arm64.Memory.canWrite, allPerm_eq hp]

/-! ## Perm & LazyFree Preservation Under `Arm64.noSyscalls` -/

private theorem perm_write16 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16) :
    (m.write16 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write16, perm_write8]

private theorem isLazyFree_write16_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16)
    (h : m.isLazyFree p = false) : (m.write16 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write16]; exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) : (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem perm_writeSized (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64) (v : BitVec 64) :
    (m.writeSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _

private theorem isLazyFree_writeSized_false (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64)
    (v : BitVec 64) (h : m.isLazyFree p = false) : (m.writeSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h

private theorem perm_writeSimdSized (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64) (v : BitVec 128) :
    (m.writeSimdSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _
  · exact perm_write128 _ _ _ _

private theorem isLazyFree_writeSimdSized_false (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64)
    (v : BitVec 128) (h : m.isLazyFree p = false) : (m.writeSimdSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h
  · exact isLazyFree_write128_false _ _ _ _ h

private theorem perm_simdStoreRegs (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory) :
    (Arm64.simdStoreRegs sz rd n vt ea m).perm p = m.perm p := by
  induction n generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    rw [ih, perm_writeSimdSized]

private theorem isLazyFree_simdStoreRegs_false (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory)
    (h : m.isLazyFree p = false) :
    (Arm64.simdStoreRegs sz rd n vt ea m).isLazyFree p = false := by
  induction n generalizing vt ea m with
  | zero => exact h
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    exact ih _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ h)

private theorem mem_evalSvc_noSyscalls (s : Arm64.State) :
    (Arm64.evalSvc Arm64.noSyscalls s).mem = s.mem := by
  simp only [Arm64.evalSvc, Arm64.noSyscalls, Arm64.State.setStatus, ite_self]

private theorem mem_optPState (s : Arm64.State) (optPs : Option Arm64.PState) :
    (match optPs with | some ps => s.setPState ps | none => s).mem = s.mem := by
  cases optPs <;> rfl

private theorem mem_addSubImm (w op rd rn imm12 s12 s) :
    (Arm64.execAddSubImm w op rd rn imm12 s12 s).mem = s.mem := by
  simp only [Arm64.execAddSubImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalAddSub w op (s.readReg w rn) _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_logicalImm (w op rd rn mask s) :
    (Arm64.execLogicalImm w op rd rn mask s).mem = s.mem := by
  simp only [Arm64.execLogicalImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalLogical w op (s.readReg w rn) mask s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_moveWide (w op rd imm16 hw s) :
    (Arm64.execMoveWide w op rd imm16 hw s).mem = s.mem := by
  unfold Arm64.execMoveWide; cases op <;> rfl
private theorem mem_bitfield (w op rd rn immr imms s) :
    (Arm64.execBitfield w op rd rn immr imms s).mem = s.mem := by
  simp only [Arm64.execBitfield, Arm64.State.advancePC]; rfl
private theorem mem_logicalShift (w op rd rn rm sh amt s) :
    (Arm64.execLogicalShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execLogicalShift, Arm64.State.advancePC]
  rcases Arm64.evalLogical w op _ _ s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubShift (w op rd rn rm sh amt s) :
    (Arm64.execAddSubShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execAddSubShift, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubExt (w op rd rn rm ext amt s) :
    (Arm64.execAddSubExt w op rd rn rm ext amt s).mem = s.mem := by
  simp only [Arm64.execAddSubExt, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubCarry (w op rd rn rm s) :
    (Arm64.execAddSubCarry w op rd rn rm s).mem = s.mem := by
  simp only [Arm64.execAddSubCarry, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ (some s.pstate.c) with ⟨_, _ | _⟩ <;> rfl
private theorem mem_condCompare (w isSub isImm rn iv rm nzcv cond s) :
    (Arm64.execCondCompare w isSub isImm rn iv rm nzcv cond s).mem = s.mem := by
  unfold Arm64.execCondCompare
  by_cases hc : Arm64.ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte, Arm64.State.advancePC]
    rcases Arm64.evalAddSub w _ _ _ none with ⟨_, _ | _⟩ <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_condSelect (w op rd rn rm cond s) :
    (Arm64.execCondSelect w op rd rn rm cond s).mem = s.mem := rfl
private theorem mem_dataProc1 (w op rd rn s) :
    (Arm64.execDataProc1 w op rd rn s).mem = s.mem := by
  unfold Arm64.execDataProc1; cases op <;> simp only [Arm64.State.advancePC]
  all_goals rfl
private theorem mem_dataProc2 (w op rd rn rm s) :
    (Arm64.execDataProc2 w op rd rn rm s).mem = s.mem := rfl
private theorem mem_dataProc3 (w op rd rn rm ra s) :
    (Arm64.execDataProc3 w op rd rn rm ra s).mem = s.mem := rfl
private theorem mem_applySimdResult (s rd res) :
    (Arm64.applySimdResult s rd res).mem = s.mem := by
  unfold Arm64.applySimdResult; cases res <;> rfl
private theorem mem_ldr (w sz sg rt addr s) :
    (Arm64.execLdr w sz sg rt addr s).mem = s.mem := by
  unfold Arm64.execLdr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canRead (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;> rfl
private theorem mem_ldrLit (w sz sg rt off s) :
    (Arm64.execLdrLit w sz sg rt off s).mem = s.mem := by
  unfold Arm64.execLdrLit
  by_cases h : (!s.mem.canRead (s.pc + off) sz.bytes) = true
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_writeReg32 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_ite {c : Bool} {t e : Arm64.State} {m : Arm64.Memory}
    (ht : t.mem = m) (he : e.mem = m) : (if c = true then t else e).mem = m := by
  cases c <;> simp [ht, he]

private theorem mem_writeReg (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl

private theorem mem_ldp (w sg rt1 rt2 addr s) :
    (Arm64.execLdp w sg rt1 rt2 addr s).mem = s.mem := by
  unfold Arm64.execLdp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
      first
      | rfl
      | (rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;>
          simp only [Arm64.State.advancePC, mem_writeReg, mem_writeReg64])

private theorem perm_lazy_of_mem_eq {s' s : Arm64.State} (h : s'.mem = s.mem) :
    (∀ p, s'.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → s'.mem.isLazyFree p = false) :=
  ⟨fun p => by rw [h], fun p hp => by rw [h]; exact hp⟩

private theorem mem_applySimdSatResult (s rd res sat) :
    (Arm64.applySimdSatResult s rd res sat).mem = s.mem := by
  unfold Arm64.applySimdSatResult; cases res <;> cases sat <;> rfl

private theorem mem_simdLoadRegs (sz : Arm64.SimdMemSize) (m : Arm64.Memory)
    (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs sz m n vt ea s).mem = s.mem := by
  induction n generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [Arm64.simdLoadRegs]; rw [ih]; rfl

private theorem perm_execStr (sz rt addr s p) :
    (Arm64.execStr sz rt addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized]

private theorem lazy_execStr (sz rt addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStr sz rt addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; exact hp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64]
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp

private theorem perm_execStp (w rt1 rt2 addr s p) :
    (Arm64.execStp w rt1 rt2 addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | rfl | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized])

private theorem lazy_execStp (w rt1 rt2 addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStp w rt1 rt2 addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | exact hp | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64] <;>
        exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp))

private theorem execInst_noSyscalls_perm_lazy (inst : Arm64.Instr) (s : Arm64.State) :
    (∀ p, (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false →
      (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.isLazyFree p = false) := by
  have hmem_core : ∀ (f : Arm64.State), f.mem = s.mem →
      (∀ p, f.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) :=
    fun _ => perm_lazy_of_mem_eq
  cases inst with
  | ldr w sz sg rt a => exact perm_lazy_of_mem_eq (mem_ldr w sz sg rt a s)
  | ldrLit w sg rt off => exact perm_lazy_of_mem_eq (mem_ldrLit w _ sg rt off s)
  | str sz rt a => exact ⟨fun p => perm_execStr sz rt a s p, fun p hp => lazy_execStr sz rt a s p hp⟩
  | ldp w sg rt1 rt2 a => exact perm_lazy_of_mem_eq (mem_ldp w sg rt1 rt2 a s)
  | stp w rt1 rt2 a => exact ⟨fun p => perm_execStp w rt1 rt2 a s p, fun p hp => lazy_execStp w rt1 rt2 a s p hp⟩
  | ldnp sz rn rt rt2 off => exact perm_lazy_of_mem_eq (mem_ldp _ false rt rt2 (.Offset rn off) s)
  | stnp sz rn rt rt2 off => exact ⟨fun p => perm_execStp _ rt rt2 (.Offset rn off) s p,
      fun p hp => lazy_execStp _ rt rt2 (.Offset rn off) s p hp⟩
  | addSubImm w op rd rn i12 s12 => exact perm_lazy_of_mem_eq (mem_addSubImm w op rd rn i12 s12 s)
  | logicalImm w op rd rn m => exact perm_lazy_of_mem_eq (mem_logicalImm w op rd rn m s)
  | moveWide w op rd i16 hw => exact perm_lazy_of_mem_eq (mem_moveWide w op rd i16 hw s)
  | bitfield w op rd rn ir is => exact perm_lazy_of_mem_eq (mem_bitfield w op rd rn ir is s)
  | logicalShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_logicalShift w op rd rn rm sh a s)
  | addSubShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_addSubShift w op rd rn rm sh a s)
  | addSubExt w op rd rn rm ex a => exact perm_lazy_of_mem_eq (mem_addSubExt w op rd rn rm ex a s)
  | addSubCarry w op rd rn rm => exact perm_lazy_of_mem_eq (mem_addSubCarry w op rd rn rm s)
  | condCompareReg w b rn rm nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b false rn 0#64 rm nz c s)
  | condCompareImm w b rn i5 nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b true rn _ .xzr nz c s)
  | condSelect w op rd rn rm c => exact perm_lazy_of_mem_eq (mem_condSelect w op rd rn rm c s)
  | dataProc1 w op rd rn => exact perm_lazy_of_mem_eq (mem_dataProc1 w op rd rn s)
  | dataProc2 w op rd rn rm => exact perm_lazy_of_mem_eq (mem_dataProc2 w op rd rn rm s)
  | dataProc3 w op rd rn rm ra => exact perm_lazy_of_mem_eq (mem_dataProc3 w op rd rn rm ra s)
  | cryptoSha2Reg op rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | cryptoSha3Reg op rm rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | system isHalt imm =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    split; · split <;> rfl
    · split; · exact mem_evalSvc_noSyscalls s
      · rfl
  | ldarStlr sz isLoad rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases isLoad <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg]
  | stxr sz _rel rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | stpSimd sz vt1 vt2 a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · cases sz <;> dsimp only <;> split <;>
        first
        | exact hmem_core _ rfl
        | (rcases (Arm64.evalAddrMode s a).2 with _ | ⟨_, _⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩)
  | strSimd sz vt a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases (Arm64.evalAddrMode s a).2 <;> constructor
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
  | st1SinglePost q rm opc sB sz rn vt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · by_cases hc0 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc0, ↓reduceIte]
          split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_write8 _ _ _ _
            · intro p hp; exact isLazyFree_write8_false _ _ _ _ hp
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc1, ↓reduceIte]
            split; · exact hmem_core _ rfl
            · constructor
              · intro p; exact perm_write16 _ _ _ _
              · intro p hp; exact isLazyFree_write16_false _ _ _ _ hp
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc2, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write32 _ _ _ _
                · intro p hp; exact isLazyFree_write32_false _ _ _ _ hp
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write64 _ _ _ _
                · intro p hp; exact isLazyFree_write64_false _ _ _ _ hp
  | stxp sz _rel rs rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              rw [perm_writeSized, perm_writeSized]
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)
  | cas sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ hp⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | casp sz _a _r rs rs2 rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized, perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | atomicRmw op sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact perm_writeSized _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | ldapurStlur sz opc rn rt off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · split
            · exact hmem_core _ rfl
            · split <;> exact hmem_core _ rfl
  | stnpSimd sz vt1 vt2 rn off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · constructor
        · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized]
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)
  | simdLdSt1Single isLoad q postIdx rm opc sB sz rn vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : (!Arm64.validSimdLdSt1Single opc sB sz) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc1, ↓reduceIte]
          cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · exact hmem_core _ rfl
          · split; · exact hmem_core _ rfl
            · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc2, ↓reduceIte]
            cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · exact hmem_core _ rfl
            · split; · exact hmem_core _ rfl
              · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            by_cases hc3 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc3, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
            · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
  | simdLdSt1Multi isLoad q _sz nregs rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
    · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_simdLoadRegs]
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64, mem_simdLoadRegs]
  | simdLdStMulti isLoad q sz selem rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : ((sz == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC]; repeat (first | rfl | split)
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; repeat (first | rfl | split)
  | dcZva rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · constructor
      · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
      · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
  | _ =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    repeat (first
      | rfl
      | apply mem_ite
      | rw [Arm64.State.advancePC]
      | rw [mem_applySimdSatResult]
      | rw [mem_applySimdResult]
      | split)

private theorem dwalk_noSyscalls_perm_lazy {base : BitVec 64} {words : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords base words [] Arm64.noSyscalls) mkEv d s t evs) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false) := by
  induction hw with
  | @last s i _ _ _ _ =>
    exact execInst_noSyscalls_perm_lazy i s
  | @step _ s _ i _ _ _ _ _ ih =>
    have hstep := execInst_noSyscalls_perm_lazy i s
    exact ⟨fun p => (ih.1 p).trans (hstep.1 p), fun p hp => ih.2 p (hstep.2 p hp)⟩


private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : Arm64.PState) (r : Arm64.Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_writeReg64_sp (s : Arm64.State) (v : BitVec 64) (i : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.writeReg64, State.readReg64]

private theorem pc_advancePC (s : Arm64.State) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem pc_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) : (s.writeReg64 r v).pc = s.pc := by cases r <;> rfl
private theorem pc_writeReg32 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 32) : (s.writeReg32 r v).pc = s.pc := rfl
private theorem pc_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).pc = s.pc := rfl
private theorem pc_setPState (s : Arm64.State) (ps : Arm64.PState) : (s.setPState ps).pc = s.pc := rfl

private theorem bv_pc_step (k : Nat) :
    BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

/-! ## Memory Read/Write Byte Helpers -/

private theorem read8_write32_outside (m : Arm64.Memory) (a : Nat) (hfit : Fits a 4)
    (v : BitVec 32) (p : BitVec 64) (hp : ¬Within a 4 p) :
    (m.write32 (addr a) v).read8 p = m.read8 p := by
  unfold Arm64.Memory.write32
  have hne : ∀ k < 4, p ≠ addr a + BitVec.ofNat 64 k := fun k hk heq => by
    apply hp; subst heq; unfold Within; unfold Fits at hfit
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [read8_write8_ne _ _ (hne 3 (by decide)), read8_write8_ne _ _ (hne 2 (by decide)),
    read8_write8_ne _ _ (hne 1 (by decide)), read8_write8_ne _ _ (hne 0 (by decide))]

private theorem read8_write32_outside_at (m : Arm64.Memory) (a : BitVec 64) (hfit : Fits a.toNat 4)
    (v : BitVec 32) (p : BitVec 64) (hp : ¬Within a.toNat 4 p) :
    (m.write32 a v).read8 p = m.read8 p := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]; exact read8_write32_outside m a.toNat hfit v p hp

private theorem read8_write32_byte (m : Arm64.Memory) (a : Nat) (hfit : Fits a 4)
    (v : BitVec 32) (j : Nat) (hj : j < 4) :
    (m.write32 (addr a) v).read8 (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  unfold Arm64.Memory.write32
  have ha_eq : ∀ k < 4, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq; unfold Fits at hfit
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hneq : ∀ k l : Nat, k < 4 → l < 4 → k ≠ l → addr (a + k) ≠ addr (a + l) := by
    intro k l hk hl hne heq
    have hto := congrArg BitVec.toNat heq
    unfold Fits at hfit
    rw [addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
    omega
  rw [ha_eq 0 (by decide), ha_eq 1 (by decide), ha_eq 2 (by decide), ha_eq 3 (by decide)]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hneq 0 3 (by decide) (by decide) (by decide)),
      read8_write8_ne _ _ (hneq 0 2 (by decide) (by decide) (by decide)),
      read8_write8_ne _ _ (hneq 0 1 (by decide) (by decide) (by decide)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 1 3 (by decide) (by decide) (by decide)),
      read8_write8_ne _ _ (hneq 1 2 (by decide) (by decide) (by decide)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 2 3 (by decide) (by decide) (by decide)), read8_write8_eq]
  · rw [read8_write8_eq]

private theorem extract_append4 (b0 b1 b2 b3 : BitVec 8) (j : Nat) (hj : j < 4) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * j) 8 =
      match j with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | _ => b3 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 0 + k < 8
    · rw [dite_eq_left h0]; congr 1; omega
    · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 1 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 1 + k - 8 < 8
      · rw [dite_eq_left h1]; congr 1; omega
      · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 2 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 2 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 2 + k - 8 - 8 < 8
        · rw [dite_eq_left h2]; congr 1; omega
        · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 3 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 3 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 3 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          congr 1; omega

private theorem extract_append8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * j) 8 =
      match j with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | 3 => b3
      | 4 => b4
      | 5 => b5
      | 6 => b6
      | _ => b7 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 0 + k < 8
    · rw [dite_eq_left h0]; congr 1; omega
    · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 1 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 1 + k - 8 < 8
      · rw [dite_eq_left h1]; congr 1; omega
      · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 2 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 2 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 2 + k - 8 - 8 < 8
        · rw [dite_eq_left h2]; congr 1; omega
        · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 3 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 3 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 3 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          by_cases h3 : 8 * 3 + k - 8 - 8 - 8 < 8
          · rw [dite_eq_left h3]; congr 1; omega
          · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 4 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 4 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 4 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          by_cases h3 : 8 * 4 + k - 8 - 8 - 8 < 8
          · omega
          · rw [dite_eq_right h3]
            by_cases h4 : 8 * 4 + k - 8 - 8 - 8 - 8 < 8
            · rw [dite_eq_left h4]; congr 1; omega
            · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 5 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 5 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 5 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          by_cases h3 : 8 * 5 + k - 8 - 8 - 8 < 8
          · omega
          · rw [dite_eq_right h3]
            by_cases h4 : 8 * 5 + k - 8 - 8 - 8 - 8 < 8
            · omega
            · rw [dite_eq_right h4]
              by_cases h5 : 8 * 5 + k - 8 - 8 - 8 - 8 - 8 < 8
              · rw [dite_eq_left h5]; congr 1; omega
              · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 6 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 6 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 6 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          by_cases h3 : 8 * 6 + k - 8 - 8 - 8 < 8
          · omega
          · rw [dite_eq_right h3]
            by_cases h4 : 8 * 6 + k - 8 - 8 - 8 - 8 < 8
            · omega
            · rw [dite_eq_right h4]
              by_cases h5 : 8 * 6 + k - 8 - 8 - 8 - 8 - 8 < 8
              · omega
              · rw [dite_eq_right h5]
                by_cases h6 : 8 * 6 + k - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · rw [dite_eq_left h6]; congr 1; omega
                · omega
  · apply BitVec.eq_of_getElem_eq; intro k hk
    simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_eq_getElem (by omega)]
    simp only [BitVec.getElem_append]
    by_cases h0 : 8 * 7 + k < 8
    · omega
    · rw [dite_eq_right h0]
      by_cases h1 : 8 * 7 + k - 8 < 8
      · omega
      · rw [dite_eq_right h1]
        by_cases h2 : 8 * 7 + k - 8 - 8 < 8
        · omega
        · rw [dite_eq_right h2]
          by_cases h3 : 8 * 7 + k - 8 - 8 - 8 < 8
          · omega
          · rw [dite_eq_right h3]
            by_cases h4 : 8 * 7 + k - 8 - 8 - 8 - 8 < 8
            · omega
            · rw [dite_eq_right h4]
              by_cases h5 : 8 * 7 + k - 8 - 8 - 8 - 8 - 8 < 8
              · omega
              · rw [dite_eq_right h5]
                by_cases h6 : 8 * 7 + k - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · omega
                · rw [dite_eq_right h6]
                  congr 1; omega

private theorem read32_write32_byte_eq (m1 m2 : Arm64.Memory) (src dst : Nat)
    (_hsrc : Fits src 4) (hdst : Fits dst 4) (j : Nat) (hj : j < 4) :
    (m2.write32 (addr dst) (m1.read32 (addr src))).read8 (addr (dst + j)) = m1.read8 (addr (src + j)) := by
  rw [read8_write32_byte m2 dst hdst _ j hj]
  unfold Arm64.Memory.read32
  have ha_eq : ∀ k < 4, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k _ => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha_eq 0 (by decide),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha_eq 1 (by decide),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha_eq 2 (by decide),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha_eq 3 (by decide)]
  rw [extract_append4 _ _ _ _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl

private theorem read8_write64_outside_at (m : Arm64.Memory) (a v p : BitVec 64)
    (hfit : Fits a.toNat 8) (hp : ¬Within a.toNat 8 p) :
    (m.write64 a v).read8 p = m.read8 p := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]; exact read8_write64_outside m a.toNat hfit v p hp

private theorem read8_write64_u64LE_byte (m : Arm64.Memory) (dst : Nat) (hdst : Fits dst 8)
    (v : Nat) (hv : v < 2 ^ 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr dst) (BitVec.ofNat 64 v)).read8 (addr (dst + j)) =
      (UInt8.ofNat (v >>> (8 * j))).toBitVec := by
  rw [read8_write64_byte m dst hdst (BitVec.ofNat 64 v) j hj]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  change v % 2 ^ 64 / 2 ^ (8 * j) % 256 = v / 2 ^ (8 * j) % 256
  rw [Nat.mod_eq_of_lt hv]

private theorem read8_write64_copy_byte (m1 m2 : Arm64.Memory) (src dst : Nat)
    (_hsrc : Fits src 8) (hdst : Fits dst 8) (j : Nat) (hj : j < 8) :
    (m2.write64 (addr dst) (m1.read64 (addr src))).read8 (addr (dst + j)) = m1.read8 (addr (src + j)) := by
  rw [read8_write64_byte m2 dst hdst _ j hj]
  unfold Arm64.Memory.read64
  have ha : ∀ k < 8, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k _ => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by decide),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by decide),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by decide),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by decide),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by decide),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by decide),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by decide),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by decide)]
  rw [extract_append8 _ _ _ _ _ _ _ _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem read64_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem u64At_within_congr (m1 m2 : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (h : ∀ p, Within a 8 p → m1 p = m2 p) :
    u64At m1 a = u64At m2 a := by
  have hb : ∀ j < 8, byteAt m1 (a + j) = byteAt m2 (a + j) := fun j hj => by
    unfold byteAt; apply congrArg UInt8.ofBitVec
    exact h (addr (a + j)) (by unfold Within; unfold Fits at hfit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  suffices ∀ w off, off + w ≤ 8 → readLE m1 (a + off) w = readLE m2 (a + off) w by
    simpa [u64At] using this 8 0 (by omega)
  intro w; induction w with
  | zero => intro _ _; rfl
  | succ w ih =>
    intro off hw; unfold readLE
    have h0 := hb off (by omega)
    have htl := ih (off + 1) (by omega)
    rw [show a + (off + 1) = a + off + 1 by omega] at htl
    rw [h0, htl]

private theorem read64_eq_u64At_within (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hfit : Fits a 8)
    (h : ∀ p, Within a 8 p → mem.read8 p = m p) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  let m' : Lantern.Reference.Memory := fun p => if Within a 8 p then m p else mem.read8 p
  have hm : ∀ p, mem.read8 p = m' p := fun p => by
    dsimp only [m']; split; exact h p (by assumption); rfl
  have h1 := read64_toNat_eq_u64At mem m' hm a
  have h2 : u64At m' a = u64At m a := u64At_within_congr m' m a hfit (fun p hp => by
    dsimp only [m']; rw [ite_eq_left hp])
  apply BitVec.eq_of_toNat_eq
  rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a)]

private theorem read64_write64_self (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) (v : BitVec 64) :
    (m.write64 (addr a) v).read64 (addr a) = v := by
  unfold Arm64.Memory.read64
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq; unfold Fits at hfit
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by decide), read8_write64_byte m a hfit v 0 (by decide),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by decide), read8_write64_byte m a hfit v 1 (by decide),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by decide), read8_write64_byte m a hfit v 2 (by decide),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by decide), read8_write64_byte m a hfit v 3 (by decide),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by decide), read8_write64_byte m a hfit v 4 (by decide),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by decide), read8_write64_byte m a hfit v 5 (by decide),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by decide), read8_write64_byte m a hfit v 6 (by decide),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by decide), read8_write64_byte m a hfit v 7 (by decide)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

private theorem read64_write64_at_self (m : Arm64.Memory) (a : BitVec 64) (hfit : Fits a.toNat 8) (v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]; exact read64_write64_self m a.toNat hfit v

private theorem filter_stack_range_eq_nil (e : Contract.Env) (b : BitVec 64) (n : Nat)
    (h : ∀ j < n, stack e (b + BitVec.ofNat 64 j)) :
    ((List.range n).map (fun j => b + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  simp [h j hj]

/-! ## Caller Instruction Execution Helpers -/

private theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]

private theorem exec_add_imm (svc : Arm64.State → Arm64.State) (rd rn : Arm64.Reg) (imm : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_ldr_gpr_x64 (svc : Arm64.State → Arm64.State) (rt rn : BitVec 5) (s : Arm64.State)
    (hcr : s.mem.canRead (s.readReg64 (.gpr rn)) 8 = true) :
    Arm64.execInstWithSvc svc (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) 0#64)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.readReg64 (.gpr rn)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) 0#64) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) 0#64) = (s.readReg64 (.gpr rn) + 0#64, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, BitVec.add_zero, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg]

private theorem exec_ldr_gpr_w32 (svc : Arm64.State → Arm64.State) (rt rn : BitVec 5) (s : Arm64.State)
    (hcr : s.mem.canRead (s.readReg64 (.gpr rn)) 4 = true) :
    Arm64.execInstWithSvc svc (.ldr .W32 .W32 false (.gpr rt) (.Offset (.gpr rn) 0#64)) s =
      (s.writeReg32 (.gpr rt) (s.mem.read32 (s.readReg64 (.gpr rn)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) 0#64) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) 0#64) = (s.readReg64 (.gpr rn) + 0#64, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, BitVec.add_zero, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg, State.writeReg32]
  simp [BitVec.zeroExtend]

private theorem exec_ldr_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcr : s.mem.canRead (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.sp + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg]

private theorem exec_str_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.str .X64 (.gpr rt) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stur_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.str .X64 (.gpr rt) (.UnscaledOffset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.UnscaledOffset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.UnscaledOffset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_str_sp_w32 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcw : s.mem.canWrite (s.sp + off) 4 = true) :
    Arm64.execInstWithSvc svc (.str .W32 (.gpr rt) (.Offset .sp off)) s =
      (s.setMem (s.mem.write32 (s.sp + off) ((s.readReg64 (.gpr rt)).truncate 32))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_movz_64 (svc : Arm64.State → Arm64.State) (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_movk_64 (svc : Arm64.State → Arm64.State) (rd : Arm64.Reg)
    (imm16 : BitVec 16) (hw : Nat) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.moveWide .W64 .MOVK rd imm16 hw) s =
      let old := s.readReg64 rd
      let mask : BitVec 64 := ~~~((0xffff#64 : BitVec 64) <<< hw)
      let res := (old &&& mask) ||| ((imm16.zeroExtend 64) <<< hw)
      (s.writeReg64 rd res).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg, State.readReg]

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y = (x + y, none) := by
  simp only [evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res]

private theorem evalLogical_W64_AND (x y : BitVec 64) (ps : PState) :
    evalLogical .W64 .AND x y ps = (x &&& y, none) := rfl

private theorem exec_logical_imm_64 (svc : Arm64.State → Arm64.State) (rd rn : Arm64.Reg)
    (mask : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.logicalImm .W64 .AND rd rn mask) s =
      (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalImm, evalLogical_W64_AND, State.writeReg, State.readReg]

private theorem exec_adds_64 (svc : Arm64.State → Arm64.State) (rd rn rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubShift .W64 .ADDS rd rn rm .LSL 0) s =
      let x := s.readReg64 rn
      let y := s.readReg64 rm
      ((s.writeReg64 rd (x + y)).setPState (AddWithCarry64 x y false).2).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64,
    Arm64.evalAddSub, addWithCarry64_false_res, State.writeReg, State.readReg]

private theorem exec_ldp_post_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcr0 : s.mem.canRead s.sp 8 = true)
    (hcr1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) s =
      ((((s.writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64 (.gpr 30#5)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + off)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp off) = (s.sp, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr0, hcr1, Bool.and_self, Arm64.Memory.readSized, State.writeReg]
  rfl

private theorem bv64_and_mask_mod (n k : Nat) (_hn : n < 2 ^ 64) (hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]
  have hpow : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  by_cases hik : i < k
  · have htb : (2 ^ k - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
    simp [hik, htb]
  · have htb : (2 ^ k - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hik]
    simp [hik, htb]

private theorem mix_bounds (p : Preset) :
    randaoMixesOffset p + 32 * epochsPerHistoricalVector p ≤ beaconStateMinBytes p := by
  cases p <;> decide

/-! ## Callee 1 Execution (`lantern_get_randao_mix` at `+92`) -/

private def mixPCs (base : BitVec 64) (p : Preset) : List (BitVec 64) :=
  match p with
  | .mainnet => [base, base + 4#64, base + 8#64, base + 12#64, base + 16#64, base + 20#64, base + 24#64, base + 28#64, base + 32#64, base + 36#64, base + 40#64, base + 44#64]
  | .minimal => [base, base + 4#64, base + 8#64, base + 12#64, base + 16#64, base + 20#64, base + 24#64, base + 28#64, base + 32#64, base + 36#64, base + 40#64]

private theorem step_mix_call (prog : Arm64.Program) (base callerBase : BitVec 64) (callerImage : List (BitVec 32)) (p : Preset) (s0 : Arm64.State)
    (stateNat shiftedEpNat scratchOutNat : Nat)
    (hprog : prog = Arm64.Program.ofWords callerBase callerImage [] Arm64.noSyscalls)
    (hload_mix : (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).CodeLoaded s0.mem)
    (hrun0 : s0.status = .Running)
    (hpc0 : s0.pc = base)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr stateNat)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr shiftedEpNat)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr scratchOutNat)
    (hStateFit : Fits stateNat (beaconStateMinBytes p))
    (_hEpFit : Fits shiftedEpNat 8)
    (hOutFit : Fits scratchOutNat 32)
    (hEpPerm : s0.mem.canRead (addr shiftedEpNat) 8 = true)
    (hSrcPerm : ∀ k < 32, s0.mem.canRead (addr (stateNat + randaoMixesOffset p +
        32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) + k)) 1 = true)
    (hOutPerm : ∀ k < 32, s0.mem.canWrite (addr (scratchOutNat + k)) 1 = true)
    (hSrcNotOut : ∀ j < 32, ¬Within scratchOutNat 32 (addr (stateNat + randaoMixesOffset p +
        32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) + j)))
    (hOutNotMixCode : ∀ k < 32, ¬Within base.toNat (4 * (mixWords p).length) (addr (scratchOutNat + k))) :
    ∃ (fMix : Arm64.State) (evsMix : List Event),
      DWalk prog mkEvent 0 s0 fMix evsMix ∧
      evsMix.length = (mixWords p).length ∧
      evsMix.map Event.pc = mixPCs base p ∧
      fMix.status = .Running ∧
      fMix.pc = s0.readReg64 (.gpr 30#5) ∧
      fMix.sp = s0.sp ∧
      fMix.spAligned = s0.spAligned ∧
      fMix.pstate = s0.pstate ∧
      fMix.readReg64 (.gpr 3#5) =
        BitVec.ofNat 64 (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) ∧
      fMix.readReg64 (.gpr 4#5) =
        addr (stateNat + randaoMixesOffset p +
          32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p)) ∧
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 16#5 → r ≠ 17#5 → r ≠ 31#5 →
        fMix.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
      (∀ q, fMix.mem.perm q = s0.mem.perm q) ∧
      (∀ q, s0.mem.isLazyFree q = false → fMix.mem.isLazyFree q = false) ∧
      (∀ q, ¬Within scratchOutNat 32 q → fMix.mem.read8 q = s0.mem.read8 q) ∧
      (∀ j < 32, fMix.mem.read8 (addr (scratchOutNat + j)) =
        s0.mem.read8 (addr (stateNat + randaoMixesOffset p +
          32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) + j))) ∧
      (∀ ev ∈ evsMix, ev.low = s0.sp ∧ ev.target = none) ∧
      ((evsMix.flatMap Event.accesses).filter fun a => a.write == false) =
        [⟨false, addr shiftedEpNat, 8⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p)), 8⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p)) + 8#64, 8⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) + 16), 8⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read8 shiftedEpNat % epochsPerHistoricalVector p) + 16) + 8#64, 8⟩] ∧
      ((evsMix.flatMap Event.accesses).filter fun a => a.write == true) =
        [⟨true, addr scratchOutNat, 8⟩, ⟨true, addr scratchOutNat + 8#64, 8⟩,
         ⟨true, addr (scratchOutNat + 16), 8⟩, ⟨true, addr (scratchOutNat + 16) + 8#64, 8⟩] := by
  have hfetch_mix : ∀ (s : Arm64.State) (k : Nat) (hk : k < (mixWords p).length) (inst : Arm64.Instr),
      (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = base + BitVec.ofNat 64 (4 * k) →
      decode (mixWords p)[k] = some inst →
      prog.fetchMem s.mem s.pc = some inst := by
    intro s k hk inst hcl hpc hdec
    rw [hprog, fetchMem_ofWords_eq callerBase base callerImage (mixWords p), hpc]
    exact fetch_word_list base (mixWords p) s.mem hcl k hk inst hdec
  let epVal := u64At s0.mem.read8 shiftedEpNat
  have hep_lt : epVal < 2 ^ 64 := Lantern.Reference.GetRandaoMix.u64At_lt s0.mem.read8 shiftedEpNat
  let idx := epVal % epochsPerHistoricalVector p
  have hidx_lt : idx < epochsPerHistoricalVector p := by
    dsimp only [idx]; apply Nat.mod_lt; cases p <;> decide
  have hidx_bound : idx < 65536 := by
    have h := hidx_lt; cases p <;> simp_all [epochsPerHistoricalVector]; omega
  let src := stateNat + randaoMixesOffset p + 32 * idx
  have hmix := mix_bounds p
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; dsimp only [src]; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit8 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit16 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit24 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hOutFit0 : Fits scratchOutNat 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit8 : Fits (scratchOutNat + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit16 : Fits (scratchOutNat + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit24 : Fits (scratchOutNat + 24) 8 := by unfold Fits at hOutFit ⊢; omega
  have hCanR_src0 : s0.mem.canRead (addr src) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr src) fun j hj => by
      rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
      exact hSrcPerm j (by omega)
  have hCanR_src8 : s0.mem.canRead (addr (src + 8)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (src + 8)) fun j hj => by
      rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
      exact hSrcPerm (8 + j) (by omega)
  have hCanR_src16 : s0.mem.canRead (addr (src + 16)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (src + 16)) fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
      exact hSrcPerm (16 + j) (by omega)
  have hCanR_src24 : s0.mem.canRead (addr (src + 24)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (src + 24)) fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
      exact hSrcPerm (24 + j) (by omega)
  have hCanW_out0 : s0.mem.canWrite (addr scratchOutNat) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (addr scratchOutNat) fun j hj => by
      rw [addr_add_nat scratchOutNat j (by unfold Fits at hOutFit; omega)]
      exact hOutPerm j (by omega)
  have hCanW_out8 : s0.mem.canWrite (addr (scratchOutNat + 8)) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (addr (scratchOutNat + 8)) fun j hj => by
      rw [addr_add_nat (scratchOutNat + 8) j (by unfold Fits at hOutFit; omega), show scratchOutNat + 8 + j = scratchOutNat + (8 + j) by omega]
      exact hOutPerm (8 + j) (by omega)
  have hCanW_out16 : s0.mem.canWrite (addr (scratchOutNat + 16)) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (addr (scratchOutNat + 16)) fun j hj => by
      rw [addr_add_nat (scratchOutNat + 16) j (by unfold Fits at hOutFit; omega), show scratchOutNat + 16 + j = scratchOutNat + (16 + j) by omega]
      exact hOutPerm (16 + j) (by omega)
  have hCanW_out24 : s0.mem.canWrite (addr (scratchOutNat + 24)) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (addr (scratchOutNat + 24)) fun j hj => by
      rw [addr_add_nat (scratchOutNat + 24) j (by unfold Fits at hOutFit; omega), show scratchOutNat + 24 + j = scratchOutNat + (24 + j) by omega]
      exact hOutPerm (24 + j) (by omega)
  have run_tail : ∀ (tailK : Nat) (htailK : tailK = match p with | .mainnet => 4 | .minimal => 3)
      (sMid : Arm64.State),
      sMid.status = .Running →
      sMid.pc = base + BitVec.ofNat 64 (4 * tailK) →
      sMid.sp = s0.sp →
      sMid.spAligned = s0.spAligned →
      sMid.pstate = s0.pstate →
      sMid.mem = s0.mem →
      sMid.readReg64 (.gpr 0#5) = addr stateNat →
      sMid.readReg64 (.gpr 2#5) = addr scratchOutNat →
      sMid.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx →
      sMid.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (randaoMixesOffset p) →
      (∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 → sMid.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) →
      ∃ (fMix : Arm64.State) (evsTail : List Event),
        DWalk prog mkEvent 0 sMid fMix evsTail ∧
        evsTail.length = 8 ∧
        evsTail.map Event.pc = [
          base + BitVec.ofNat 64 (4 * tailK),
          base + BitVec.ofNat 64 (4 * (tailK + 1)),
          base + BitVec.ofNat 64 (4 * (tailK + 2)),
          base + BitVec.ofNat 64 (4 * (tailK + 3)),
          base + BitVec.ofNat 64 (4 * (tailK + 4)),
          base + BitVec.ofNat 64 (4 * (tailK + 5)),
          base + BitVec.ofNat 64 (4 * (tailK + 6)),
          base + BitVec.ofNat 64 (4 * (tailK + 7))] ∧
        fMix.status = .Running ∧
        fMix.pc = s0.readReg64 (.gpr 30#5) ∧
        fMix.sp = s0.sp ∧
        fMix.spAligned = s0.spAligned ∧
        fMix.pstate = s0.pstate ∧
        fMix.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx ∧
        fMix.readReg64 (.gpr 4#5) = addr src ∧
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 16#5 → r ≠ 17#5 → r ≠ 31#5 →
          fMix.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
        (∀ q, fMix.mem.perm q = s0.mem.perm q) ∧
        (∀ q, s0.mem.isLazyFree q = false → fMix.mem.isLazyFree q = false) ∧
        (∀ q, ¬Within scratchOutNat 32 q → fMix.mem.read8 q = s0.mem.read8 q) ∧
        (∀ j < 32, fMix.mem.read8 (addr (scratchOutNat + j)) = s0.mem.read8 (addr (src + j))) ∧
        (∀ ev ∈ evsTail, ev.low = s0.sp ∧ ev.target = none) ∧
        ((evsTail.flatMap Event.accesses).filter fun a => a.write == false) =
          [⟨false, addr src, 8⟩, ⟨false, addr src + 8#64, 8⟩,
           ⟨false, addr (src + 16), 8⟩, ⟨false, addr (src + 16) + 8#64, 8⟩] ∧
        ((evsTail.flatMap Event.accesses).filter fun a => a.write == true) =
          [⟨true, addr scratchOutNat, 8⟩, ⟨true, addr scratchOutNat + 8#64, 8⟩,
           ⟨true, addr (scratchOutNat + 16), 8⟩, ⟨true, addr (scratchOutNat + 16) + 8#64, 8⟩] := by
    intro tailK htailK sMid hMRun hMPc hMSp hMSpAl hMPS hMMem hMX0 hMX2 hMX3 hMX16 hMOther
    have hdecT : ∀ k : Fin 8, Arm64.decode ((mixWords p)[tailK + k.val]'(by rw [mixWords_length]; cases p <;> simp_all <;> omega)) =
        some (match k.val with | 0 => mt0 | 1 => mt1 | 2 => mt2 | 3 => mt3 | 4 => mt4 | 5 => mt5 | 6 => mt6 | _ => mt7) := by
      intro k
      rcases k with ⟨k, hk⟩
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      cases p <;> subst tailK <;> rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using dec_mix_m ⟨4, by decide⟩
      · simpa using dec_mix_m ⟨5, by decide⟩
      · simpa using dec_mix_m ⟨6, by decide⟩
      · simpa using dec_mix_m ⟨7, by decide⟩
      · simpa using dec_mix_m ⟨8, by decide⟩
      · simpa using dec_mix_m ⟨9, by decide⟩
      · simpa using dec_mix_m ⟨10, by decide⟩
      · simpa using dec_mix_m ⟨11, by decide⟩
      · simpa using dec_mix_n ⟨3, by decide⟩
      · simpa using dec_mix_n ⟨4, by decide⟩
      · simpa using dec_mix_n ⟨5, by decide⟩
      · simpa using dec_mix_n ⟨6, by decide⟩
      · simpa using dec_mix_n ⟨7, by decide⟩
      · simpa using dec_mix_n ⟨8, by decide⟩
      · simpa using dec_mix_n ⟨9, by decide⟩
      · simpa using dec_mix_n ⟨10, by decide⟩
    have hNotCodeW : ∀ (base_w : Nat) (hsub : ∀ j < 8, Within scratchOutNat 32 (addr (base_w + j))) (hfw : Fits base_w 8) (i : Nat),
        i < (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).code.length →
        ¬Within base_w 8 ((Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).base + BitVec.ofNat 64 i) := by
      intro base_w hsub hfw i hi hw
      have hlen : (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).code.length = 4 * (mixWords p).length := by
        change (Arm64.Program.ofWords base (mixWords p)).code.length = 4 * (mixWords p).length
        exact ofWords_code_length base (mixWords p)
      have hb_Base : (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).base = base := rfl
      rw [hb_Base] at hw; rw [hlen] at hi
      have hload_mix' := hload_mix
      rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded] at hload_mix'
      obtain ⟨_, hfitL, _⟩ := hload_mix'
      have hfitL' : base.toNat + 4 * (mixWords p).length ≤ 2 ^ 64 := by
        change (Arm64.Program.ofWords base (mixWords p)).base.toNat +
          (Arm64.Program.ofWords base (mixWords p)).code.length ≤ 2 ^ 64 at hfitL
        dsimp only [Arm64.Program.ofWords] at hfitL
        rw [← hlen]
        exact hfitL
      have hlen_le : 4 * (mixWords p).length ≤ 48 := by cases p <;> decide
      have hi_lt : i < 2 ^ 64 := by omega
      have hi_nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
      have hna : (base + BitVec.ofNat 64 i).toNat = base.toNat + i :=
        (bv_add_toNat (by rw [hi_nat]; omega)).trans (by rw [hi_nat])
      unfold Within at hw; rw [hna] at hw
      let off := (base.toNat + i) - base_w
      have hoff : off < 8 := by dsimp only [off]; omega
      have haddr_eq : addr (base_w + off) = base + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq; unfold Fits at hfw
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [off]; omega), hna]
        dsimp only [off]; omega
      have hin32 := hsub off hoff; rw [haddr_eq] at hin32; unfold Within at hin32
      have hlt32 : scratchOutNat < 2 ^ 64 ∧ scratchOutNat + 32 ≤ 2 ^ 64 := by unfold Fits at hOutFit; omega
      let k := (base.toNat + i) - scratchOutNat
      have hk : k < 32 := by dsimp only [k]; omega
      have haddr_k : addr (scratchOutNat + k) = base + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [k]; omega), hna]
        dsimp only [k]; omega
      apply hOutNotMixCode k hk
      rw [haddr_k]; unfold Within; rw [hna]; omega
    -- Step 0: mt0 (add x4, x0, x16)
    have hf0 : prog.fetchMem sMid.mem sMid.pc = some mt0 := by
      exact hfetch_mix sMid tailK (by rw [mixWords_length, htailK]; cases p <;> decide) mt0 (by rw [hMMem]; exact hload_mix) hMPc (by simpa using hdecT ⟨0, by decide⟩)
    obtain ⟨t1, ht1_raw⟩ : ∃ t1, t1 = prog.evalInst mt0 sMid := ⟨_, rfl⟩
    have hSum0 : addr stateNat + BitVec.ofNat 64 (randaoMixesOffset p) = addr (stateNat + randaoMixesOffset p) :=
      addr_add_nat stateNat (randaoMixesOffset p) (by unfold Fits at hStateFit; omega)
    have t1_eq : t1 = (sMid.writeReg64 (.gpr 4#5) (addr (stateNat + randaoMixesOffset p))).advancePC := by
      rw [ht1_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt0, execAddSubShift, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
        Nat.zero_mod, BitVec.shiftLeft_zero, evalAddSub_W64_ADD, hMX0, hMX16, hSum0,
        Arm64.State.writeReg, Arm64.State.writeReg64]
    have ht1_run : t1.status = .Running := by rw [t1_eq]; exact hMRun
    have ht1_pc : t1.pc = base + BitVec.ofNat 64 (4 * (tailK + 1)) := by
      rw [t1_eq, pc_advancePC, pc_writeReg64, hMPc, BitVec.add_assoc]; exact congrArg (base + ·) (bv_pc_step tailK)
    have ht1_sp : t1.sp = s0.sp := by rw [t1_eq]; exact hMSp
    have ht1_mem : t1.mem = s0.mem := by rw [t1_eq]; exact hMMem
    have ht1_x4 : t1.readReg64 (.gpr 4#5) = addr (stateNat + randaoMixesOffset p) := by
      rw [t1_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 4#5 (by decide) _
    have ht1_x3 : t1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
      rw [t1_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ _ _ _ (by decide)).trans hMX3
    -- Step 1: mt1 (add x4, x4, x3, lsl #5)
    have hf1 : prog.fetchMem t1.mem t1.pc = some mt1 := by
      exact hfetch_mix t1 (tailK + 1) (by rw [mixWords_length, htailK]; cases p <;> decide) mt1 (by rw [ht1_mem]; exact hload_mix) ht1_pc (by simpa using hdecT ⟨1, by decide⟩)
    obtain ⟨t2, ht2_raw⟩ : ∃ t2, t2 = prog.evalInst mt1 t1 := ⟨_, rfl⟩
    have hShift32 : (BitVec.ofNat 64 idx <<< 5) = BitVec.ofNat 64 (32 * idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by rw [show 2 ^ 5 = 32 by decide]; omega),
        Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 64), Nat.mul_comm]
    have hSum1 : addr (stateNat + randaoMixesOffset p) + BitVec.ofNat 64 (32 * idx) = addr src :=
      addr_add_nat _ _ (by unfold Fits at hsrc_fit; dsimp only [src] at hsrc_fit; omega)
    have t2_eq : t2 = (t1.writeReg64 (.gpr 4#5) (addr src)).advancePC := by
      rw [ht2_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt1, execAddSubShift, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
        show (5 % 64) = 5 from rfl, ht1_x4, ht1_x3, hShift32, evalAddSub_W64_ADD, hSum1,
        Arm64.State.writeReg]
    have ht2_run : t2.status = .Running := by rw [t2_eq]; exact ht1_run
    have ht2_pc : t2.pc = base + BitVec.ofNat 64 (4 * (tailK + 2)) := by
      rw [t2_eq, pc_advancePC, pc_writeReg64, ht1_pc, BitVec.add_assoc]
      exact congrArg (base + ·) (by rw [bv_pc_step (tailK + 1), show tailK + 1 + 1 = tailK + 2 by omega])
    have ht2_sp : t2.sp = s0.sp := by rw [t2_eq]; exact ht1_sp
    have ht2_mem : t2.mem = s0.mem := by rw [t2_eq]; exact ht1_mem
    have ht2_x4 : t2.readReg64 (.gpr 4#5) = addr src := by
      rw [t2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 4#5 (by decide) _
    -- Step 2: mt2 (ldp x16, x17, [x4])
    have hf2 : prog.fetchMem t2.mem t2.pc = some mt2 := by
      exact hfetch_mix t2 (tailK + 2) (by rw [mixWords_length, htailK]; cases p <;> decide) mt2 (by rw [ht2_mem]; exact hload_mix) ht2_pc (by simpa using hdecT ⟨2, by decide⟩)
    obtain ⟨t3, ht3_raw⟩ : ∃ t3, t3 = prog.evalInst mt2 t2 := ⟨_, rfl⟩
    let v0 := s0.mem.read64 (addr src)
    let v1 := s0.mem.read64 (addr (src + 8))
    let v2 := s0.mem.read64 (addr (src + 16))
    let v3 := s0.mem.read64 (addr (src + 24))
    have hAddSrc8 : addr src + 8#64 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
    have t3_eq : t3 = ((t2.writeReg64 (.gpr 16#5) v0).writeReg64 (.gpr 17#5) v1).advancePC := by
      rw [ht3_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt2, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, ht2_x4, BitVec.add_zero, MemWidth.bytes, ht2_mem, hAddSrc8,
        hCanR_src0, hCanR_src8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
        Arm64.Memory.readSized, Arm64.State.writeReg]
      rfl
    have ht3_run : t3.status = .Running := by rw [t3_eq]; exact ht2_run
    have ht3_pc : t3.pc = base + BitVec.ofNat 64 (4 * (tailK + 3)) := by
      rw [t3_eq, pc_advancePC, pc_writeReg64, pc_writeReg64, ht2_pc, BitVec.add_assoc]; exact congrArg (base + ·) (by rw [bv_pc_step (tailK + 2), show tailK + 2 + 1 = tailK + 3 by omega])
    have ht3_sp : t3.sp = s0.sp := by rw [t3_eq]; exact ht2_sp
    have ht3_mem : t3.mem = s0.mem := by rw [t3_eq]; exact ht2_mem
    have ht3_x2 : t3.readReg64 (.gpr 2#5) = addr scratchOutNat := by
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        t2_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), t1_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff _ _ _ _ (by decide)).trans hMX2
    have ht3_x4 : t3.readReg64 (.gpr 4#5) = addr src := by
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact ht2_x4
    have ht3_x16 : t3.readReg64 (.gpr 16#5) = v0 := by
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact writeReg64_readReg64_same _ 16#5 (by decide) _
    have ht3_x17 : t3.readReg64 (.gpr 17#5) = v1 := by
      rw [t3_eq, readReg64_advancePC]
      exact writeReg64_readReg64_same _ 17#5 (by decide) _
    -- Step 3: mt3 (stp x16, x17, [x2])
    have hf3 : prog.fetchMem t3.mem t3.pc = some mt3 := by
      exact hfetch_mix t3 (tailK + 3) (by rw [mixWords_length, htailK]; cases p <;> decide) mt3 (by rw [ht3_mem]; exact hload_mix) ht3_pc (by simpa using hdecT ⟨3, by decide⟩)
    obtain ⟨t4, ht4_raw⟩ : ∃ t4, t4 = prog.evalInst mt3 t3 := ⟨_, rfl⟩
    have hAddOut8 : addr scratchOutNat + 8#64 = addr (scratchOutNat + 8) := addr_add_nat scratchOutNat 8 (by unfold Fits at hOutFit; omega)
    let mem1 := (s0.mem.write64 (addr scratchOutNat) v0).write64 (addr (scratchOutNat + 8)) v1
    have t4_eq : t4 = (t3.setMem mem1).advancePC := by
      rw [ht4_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt3, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, ht3_x2, BitVec.add_zero, MemWidth.bytes, ht3_mem, hAddOut8,
        hCanW_out0, hCanW_out8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
        ht3_x16, ht3_x17, Arm64.Memory.writeSized]
      rfl
    have ht4_run : t4.status = .Running := by rw [t4_eq]; exact ht3_run
    have ht4_pc : t4.pc = base + BitVec.ofNat 64 (4 * (tailK + 4)) := by
      rw [t4_eq, pc_advancePC, pc_setMem, ht3_pc, BitVec.add_assoc]; exact congrArg (base + ·) (bv_pc_step (tailK + 3))
    have ht4_sp : t4.sp = s0.sp := by rw [t4_eq]; exact ht3_sp
    have ht4_mem : t4.mem = mem1 := by rw [t4_eq]; rfl
    have hm1_perm : ∀ q, mem1.perm q = s0.mem.perm q := fun q => by dsimp only [mem1]; simp [perm_write64]
    have hm1_lazy : ∀ q, s0.mem.isLazyFree q = false → mem1.isLazyFree q = false := fun q hq => by
      dsimp only [mem1]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
    have hLoaded1 : (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).CodeLoaded mem1 := by
      refine codeLoaded_of_mem_eq hload_mix (fun i hi => ?_) hm1_perm hm1_lazy
      have hnw0 := hNotCodeW scratchOutNat (fun j hj => by
        unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hOutFit0 i hi
      have hnw8 := hNotCodeW (scratchOutNat + 8) (fun j hj => by
        unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hOutFit8 i hi
      dsimp only [mem1]
      rw [read8_write64_outside _ _ hOutFit8 _ _ hnw8, read8_write64_outside _ _ hOutFit0 _ _ hnw0]
    have hm1_pres : ∀ q, ¬Within scratchOutNat 32 q → mem1.read8 q = s0.mem.read8 q := fun q hnw => by
      dsimp only [mem1]
      have h0 : ¬Within scratchOutNat 8 q := fun h => hnw ⟨h.1, by unfold Within at h; omega⟩
      have h8 : ¬Within (scratchOutNat + 8) 8 q := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      rw [read8_write64_outside _ _ hOutFit8 _ _ h8, read8_write64_outside _ _ hOutFit0 _ _ h0]
    -- Step 4: mt4 (ldp x16, x17, [x4, #16])
    have hf4 : prog.fetchMem t4.mem t4.pc = some mt4 := by
      exact hfetch_mix t4 (tailK + 4) (by rw [mixWords_length, htailK]; cases p <;> decide) mt4 (by rw [ht4_mem]; exact hLoaded1) ht4_pc (by simpa using hdecT ⟨4, by decide⟩)
    obtain ⟨t5, ht5_raw⟩ : ∃ t5, t5 = prog.evalInst mt4 t4 := ⟨_, rfl⟩
    have ht4_x4 : t4.readReg64 (.gpr 4#5) = addr src := by rw [t4_eq]; exact ht3_x4
    have ht4_x2 : t4.readReg64 (.gpr 2#5) = addr scratchOutNat := by rw [t4_eq]; exact ht3_x2
    have hAddSrc16 : addr src + 16#64 = addr (src + 16) := addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    have hAddSrc24 : addr (src + 16) + 8#64 = addr (src + 24) := addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
    have hm1_r16 : mem1.read64 (addr (src + 16)) = v2 :=
      read64_of_read8_eq mem1 s0.mem _ fun j hj => by
        rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
        exact hm1_pres _ (hSrcNotOut (16 + j) (by omega))
    have hm1_r24 : mem1.read64 (addr (src + 24)) = v3 :=
      read64_of_read8_eq mem1 s0.mem _ fun j hj => by
        rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
        exact hm1_pres _ (hSrcNotOut (24 + j) (by omega))
    have hCanR_m1_16 : mem1.canRead (addr (src + 16)) 8 = true := canRead_of_perm_mono hm1_perm hm1_lazy _ _ hCanR_src16
    have hCanR_m1_24 : mem1.canRead (addr (src + 24)) 8 = true := canRead_of_perm_mono hm1_perm hm1_lazy _ _ hCanR_src24
    have t5_eq : t5 = ((t4.writeReg64 (.gpr 16#5) v2).writeReg64 (.gpr 17#5) v3).advancePC := by
      rw [ht5_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt4, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, ht4_x4, MemWidth.bytes, ht4_mem, hAddSrc16, hAddSrc24,
        hCanR_m1_16, hCanR_m1_24, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
        Arm64.Memory.readSized, hm1_r16, hm1_r24, Arm64.State.writeReg]
    have ht5_run : t5.status = .Running := by rw [t5_eq]; exact ht4_run
    have ht5_pc : t5.pc = base + BitVec.ofNat 64 (4 * (tailK + 5)) := by
      rw [t5_eq, pc_advancePC, pc_writeReg64, pc_writeReg64, ht4_pc, BitVec.add_assoc]; exact congrArg (base + ·) (by rw [bv_pc_step (tailK + 4), show tailK + 4 + 1 = tailK + 5 by omega])
    have ht5_sp : t5.sp = s0.sp := by rw [t5_eq]; exact ht4_sp
    have ht5_mem : t5.mem = mem1 := by rw [t5_eq]; exact ht4_mem
    have ht5_x2 : t5.readReg64 (.gpr 2#5) = addr scratchOutNat := by
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact ht4_x2
    have ht5_x16 : t5.readReg64 (.gpr 16#5) = v2 := by
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
    have ht5_x17 : t5.readReg64 (.gpr 17#5) = v3 := by
      rw [t5_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 17#5 (by decide) _
    -- Step 5: mt5 (stp x16, x17, [x2, #16])
    have hf5 : prog.fetchMem t5.mem t5.pc = some mt5 := by
      exact hfetch_mix t5 (tailK + 5) (by rw [mixWords_length, htailK]; cases p <;> decide) mt5 (by rw [ht5_mem]; exact hLoaded1) ht5_pc (by simpa using hdecT ⟨5, by decide⟩)
    obtain ⟨t6, ht6_raw⟩ : ∃ t6, t6 = prog.evalInst mt5 t5 := ⟨_, rfl⟩
    have hAddOut16 : addr scratchOutNat + 16#64 = addr (scratchOutNat + 16) := addr_add_nat scratchOutNat 16 (by unfold Fits at hOutFit; omega)
    have hAddOut24 : addr (scratchOutNat + 16) + 8#64 = addr (scratchOutNat + 24) := addr_add_nat (scratchOutNat + 16) 8 (by unfold Fits at hOutFit; omega)
    let mem2 := (mem1.write64 (addr (scratchOutNat + 16)) v2).write64 (addr (scratchOutNat + 24)) v3
    have hCanW_m1_16 : mem1.canWrite (addr (scratchOutNat + 16)) 8 = true := (canWrite_of_perm_eq hm1_perm _ _).trans hCanW_out16
    have hCanW_m1_24 : mem1.canWrite (addr (scratchOutNat + 24)) 8 = true := (canWrite_of_perm_eq hm1_perm _ _).trans hCanW_out24
    have t6_eq : t6 = (t5.setMem mem2).advancePC := by
      rw [ht6_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [mt5, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, ht5_x2, MemWidth.bytes, ht5_mem, hAddOut16, hAddOut24,
        hCanW_m1_16, hCanW_m1_24, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
        ht5_x16, ht5_x17, Arm64.Memory.writeSized]
      rfl
    have ht6_run : t6.status = .Running := by rw [t6_eq]; exact ht5_run
    have ht6_pc : t6.pc = base + BitVec.ofNat 64 (4 * (tailK + 6)) := by
      rw [t6_eq, pc_advancePC, pc_setMem, ht5_pc, BitVec.add_assoc]; exact congrArg (base + ·) (bv_pc_step (tailK + 5))
    have ht6_sp : t6.sp = s0.sp := by rw [t6_eq]; exact ht5_sp
    have ht6_mem : t6.mem = mem2 := by rw [t6_eq]; rfl
    have hm2_perm : ∀ q, mem2.perm q = s0.mem.perm q := fun q => by dsimp only [mem2]; simp [perm_write64, hm1_perm]
    have hm2_lazy : ∀ q, s0.mem.isLazyFree q = false → mem2.isLazyFree q = false := fun q hq => by
      dsimp only [mem2]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hm1_lazy q hq))
    have hLoaded2 : (Arm64.Program.ofWords base (mixWords p) [] Arm64.noSyscalls).CodeLoaded mem2 := by
      refine codeLoaded_of_mem_eq hLoaded1 (fun i hi => ?_) (fun q => by dsimp only [mem2]; simp [perm_write64])
        (fun q hq => by dsimp only [mem2]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      have hnw16 := hNotCodeW (scratchOutNat + 16) (fun j hj => by
        unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hOutFit16 i hi
      have hnw24 := hNotCodeW (scratchOutNat + 24) (fun j hj => by
        unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hOutFit24 i hi
      dsimp only [mem2]
      rw [read8_write64_outside _ _ hOutFit24 _ _ hnw24, read8_write64_outside _ _ hOutFit16 _ _ hnw16]
    -- Step 6: mt6 (mov x0, #0)
    have hf6 : prog.fetchMem t6.mem t6.pc = some mt6 := by
      exact hfetch_mix t6 (tailK + 6) (by rw [mixWords_length, htailK]; cases p <;> decide) mt6 (by rw [ht6_mem]; exact hLoaded2) ht6_pc (by simpa using hdecT ⟨6, by decide⟩)
    obtain ⟨t7, ht7_raw⟩ : ∃ t7, t7 = prog.evalInst mt6 t6 := ⟨_, rfl⟩
    have t7_eq : t7 = (t6.writeReg64 (.gpr 0#5) 0#64).advancePC := by
      rw [ht7_raw, hprog]; dsimp only [Arm64.Program.evalInst, mt6]
      exact exec_movz_64 _ (.gpr 0#5) 0#16 t6
    have ht7_run : t7.status = .Running := by rw [t7_eq]; exact ht6_run
    have ht7_pc : t7.pc = base + BitVec.ofNat 64 (4 * (tailK + 7)) := by
      rw [t7_eq, pc_advancePC, pc_writeReg64, ht6_pc, BitVec.add_assoc]; exact congrArg (base + ·) (by rw [bv_pc_step (tailK + 6), show tailK + 6 + 1 = tailK + 7 by omega])
    have ht7_sp : t7.sp = s0.sp := by rw [t7_eq]; exact ht6_sp
    have ht7_mem : t7.mem = mem2 := by rw [t7_eq]; exact ht6_mem
    have ht7_x30 : t7.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [t7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t6_eq, readReg64_advancePC, readReg64_setMem]
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t4_eq, readReg64_advancePC, readReg64_setMem]
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), t1_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff _ _ _ _ (by decide)).trans (hMOther 30#5 (by decide) (by decide) (by decide))
    -- Step 7: mt7 (ret)
    have hf7 : prog.fetchMem t7.mem t7.pc = some mt7 := by
      exact hfetch_mix t7 (tailK + 7) (by rw [mixWords_length, htailK]; cases p <;> decide) mt7 (by rw [ht7_mem]; exact hLoaded2) ht7_pc (by simpa using hdecT ⟨7, by decide⟩)
    obtain ⟨fMix, hfMix_raw⟩ : ∃ fMix, fMix = prog.evalInst mt7 t7 := ⟨_, rfl⟩
    have fMix_eq : fMix = t7.setPC (s0.readReg64 (.gpr 30#5)) := by
      rw [hfMix_raw, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, mt7]
      rw [ht7_x30]
    have hWalk : DWalk prog mkEvent 0 sMid fMix
        [mkEvent mt0 sMid, mkEvent mt1 t1, mkEvent mt2 t2, mkEvent mt3 t3,
         mkEvent mt4 t4, mkEvent mt5 t5, mkEvent mt6 t6, mkEvent mt7 t7] := by
      refine dwalk_flat_step hMRun hf0 (by decide) (by decide) ?_
      rw [← ht1_raw]; refine dwalk_flat_step ht1_run hf1 (by decide) (by decide) ?_
      rw [← ht2_raw]; refine dwalk_flat_step ht2_run hf2 (by decide) (by decide) ?_
      rw [← ht3_raw]; refine dwalk_flat_step ht3_run hf3 (by decide) (by decide) ?_
      rw [← ht4_raw]; refine dwalk_flat_step ht4_run hf4 (by decide) (by decide) ?_
      rw [← ht5_raw]; refine dwalk_flat_step ht5_run hf5 (by decide) (by decide) ?_
      rw [← ht6_raw]; refine dwalk_flat_step ht6_run hf6 (by decide) (by decide) ?_
      rw [← ht7_raw, hfMix_raw]; exact .last ht7_run hf7 rfl (by rw [← hfMix_raw, fMix_eq]; exact ht7_run)
    have hmem2_out : ∀ q, ¬Within scratchOutNat 32 q → mem2.read8 q = s0.mem.read8 q := fun q hnw => by
      have h16 : ¬Within (scratchOutNat + 16) 8 q := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have h24 : ¬Within (scratchOutNat + 24) 8 q := fun h => hnw ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      dsimp only [mem2]
      rw [read8_write64_outside _ _ hOutFit24 _ _ h24, read8_write64_outside _ _ hOutFit16 _ _ h16, hm1_pres q hnw]
    have hmem2_in : ∀ j < 32, mem2.read8 (addr (scratchOutNat + j)) = s0.mem.read8 (addr (src + j)) := by
      intro j hj
      have hb : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
      rcases hb with h | h | h | h
      · have hj8 : j < 8 := by omega
        have h16 : ¬Within (scratchOutNat + 16) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h24 : ¬Within (scratchOutNat + 24) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h8 : ¬Within (scratchOutNat + 8) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ _ hOutFit24 _ _ h24, read8_write64_outside _ _ hOutFit16 _ _ h16,
          read8_write64_outside _ _ hOutFit8 _ _ h8]
        exact read8_write64_copy_byte s0.mem s0.mem src scratchOutNat hsrc_fit0 hOutFit0 j hj8
      · have hj8 : j - 8 < 8 := by omega
        have h16 : ¬Within (scratchOutNat + 16) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h24 : ¬Within (scratchOutNat + 24) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ _ hOutFit24 _ _ h24, read8_write64_outside _ _ hOutFit16 _ _ h16,
          show scratchOutNat + j = (scratchOutNat + 8) + (j - 8) by omega,
          show src + j = (src + 8) + (j - 8) by omega]
        exact read8_write64_copy_byte s0.mem _ (src + 8) (scratchOutNat + 8) hsrc_fit8 hOutFit8 (j - 8) hj8
      · have hj8 : j - 16 < 8 := by omega
        have h24 : ¬Within (scratchOutNat + 24) 8 (addr (scratchOutNat + j)) := by
          unfold Within; unfold Fits at hOutFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [mem2]
        rw [read8_write64_outside _ _ hOutFit24 _ _ h24,
          show scratchOutNat + j = (scratchOutNat + 16) + (j - 16) by omega,
          show src + j = (src + 16) + (j - 16) by omega]
        exact read8_write64_copy_byte s0.mem _ (src + 16) (scratchOutNat + 16) hsrc_fit16 hOutFit16 (j - 16) hj8
      · have hj8 : j - 24 < 8 := by omega
        dsimp only [mem2]
        rw [show scratchOutNat + j = (scratchOutNat + 24) + (j - 24) by omega,
          show src + j = (src + 24) + (j - 24) by omega]
        exact read8_write64_copy_byte s0.mem _ (src + 24) (scratchOutNat + 24) hsrc_fit24 hOutFit24 (j - 24) hj8
    refine ⟨fMix, _, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons,List.map_nil,mkEvent,hMPc,ht1_pc,ht2_pc,ht3_pc,ht4_pc,ht5_pc,ht6_pc,ht7_pc]
    · rw [fMix_eq]; exact ht7_run
    · rw [fMix_eq]; rfl
    · rw [fMix_eq]; exact ht7_sp
    · rw [fMix_eq, t7_eq, t6_eq, t5_eq, t4_eq, t3_eq, t2_eq, t1_eq]; exact hMSpAl
    · rw [fMix_eq, t7_eq, t6_eq, t5_eq, t4_eq, t3_eq, t2_eq, t1_eq]; exact hMPS
    · rw [fMix_eq, readReg64_setPC]
      rw [t7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t6_eq, readReg64_advancePC, readReg64_setMem]
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t4_eq, readReg64_advancePC, readReg64_setMem]
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact ht1_x3
    · rw [fMix_eq, readReg64_setPC]
      rw [t7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t6_eq, readReg64_advancePC, readReg64_setMem]
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [t4_eq, readReg64_advancePC, readReg64_setMem]
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact ht2_x4
    · intro r hr0 hr3 hr4 hr16 hr17 hr31
      rw [fMix_eq, readReg64_setPC]
      rw [t7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr0]
      rw [t6_eq, readReg64_advancePC, readReg64_setMem]
      rw [t5_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16]
      rw [t4_eq, readReg64_advancePC, readReg64_setMem]
      rw [t3_eq, readReg64_advancePC]
      rw [writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16]
      rw [t2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr4]
      rw [t1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr4]
      exact hMOther r hr3 hr16 hr31
    · intro q; rw [fMix_eq]; dsimp only [State.setPC]; rw [ht7_mem]; exact hm2_perm q
    · intro q hq; rw [fMix_eq]; dsimp only [State.setPC]; rw [ht7_mem]; exact hm2_lazy q hq
    · intro q hnw; rw [fMix_eq]; dsimp only [State.setPC]; rw [ht7_mem]; exact hmem2_out q hnw
    · intro j hj; rw [fMix_eq]; dsimp only [State.setPC]; rw [ht7_mem]; exact hmem2_in j hj
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [mkEvent, hMSp, ht1_sp, ht2_sp, ht3_sp, ht4_sp, ht5_sp, ht6_sp, ht7_sp], rfl⟩
    · simp [mkEvent, dataAccesses, evalAddrMode, mt0, mt1, mt2, mt3, mt4, mt5, mt6, mt7,
        ht2_x4, ht4_x4, hAddSrc16]
    · simp [mkEvent, dataAccesses, evalAddrMode, mt0, mt1, mt2, mt3, mt4, mt5, mt6, mt7,
        ht3_x2, ht5_x2, hAddOut16]
  have hEpVal : (s0.mem.read64 (addr shiftedEpNat)).toNat = epVal :=
    read64_toNat_eq_u64At s0.mem s0.mem.read8 (fun _ => rfl) shiftedEpNat
  have hm_ldr : s0.readReg64 (.gpr 1#5) = addr shiftedEpNat := hx1
  have hf_m0 : prog.fetchMem s0.mem s0.pc = some m_ldr :=
    hfetch_mix s0 0 (by rw [mixWords_length]; cases p <;> decide) m_ldr hload_mix (by rw [hpc0]; simp)
      (by cases p; exact dec_mix_m ⟨0, by decide⟩; exact dec_mix_n ⟨0, by decide⟩)
  obtain ⟨m1, hm1_raw⟩ : ∃ m1, m1 = prog.evalInst m_ldr s0 := ⟨_, rfl⟩
  have m1_eq : m1 = (s0.writeReg64 (.gpr 3#5) (s0.mem.read64 (addr shiftedEpNat))).advancePC := by
    rw [hm1_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_ldr]
    rw [exec_ldr_gpr_x64 _ 3#5 1#5 s0 (by rw [hm_ldr]; exact hEpPerm), hm_ldr]
  have hm1_run : m1.status = .Running := by rw [m1_eq]; exact hrun0
  have hm1_pc : m1.pc = base + 4#64 := by rw [m1_eq, pc_advancePC, pc_writeReg64, hpc0]
  have hm1_sp : m1.sp = s0.sp := by rw [m1_eq]; rfl
  have hm1_mem : m1.mem = s0.mem := by rw [m1_eq]; rfl
  have hm1_x3 : m1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 epVal := by
    rw [m1_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide) _]
    apply BitVec.eq_of_toNat_eq; rw [hEpVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep_lt]
  cases p with
  | mainnet =>
    have hf_m1 : prog.fetchMem m1.mem m1.pc = some m_and_m :=
      hfetch_mix m1 1 (by decide) m_and_m (by rw [hm1_mem]; exact hload_mix) hm1_pc (by simpa using dec_mix_m ⟨1, by decide⟩)
    obtain ⟨m2, hm2_raw⟩ : ∃ m2, m2 = prog.evalInst m_and_m m1 := ⟨_, rfl⟩
    have hm2_val : BitVec.ofNat 64 epVal &&& 0xffff#64 = BitVec.ofNat 64 idx :=
      bv64_and_mask_mod epVal 16 hep_lt (by decide)
    have m2_eq : m2 = (m1.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 idx)).advancePC := by
      rw [hm2_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_and_m]
      rw [exec_logical_imm_64 _ (.gpr 3#5) (.gpr 3#5) 0xffff#64 m1, hm1_x3, hm2_val]
    have hm2_run : m2.status = .Running := by rw [m2_eq]; exact hm1_run
    have hm2_pc : m2.pc = base + 8#64 := by rw [m2_eq, pc_advancePC, pc_writeReg64, hm1_pc, BitVec.add_assoc]; rfl
    have hm2_mem : m2.mem = s0.mem := by rw [m2_eq]; exact hm1_mem
    have hf_m2 : prog.fetchMem m2.mem m2.pc = some m_movz_m :=
      hfetch_mix m2 2 (by decide) m_movz_m (by rw [hm2_mem]; exact hload_mix) hm2_pc (by simpa using dec_mix_m ⟨2, by decide⟩)
    obtain ⟨m3, hm3_raw⟩ : ∃ m3, m3 = prog.evalInst m_movz_m m2 := ⟨_, rfl⟩
    have m3_eq : m3 = (m2.writeReg64 (.gpr 16#5) 0x148#64).advancePC := by
      rw [hm3_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_movz_m]
      simpa using exec_movz_64 _ (.gpr 16#5) 0x148#16 m2
    have hm3_run : m3.status = .Running := by rw [m3_eq]; exact hm2_run
    have hm3_pc : m3.pc = base + 12#64 := by rw [m3_eq, pc_advancePC, pc_writeReg64, hm2_pc, BitVec.add_assoc]; rfl
    have hm3_mem : m3.mem = s0.mem := by rw [m3_eq]; exact hm2_mem
    have hm3_x16 : m3.readReg64 (.gpr 16#5) = 0x148#64 := by
      rw [m3_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
    have hf_m3 : prog.fetchMem m3.mem m3.pc = some m_movk_m :=
      hfetch_mix m3 3 (by decide) m_movk_m (by rw [hm3_mem]; exact hload_mix) hm3_pc (by simpa using dec_mix_m ⟨3, by decide⟩)
    obtain ⟨m4, hm4_raw⟩ : ∃ m4, m4 = prog.evalInst m_movk_m m3 := ⟨_, rfl⟩
    have m4_eq : m4 = (m3.writeReg64 (.gpr 16#5) (BitVec.ofNat 64 (randaoMixesOffset .mainnet))).advancePC := by
      rw [hm4_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_movk_m]
      rw [exec_movk_64 _ (.gpr 16#5) 0x8#16 16 m3, hm3_x16]; rfl
    obtain ⟨fMix, evsTail, hWalkT, hLenT, hTailPC, hRunF, hPcF, hSpF, hSpAlF, hPsF, hX3F, hX4F, hRegF, hPermF, hLazyF,
        hMemOutF, hMemInF, hEvsT, hRdT, hWrT⟩ := run_tail 4 rfl m4
      (by rw [m4_eq]; exact hm3_run)
      (by rw [m4_eq, pc_advancePC, pc_writeReg64, hm3_pc, BitVec.add_assoc]; rfl)
      (by rw [m4_eq, m3_eq, m2_eq]; exact hm1_sp)
      (by rw [m4_eq, m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m4_eq, m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m4_eq, m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx0)
      (by rw [m4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx2)
      (by rw [m4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
          rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
          rw [m2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _)
      (by rw [m4_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _)
      (fun r hr3 hr16 _ => by
        rw [m4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr16]
        rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr16]
        rw [m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr3]
        rw [m1_eq, readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hr3)
    have hWalkAll : DWalk prog mkEvent 0 s0 fMix
        ([mkEvent m_ldr s0, mkEvent m_and_m m1, mkEvent m_movz_m m2, mkEvent m_movk_m m3] ++ evsTail) := by
      refine dwalk_flat_step hrun0 hf_m0 (by decide) (by decide) ?_
      rw [← hm1_raw]; refine dwalk_flat_step hm1_run hf_m1 (by decide) (by decide) ?_
      rw [← hm2_raw]; refine dwalk_flat_step hm2_run hf_m2 (by decide) (by decide) ?_
      rw [← hm3_raw]; exact dwalk_flat_step hm3_run hf_m3 (by decide) (by decide) (by rw [← hm4_raw]; exact hWalkT)
    refine ⟨fMix, _, hWalkAll, by simp [hLenT, mixWords_length],
      by simp only [List.map_append,hTailPC,List.map_cons,List.map_nil,mkEvent,hpc0,hm1_pc,hm2_pc,hm3_pc]; rfl, hRunF, hPcF, hSpF, hSpAlF, hPsF,
      hX3F, hX4F, hRegF, hPermF, hLazyF, hMemOutF, hMemInF, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hev
      · exact ⟨rfl, rfl⟩
      · exact ⟨by simp [mkEvent, hm1_sp], rfl⟩
      · exact ⟨by simp [mkEvent, m2_eq, hm1_sp], rfl⟩
      · exact ⟨by simp [mkEvent, m3_eq, m2_eq, hm1_sp], rfl⟩
      · exact hEvsT ev hev
    · simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
        mkEvent, dataAccesses, evalAddrMode, hm_ldr, BitVec.add_zero,
        m_ldr, m_and_m, m_movz_m, m_movk_m, List.filter_cons, List.filter_nil, beq_self_eq_true,
        ↓reduceIte, List.cons_append, hRdT]
      rfl
    · rw [List.flatMap_append, List.filter_append, hWrT]
      simp [mkEvent, dataAccesses, m_ldr, m_and_m, m_movz_m, m_movk_m]
  | minimal =>
    have hf_m1 : prog.fetchMem m1.mem m1.pc = some m_and_n :=
      hfetch_mix m1 1 (by decide) m_and_n (by rw [hm1_mem]; exact hload_mix) hm1_pc (by simpa using dec_mix_n ⟨1, by decide⟩)
    obtain ⟨m2, hm2_raw⟩ : ∃ m2, m2 = prog.evalInst m_and_n m1 := ⟨_, rfl⟩
    have hm2_val : BitVec.ofNat 64 epVal &&& 0x3f#64 = BitVec.ofNat 64 idx :=
      bv64_and_mask_mod epVal 6 hep_lt (by decide)
    have m2_eq : m2 = (m1.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 idx)).advancePC := by
      rw [hm2_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_and_n]
      rw [exec_logical_imm_64 _ (.gpr 3#5) (.gpr 3#5) 0x3f#64 m1, hm1_x3, hm2_val]
    have hm2_run : m2.status = .Running := by rw [m2_eq]; exact hm1_run
    have hm2_pc : m2.pc = base + 8#64 := by rw [m2_eq, pc_advancePC, pc_writeReg64, hm1_pc, BitVec.add_assoc]; rfl
    have hm2_mem : m2.mem = s0.mem := by rw [m2_eq]; exact hm1_mem
    have hf_m2 : prog.fetchMem m2.mem m2.pc = some m_movz_n :=
      hfetch_mix m2 2 (by decide) m_movz_n (by rw [hm2_mem]; exact hload_mix) hm2_pc (by simpa using dec_mix_n ⟨2, by decide⟩)
    obtain ⟨m3, hm3_raw⟩ : ∃ m3, m3 = prog.evalInst m_movz_n m2 := ⟨_, rfl⟩
    have m3_eq : m3 = (m2.writeReg64 (.gpr 16#5) (BitVec.ofNat 64 (randaoMixesOffset .minimal))).advancePC := by
      rw [hm3_raw, hprog]; dsimp only [Arm64.Program.evalInst, m_movz_n]
      rw [exec_movz_64 _ (.gpr 16#5) 0x1148#16 m2]; rfl
    obtain ⟨fMix, evsTail, hWalkT, hLenT, hTailPC, hRunF, hPcF, hSpF, hSpAlF, hPsF, hX3F, hX4F, hRegF, hPermF, hLazyF,
        hMemOutF, hMemInF, hEvsT, hRdT, hWrT⟩ := run_tail 3 rfl m3
      (by rw [m3_eq]; exact hm2_run)
      (by rw [m3_eq, pc_advancePC, pc_writeReg64, hm2_pc, BitVec.add_assoc]; rfl)
      (by rw [m3_eq, m2_eq]; exact hm1_sp)
      (by rw [m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m3_eq, m2_eq, m1_eq]; rfl)
      (by rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx0)
      (by rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
            m1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx2)
      (by rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
          rw [m2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _)
      (by rw [m3_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _)
      (fun r hr3 hr16 _ => by
        rw [m3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr16]
        rw [m2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr3]
        rw [m1_eq, readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hr3)
    have hWalkAll : DWalk prog mkEvent 0 s0 fMix
        ([mkEvent m_ldr s0, mkEvent m_and_n m1, mkEvent m_movz_n m2] ++ evsTail) := by
      refine dwalk_flat_step hrun0 hf_m0 (by decide) (by decide) ?_
      rw [← hm1_raw]; refine dwalk_flat_step hm1_run hf_m1 (by decide) (by decide) ?_
      rw [← hm2_raw]; exact dwalk_flat_step hm2_run hf_m2 (by decide) (by decide) (by rw [← hm3_raw]; exact hWalkT)
    refine ⟨fMix, _, hWalkAll, by simp [hLenT, mixWords_length],
      by simp only [List.map_append,hTailPC,List.map_cons,List.map_nil,mkEvent,hpc0,hm1_pc,hm2_pc]; rfl, hRunF, hPcF, hSpF, hSpAlF, hPsF,
      hX3F, hX4F, hRegF, hPermF, hLazyF, hMemOutF, hMemInF, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | hev
      · exact ⟨rfl, rfl⟩
      · exact ⟨by simp [mkEvent, hm1_sp], rfl⟩
      · exact ⟨by simp [mkEvent, m2_eq, hm1_sp], rfl⟩
      · exact hEvsT ev hev
    · simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
        mkEvent, dataAccesses, evalAddrMode, hm_ldr, BitVec.add_zero,
        m_ldr, m_and_n, m_movz_n, List.filter_cons, List.filter_nil, beq_self_eq_true,
        ↓reduceIte, List.cons_append, hRdT]
      rfl
    · rw [List.flatMap_append, List.filter_append, hWrT]
      simp [mkEvent, dataAccesses, m_ldr, m_and_n, m_movz_n]

/-! ## Prefix Symbolic Execution (`w[0]..w[5]`), Overflow Branch, and Main `eval_fn` -/

private theorem byteAt_eq_u64At_shift (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ (w i : Nat), i < w →
      UInt8.ofNat (readLE m a w >>> (8 * i)) = byteAt m (a + i)
  | 0, _, hi => by omega
  | w + 1, 0, _ => by
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
    have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((byteAt m a).toNat + 256 * readLE m (a + 1) w) % 256 = (byteAt m a).toNat
    omega
  | w + 1, i + 1, hi => by
    have ih := byteAt_eq_u64At_shift m (a + 1) w i (by omega)
    have hdiv : readLE m a (w + 1) >>> (8 * (i + 1)) = readLE m (a + 1) w >>> (8 * i) := by
      rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
      have hsh8 : ((byteAt m a).toNat + 256 * readLE m (a + 1) w) >>> 8 = readLE m (a + 1) w := by
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
        have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
        omega
      rw [hsh8]
    rw [hdiv, ih, show a + 1 + i = a + (i + 1) by omega]

private theorem seedMsgBytes_eq_of_parts (m1 m : Lantern.Reference.Memory) (a : Args)
    (msgAddr : Nat) (hfit : Fits msgAddr 44) (hDomFit : Fits a.domain_type 4)
    (hNoOvV : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64)
    (hdom : ∀ j < 4, m1 (addr (msgAddr + j)) = m (addr (a.domain_type + j)))
    (hep : ∀ j, j < 8 → m1 (addr (msgAddr + 4 + j)) =
      (UInt8.ofNat (u64At m a.epoch >>> (8 * j))).toBitVec)
    (hmix : ∀ j < 32, m1 (addr (msgAddr + 12 + j)) =
      m (addr (a.state + randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))) :
    bytesAt m1 msgAddr 44 = seedMsgBytes m a := by
  have _ := hfit
  have _ := hDomFit
  have _ := hNoOvV
  refine Lantern.Reference.GetSeed.seedMsgBytes_eq_bytesAt_msg m m1 a msgAddr
    (fun j hj => by unfold byteAt; exact congrArg UInt8.ofBitVec (hdom j hj))
    (fun j hj => by
      unfold byteAt; rw [hep j hj]
      exact byteAt_eq_u64At_shift m a.epoch 8 j hj)
    (fun j hj => by unfold byteAt; exact congrArg UInt8.ofBitVec (hmix j hj))

private theorem eval_prefix_5 (e : SeedEnv) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ s5 : Arm64.State,
      (∀ (evsRest : List Event) (f : Arm64.State),
        DWalk e.prog e.mkEvent 0 s5 f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f
          ([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))] ++ evsRest)) ∧
      [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))].map Event.pc = [caller e, caller e + 4#64, caller e + 8#64, caller e + 12#64, caller e + 16#64] ∧
      s5.status = .Running ∧
      s5.pc = (caller e) + 20#64 ∧
      s5.sp = e.state.sp - 80#64 ∧
      s5.spAligned = true ∧
      s5.pstate.c = decide (2 ^ 64 ≤ u64At m a.epoch + epochsPerHistoricalVector a.preset) ∧
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords ((mix e)) (mixWords a.preset) [] Arm64.noSyscalls).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords ((short e)) (shaLinkedWords e) [] Arm64.noSyscalls).CodeLoaded s5.mem ∧
      (Crypto.ARM64.Imported.program ((crypto e))).CodeLoaded s5.mem ∧
      (∀ p, s5.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s5.mem.isLazyFree p = false) ∧
      (∀ p, ¬Within (e.state.sp - 80#64).toNat 80 p → s5.mem.read8 p = m p) ∧
      s5.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (.gpr 29#5) ∧
      s5.mem.read64 (e.state.sp - 80#64 + 8#64) = e.state.readReg64 (.gpr 30#5) ∧
      s5.readReg64 (.gpr 0#5) = addr a.state ∧
      s5.readReg64 (.gpr 1#5) = addr a.epoch ∧
      s5.readReg64 (.gpr 2#5) = addr a.domain_type ∧
      s5.readReg64 (.gpr 3#5) = addr a.out ∧
      s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (u64At m a.epoch) ∧
      s5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) ∧
      s5.readReg64 (.gpr 29#5) = e.state.sp - 80#64 ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 29#5 → r ≠ 31#5 →
        s5.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) ∧
      (∀ ev ∈ [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))],
          (e.state.sp - ev.low).toNat ≤ 80) ∧
      ((([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))]).flatMap
          Event.accesses).filter fun a => a.write == false) =
        [⟨false, addr a.epoch, 8⟩] ∧
      ((([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))]).flatMap
          Event.accesses).filter fun a => a.write == true) =
        [⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 80#64 + 8#64, 8⟩] := by
  have himg0 := himg
  rcases himg with ⟨_, _, _, _, _, hmk, hprog, _, _, _, hmixLoad, hshaLoad, hcryLoad, _⟩
  change e.mkEvent = mkEvent at hmk
  rcases hent with ⟨hStateAlign, hFullStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
    hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hStateLength⟩
  have hStateFit : Fits a.state (beaconStateMinBytes a.preset) := by
    unfold Fits at hFullStateFit ⊢; omega
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = (caller e) := hadm.pc
  have hmem0 := hadm.memory
  have hcl0 := hadm.loaded
  have hplaced := hadm.placed
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 640 := hadm.stackBytes
  have hroom : 640 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstkApart := hadm.stackApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  let sp0 := e.state.sp
  have hsp0_room : 640 ≤ sp0.toNat := hroom
  have hsp0_al : sp0.toNat % 16 = 0 := hadm.spAligned
  let sp1 := sp0 - 80#64
  have hsp0_lt := sp0.isLt
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := by
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    have hle : (80#64 : BitVec 64).toNat ≤ sp0.toNat := by dsimp only [sp0]; rw [h80]; omega
    exact (bv_sub_toNat hle).trans (by rw [h80])
  have hsp0_aligned : e.state.spAligned = true := by
    unfold Arm64.State.spAligned; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp0.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact halign
  have hsp1_aligned : (sp1 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp1.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsp1_nat]; omega
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hcl_caller0 : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset)
      [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hcl_mix0 := hmixLoad
  have hcl_sha0 := hshaLoad
  have hstk_80 : ∀ p, Within sp1.toNat 80 p → stack e p := by
    intro p ⟨hp1, hp2⟩; unfold stack; rw [hsb]
    change sp0.toNat - 640 ≤ p.toNat ∧ p.toNat < sp0.toNat; rw [hsp1_nat] at hp1 hp2; omega
  have hstk_in : ∀ off < 80, stack e (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hstk_80 _ (by
      unfold Within
      rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have hcw_sp1_0 : e.state.mem.canWrite sp1 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hstkPerm _ (by simpa using hstk_in j (by omega))).2
  have hcw_sp1_8 : e.state.mem.canWrite (sp1 + 8#64) 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hstkPerm _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega))).2
  have hfetch_caller : ∀ (s : Arm64.State) (k : Fin 26) (inst : Arm64.Instr),
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val) →
      decode (callerLinkedWords e a.preset)[k.val]! = some inst →
      e.prog.fetchMem s.mem s.pc = some inst := by
    intro s k inst hcl hpc hdec
    rw [hprog, hpc]
    have hk : k.val < (callerLinkedWords e a.preset).length := by rw [callerLinkedWords_length]; exact k.isLt
    rw [getElem!_pos (callerLinkedWords e a.preset) k.val hk] at hdec
    exact fetch_word_list (caller e) (callerLinkedWords e a.preset) s.mem hcl k.val hk inst hdec
  -- Step 0: i0 (stp x29, x30, [sp, #-80]!)
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_caller e.state ⟨0, by decide⟩ i0 hcl_caller0 (by rw [hpc0]; simp) (by simpa using dec_caller e a.preset ⟨0, by decide⟩)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hsp_sub80 : sp0 + 0xffffffffffffffb0#64 = sp1 := by dsimp only [sp1]; bv_omega
  have s1_eq : s1 = ((e.state.setMem ((e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)))).writeReg64 .sp sp1).advancePC := by
    rw [hs1_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i0, hsp_sub80, sp0, sp1] using
      exec_stp_pre_29_30 _ e.state 0xffffffffffffffb0#64 hsp0_aligned
        (by simpa [sp0, sp1, hsp_sub80] using hcw_sp1_0) (by simpa [sp0, sp1, hsp_sub80] using hcw_sp1_8)
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hrun0
  have hs1_pc : s1.pc = (caller e) + 4#64 := by rw [s1_eq]; simp [State.advancePC, hpc0]
  have hs1_sp : s1.sp = sp1 := by rw [s1_eq]; rfl
  have hs1_spAl : s1.spAligned = true := by rw [s1_eq]; unfold State.advancePC State.writeReg64 State.spAligned; exact hsp1_aligned
  have hs1_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p := fun p => by
    rw [s1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem, perm_write64]
  have hs1_lazy : ∀ p, e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [s1_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_out : ∀ p, ¬Within sp1.toNat 80 p → s1.mem.read8 p = e.state.mem.read8 p := fun p hp => by
    rw [s1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    have hfit0 : Fits sp1.toNat 8 := by rw [hsp1_nat]; unfold Fits; omega
    have hsp1_8 : (sp1 + 8#64).toNat = sp0.toNat - 72 := by
      rw [bv_add_toNat (by rw [hsp1_nat, h8]; omega), hsp1_nat, h8]; omega
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by rw [hsp1_8]; unfold Fits; omega
    have hnw8 : ¬Within (sp1 + 8#64).toNat 8 p := fun hw => hp (by unfold Within at hw ⊢; rw [hsp1_8] at hw; rw [hsp1_nat]; omega)
    have hnw0 : ¬Within sp1.toNat 8 p := fun hw => hp ⟨hw.1, by unfold Within at hw; omega⟩
    exact (read8_write64_outside_at _ _ _ _ hfit8 hnw8).trans (read8_write64_outside_at _ _ _ _ hfit0 hnw0)
  have hs1_not_stk_pres : ∀ {progB : Arm64.Program} (himg_sub : ∀ i, i < progB.code.length → image e (progB.base + BitVec.ofNat 64 i)),
      progB.CodeLoaded e.state.mem → progB.CodeLoaded s1.mem := fun himg_sub hcl =>
    codeLoaded_of_mem_eq hcl (fun i hi => hs1_out _ (fun hw => (hstkApart _ (hstk_80 _ hw)).1 (himg_sub i hi))) hs1_perm hs1_lazy
  have hs1_caller_load := hs1_not_stk_pres (progB := Arm64.Program.ofWords (caller e)
      (callerLinkedWords e a.preset) [] Arm64.noSyscalls) (fun i hi =>
        callerByte himg0 hplaced (by rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi; exact hi)) hcl_caller0
  have hs1_mix_load := hs1_not_stk_pres (progB := Arm64.Program.ofWords (mix e)
      (mixWords a.preset) [] Arm64.noSyscalls) (fun i hi =>
        mixByte himg0 hplaced (by
          rw [ofWords_noSyscalls_code_length] at hi
          exact lt_of_lt_of_le hi (mixCodeSize_le a.preset))) hcl_mix0
  have hs1_sha_load := hs1_not_stk_pres (progB := shortProg e) (fun i hi =>
    shortByte himg0 hplaced (by
      change i < (Arm64.Program.ofWords (short e) (shaLinkedWords e)).code.length at hi
      rw [ofWords_code_length, shaLinkedWords_length] at hi; exact hi)) hcl_sha0
  have hs1_cry_load := hs1_not_stk_pres (progB := Crypto.ARM64.Imported.program (crypto e))
    (fun i hi => cryptoByte himg0 hplaced (by rwa [Crypto.ARM64.Imported.program_code_length] at hi)) hcryLoad
  have hs1_slot0 : s1.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [s1_eq]; dsimp only [State.advancePC, State.writeReg64, State.setMem]
    have hfit0 : Fits sp1.toNat 8 := by rw [hsp1_nat]; unfold Fits; omega
    have hsp1_8 : (sp1 + 8#64).toNat = sp0.toNat - 72 := by
      rw [bv_add_toNat (by rw [hsp1_nat, h8]; omega), hsp1_nat, h8]; omega
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by rw [hsp1_8]; unfold Fits; omega
    rw [read64_of_read8_eq _ ((e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))) : Arm64.Memory) sp1
      (fun j hj => read8_write64_outside_at _ _ _ _ hfit8 (by
        unfold Within
        rw [hsp1_8, bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
      read64_write64_at_self _ sp1 hfit0]
  have hs1_slot8 : s1.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [s1_eq]; dsimp only [State.advancePC, State.writeReg64, State.setMem]
    have hsp1_8 : (sp1 + 8#64).toNat = sp0.toNat - 72 := by
      rw [bv_add_toNat (by rw [hsp1_nat, h8]; omega), hsp1_nat, h8]; omega
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by rw [hsp1_8]; unfold Fits; omega
    exact read64_write64_at_self _ (sp1 + 8#64) hfit8 _
  -- Step 1: i1 (mov x29, sp)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 :=
    hfetch_caller s1 ⟨1, by decide⟩ i1 hs1_caller_load hs1_pc (by simpa using dec_caller e a.preset ⟨1, by decide⟩)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    rw [hs2_def, hprog]; dsimp only [Arm64.Program.evalInst, i1]
    rw [exec_add_imm _ (.gpr 29#5) .sp 0#12 s1, show s1.readReg64 .sp = s1.sp from rfl, hs1_sp, show (0#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = (caller e) + 8#64 := by rw [s2_eq, pc_advancePC, pc_writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = sp1 := by rw [s2_eq]; exact hs1_sp
  have hs2_spAl : s2.spAligned = true := by rw [s2_eq]; exact hs1_spAl
  have hs2_mem : s2.mem = s1.mem := by rw [s2_eq]; rfl
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [s2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), s1_eq,
      readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    exact hadm.argRegs 1 (by change 1 < 4; omega)
  -- Step 2: i2 (ldr x9, [x1])
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 :=
    hfetch_caller s2 ⟨2, by decide⟩ i2 (by rw [hs2_mem]; exact hs1_caller_load) hs2_pc (by simpa using dec_caller e a.preset ⟨2, by decide⟩)
  have hcanR_ep : s2.mem.canRead (addr a.epoch) 8 = true :=
    canRead_of_perm_mono (fun p => by rw [hs2_mem]; exact hs1_perm p) (fun p hp => by rw [hs2_mem]; exact hs1_lazy p hp) _ _
      (canRead8_of_canRead1 _ _ fun j hj => hreadPerm _ (Or.inr (Or.inl (show Within a.epoch 8 (addr a.epoch + BitVec.ofNat 64 j) from by
        unfold Within; unfold Fits at hEpFit; rw [addr_add_nat a.epoch j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))
  have hs2_ep_val : s2.mem.read64 (addr a.epoch) = BitVec.ofNat 64 (u64At m a.epoch) := by
    refine read64_eq_u64At_within s2.mem m a.epoch hEpFit fun p hp => ?_
    rw [hs2_mem, hs1_out p (fun hw => (hstkApart p (hstk_80 p hw)).2.1 (Or.inr (Or.inl hp)))]
    exact hmem0 p
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s3_eq : s3 = (s2.writeReg64 (.gpr 9#5) (BitVec.ofNat 64 (u64At m a.epoch))).advancePC := by
    rw [hs3_def, hprog]; dsimp only [Arm64.Program.evalInst, i2]
    rw [exec_ldr_gpr_x64 _ 9#5 1#5 s2 (by rw [hs2_x1]; exact hcanR_ep), hs2_x1, hs2_ep_val]
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = (caller e) + 12#64 := by rw [s3_eq, pc_advancePC, pc_writeReg64, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = sp1 := by rw [s3_eq]; exact hs2_sp
  have hs3_mem : s3.mem = s1.mem := by rw [s3_eq]; exact hs2_mem
  -- Step 3: i3 (movz x10, #seedLookaheadOffset)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some (i3 a.preset) :=
    hfetch_caller s3 ⟨3, by decide⟩ (i3 a.preset) (by rw [hs3_mem]; exact hs1_caller_load) hs3_pc (by simpa using dec_caller e a.preset ⟨3, by decide⟩)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst (i3 a.preset) s3 := ⟨_, rfl⟩
  have s4_eq : s4 = (s3.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 (epochsPerHistoricalVector a.preset))).advancePC := by
    rw [hs4_def, hprog]; dsimp only [Arm64.Program.evalInst]
    cases a.preset <;>
      simp only [i3, historyImmediate, historyShift, execInstWithSvc] <;> rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_pc : s4.pc = (caller e) + 16#64 := by rw [s4_eq, pc_advancePC, pc_writeReg64, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = sp1 := by rw [s4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s1.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [s4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (epochsPerHistoricalVector a.preset) := by
    rw [s4_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 10#5 (by decide) _
  -- Step 4: i4 (adds x10, x9, x10)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 :=
    hfetch_caller s4 ⟨4, by decide⟩ i4 (by rw [hs4_mem]; exact hs1_caller_load) hs4_pc (by simpa using dec_caller e a.preset ⟨4, by decide⟩)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s5_eq : s5 = ((s4.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset))).setPState
      (AddWithCarry64 (BitVec.ofNat 64 (u64At m a.epoch)) (BitVec.ofNat 64 (epochsPerHistoricalVector a.preset)) false).2).advancePC := by
    rw [hs5_def, hprog]; dsimp only [Arm64.Program.evalInst, i4]
    rw [exec_adds_64 _ (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) s4, hs4_x9, hs4_x10, BitVec.ofNat_add]
  have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ u64At m a.epoch + epochsPerHistoricalVector a.preset) := by
    rw [s5_eq]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
    rw [addWithCarry64_false_c, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch),
      Nat.mod_eq_of_lt (by cases a.preset <;> decide : epochsPerHistoricalVector a.preset < 2 ^ 64)]
  refine ⟨s5, fun evsRest f hwalk => ?_, ?_, ?_, ?_, ?_, ?_, hs5_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmk]; rw [hmk] at hwalk
    refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_
    rw [← hs1_def]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_
    rw [← hs2_def]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_
    rw [← hs3_def]
    refine dwalk_flat_step hs3_run hf3 (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_
    rw [← hs4_def]
    exact dwalk_flat_step hs4_run hf4 (by decide) (by decide) (by rw [← hs5_def]; exact hwalk)
  · rw [← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def]
    simp only [List.map_cons,List.map_nil,mkEvent,hpc0,hs1_pc,hs2_pc,hs3_pc,hs4_pc]
  · rw [s5_eq]; exact hs4_run
  · rw [s5_eq, pc_advancePC, pc_setPState, pc_writeReg64, hs4_pc]; bv_omega
  · rw [s5_eq, s4_eq, s3_eq]; exact hs2_sp
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_spAl
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_caller_load
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_mix_load
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_sha_load
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_cry_load
  · intro p; rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_perm p
  · intro p hp; rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_lazy p hp
  · intro p hp; rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact (hs1_out p hp).trans (hmem0 p)
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_slot0
  · rw [s5_eq, s4_eq, s3_eq, s2_eq]; exact hs1_slot8
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s2_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    exact hadm.argRegs 0 (by change 0 < 4; omega)
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs2_x1
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s2_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    exact hadm.argRegs 2 (by change 2 < 4; omega)
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s2_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    exact hadm.argRegs 3 (by change 3 < 4; omega)
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs4_x9
  · rw [s5_eq, readReg64_advancePC, readReg64_setPState]; exact writeReg64_readReg64_same _ 10#5 (by decide) _
  · rw [s5_eq]; rw [readReg64_advancePC, readReg64_setPState]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s3_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s2_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 29#5 (by decide) _
  · intro r hr9 hr10 hr29 hr31
    rw [s5_eq, readReg64_advancePC, readReg64_setPState,
      writeReg64_readReg64_diff _ _ _ _ hr10, s4_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hr10, s3_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hr9, s2_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hr29, s1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    have h80 : (e.state.sp - sp1).toNat = 80 := by
      have : e.state.sp - sp1 = 80#64 := by dsimp only [sp1, sp0]; bv_omega
      rw [this]; rfl
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · simp [mkEvent]
    · simp [mkEvent, ← hs1_def, hs1_sp, h80]
    · simp [mkEvent, ← hs1_def, ← hs2_def, hs2_sp, h80]
    · simp [mkEvent, ← hs1_def, ← hs2_def, ← hs3_def, hs3_sp, h80]
    · simp [mkEvent, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, hs4_sp, h80]
  · rw [← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def]
    simp [mkEvent, dataAccesses, evalAddrMode, i0, i1, i2, i3, i4, hs2_x1]
  · simp [mkEvent, dataAccesses, evalAddrMode, i0, i1, i2, i3, i4, hsp_sub80, sp0, sp1]

private theorem foldl_max_le {α : Type} (g : α → Nat) (l : List α) (init B : Nat)
    (hinit : init ≤ B) (hl : ∀ x ∈ l, g x ≤ B) :
    l.foldl (fun acc x => max acc (g x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hinit (hl hd (List.mem_cons_self ..))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

private theorem foldl_max_ge {α : Type} (g : α → Nat) (l : List α) (init : Nat) :
    ∀ x ∈ l, g x ≤ l.foldl (fun acc y => max acc (g y)) init := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | htl
    · have hmono : ∀ (ys : List α) (a0 : Nat), a0 ≤ ys.foldl (fun acc y => max acc (g y)) a0 := by
        intro ys
        induction ys with
        | nil => intro a0; exact le_refl a0
        | cons _ _ ihy => intro a0; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hmono tl _)
    · exact ih _ x htl

private theorem eval_fn_overflow (e : SeedEnv) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hOv : ¬(u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      evs.map Event.pc = [caller e, caller e + 4#64, caller e + 8#64, caller e + 12#64, caller e + 16#64, caller e + 20#64, caller e + 92#64, caller e + 96#64, caller e + 100#64] ∧
      (project e f evs).calls = [] ∧
      (project e f evs).steps = 9 ∧
      (project e f evs).writes = [] ∧
      (project e f evs).reads =
        ((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
  have himg0 := himg
  rcases himg with ⟨_, _, _, _, _, hmk, hprog, _, _, _, _, _, _, _⟩
  change e.mkEvent = mkEvent at hmk
  have hEpFit := hent.2.2.2.1
  have hsb : e.stackBytes = 640 := hadm.stackBytes
  have hroom : 640 ≤ e.state.sp.toNat := hadm.stackRoom
  have hsp0_lt := e.state.sp.isLt
  have hsp1_nat : (e.state.sp - 80#64).toNat = e.state.sp.toNat - 80 := by
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    exact (bv_sub_toNat (by rw [h80]; omega)).trans (by rw [h80])
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hsp1_8 : ((e.state.sp - 80#64) + 8#64).toNat = e.state.sp.toNat - 72 := by
    rw [bv_add_toNat (by rw [hsp1_nat, h8]; omega), hsp1_nat, h8]; omega
  have hstk_80 : ∀ p, Within (e.state.sp - 80#64).toNat 80 p → stack e p := by
    intro p ⟨hp1, hp2⟩; unfold stack; rw [hsb]
    change e.state.sp.toNat - 640 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat; rw [hsp1_nat] at hp1 hp2; omega
  have hfetch_caller : ∀ (s : Arm64.State) (k : Fin 26) (inst : Arm64.Instr),
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val) →
      decode (callerLinkedWords e a.preset)[k.val]! = some inst →
      e.prog.fetchMem s.mem s.pc = some inst := by
    intro s k inst hcl hpc hdec
    rw [hprog, hpc]
    have hk : k.val < (callerLinkedWords e a.preset).length := by rw [callerLinkedWords_length]; exact k.isLt
    rw [getElem!_pos (callerLinkedWords e a.preset) k.val hk] at hdec
    exact fetch_word_list (caller e) (callerLinkedWords e a.preset) s.mem hcl k.val hk inst hdec
  obtain ⟨s5, hs5_wrap, hPfxPC, hs5_run, hs5_pc, hs5_sp, hs5_spAl, hs5_c, hs5_cload, _, _, _,
      hs5_perm, hs5_lazy, hs5_out, hs5_slot0, hs5_slot8, _, _, _, _, _, _, _, hs5_other, hs5_low, hs5_rd, hs5_wr⟩ :=
    eval_prefix_5 e m a hent himg0 hadm
  have hs5_ctrue : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true (by omega)
  -- Step 5: i5 (b.cs +0x48 -> (caller e) + 80)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 :=
    hfetch_caller s5 ⟨5, by decide⟩ i5 hs5_cload hs5_pc (by simpa using dec_caller e a.preset ⟨5, by decide⟩)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have s6_eq : s6 = s5.setPC ((caller e) + 92#64) := by
    rw [hs6_def, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, Arm64.ConditionHolds]
    simp only [hs5_ctrue, ite_true, hs5_pc, BitVec.add_assoc]; rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs6_pc : s6.pc = (caller e) + 92#64 := by rw [s6_eq]; rfl
  have hs6_mem : s6.mem = s5.mem := by rw [s6_eq]; rfl
  -- Step 6: i20 (mov x0, #4)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i20 :=
    hfetch_caller s6 ⟨23, by decide⟩ i20 (by rw [hs6_mem]; exact hs5_cload) hs6_pc (by simpa using dec_caller e a.preset ⟨23, by decide⟩)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i20 s6 := ⟨_, rfl⟩
  have s7_eq : s7 = (s6.writeReg64 (.gpr 0#5) 4#64).advancePC := by
    rw [hs7_def, hprog]; dsimp only [Arm64.Program.evalInst, i20]
    exact exec_movz_64 _ (.gpr 0#5) 4#16 s6
  have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
  have hs7_pc : s7.pc = (caller e) + 96#64 := by rw [s7_eq, pc_advancePC, pc_writeReg64, hs6_pc]; bv_omega
  have hs7_sp : s7.sp = e.state.sp - 80#64 := by rw [s7_eq, s6_eq]; exact hs5_sp
  have hs7_spAl : s7.spAligned = true := by rw [s7_eq, s6_eq]; exact hs5_spAl
  have hs7_mem : s7.mem = s5.mem := by rw [s7_eq]; exact hs6_mem
  -- Step 7: i21 (ldp x29, x30, [sp], #80)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i21 :=
    hfetch_caller s7 ⟨24, by decide⟩ i21 (by rw [hs7_mem]; exact hs5_cload) hs7_pc (by simpa using dec_caller e a.preset ⟨24, by decide⟩)
  have hcr_s7_0 : s7.mem.canRead s7.sp 8 = true := by
    rw [hs7_mem, hs7_sp]
    exact canRead_of_perm_mono hs5_perm hs5_lazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
      (hadm.stackPerm _ (hstk_80 _ (by
        unfold Within; rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).1)
  have hcr_s7_8 : s7.mem.canRead (s7.sp + 8#64) 8 = true := by
    rw [hs7_mem, hs7_sp]
    exact canRead_of_perm_mono hs5_perm hs5_lazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
      (hadm.stackPerm _ (hstk_80 _ (by
        unfold Within; rw [bv_add_toNat (by rw [hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).1)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i21 s7 := ⟨_, rfl⟩
  have s8_eq : s8 = (((s7.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64
      (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).writeReg64 .sp e.state.sp).advancePC := by
    rw [hs8_def, hprog]; dsimp only [Arm64.Program.evalInst, i21]
    rw [exec_ldp_post_29_30 _ s7 0x50#64 hs7_spAl hcr_s7_0 hcr_s7_8,
      hs7_mem, hs7_sp, hs5_slot0, hs5_slot8,
      show e.state.sp - 80#64 + 0x50#64 = e.state.sp by bv_omega]
  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
  have hs8_pc : s8.pc = (caller e) + 100#64 := by rw [s8_eq, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, hs7_pc]; bv_omega
  have hs8_mem : s8.mem = s5.mem := by rw [s8_eq]; exact hs7_mem
  have hs8_x30 : s8.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s8_eq, readReg64_advancePC, readReg64_writeReg64_sp]
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  -- Step 8: i22 (ret)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i22 :=
    hfetch_caller s8 ⟨25, by decide⟩ i22 (by rw [hs8_mem]; exact hs5_cload) hs8_pc (by simpa using dec_caller e a.preset ⟨25, by decide⟩)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i22 s8 := ⟨_, rfl⟩
  have f_eq : f = s8.setPC (e.state.readReg64 (.gpr 30#5)) := by
    rw [hf_def, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i22]
    rw [hs8_x30]
  let evsPost := [mkEvent i5 s5, mkEvent i20 s6, mkEvent i21 s7, mkEvent i22 s8]
  have hWalkPost : DWalk e.prog e.mkEvent 0 s5 f evsPost := by
    rw [hmk]
    refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_
    rw [← hs6_def]; refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_
    rw [← hs7_def]; refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_
    rw [← hs8_def, hf_def]; exact .last hs8_run hf8 rfl (by rw [← hf_def, f_eq]; exact hs8_run)
  have hWalk := hs5_wrap evsPost f hWalkPost
  have hf_x0 : f.readReg64 (argReg 0) = 4#64 := by
    rw [f_eq, readReg64_setPC, s8_eq, readReg64_advancePC]
    dsimp only [argReg]
    rw [readReg64_writeReg64_sp, writeReg64_readReg64_diff _ _ _ _ (by decide),
      writeReg64_readReg64_diff _ _ _ _ (by decide), s7_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hf_mem : f.mem = s5.mem := by rw [f_eq]; exact hs8_mem
  let evs := [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
    mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
    mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
    mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))] ++ evsPost
  have hCalls : (project e f evs).calls = [] := by
    dsimp only [project, calls, hmk, evs]
    cases a.preset <;> simp [mkEvent, i0, i1, i2, i3, i4, i5, i20, i21, i22, evsPost]
  have hWrites : (project e f evs).writes = [] := by
    have hstk0 : ((List.range 8).map fun j => (e.state.sp - 80#64) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hstk8 : ((List.range 8).map fun j => (e.state.sp - 80#64 + 8#64) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [bv_add_toNat (by rw [hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    dsimp only [project, dataBytes, hmk, evs]
    simp only [List.flatMap_append, List.filter_append, hs5_wr, evsPost]
    simp only [List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccesses, i5, i20, i21, i22,
      List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.filter_append]
    dsimp only [DataAccess.addresses] at hstk0 hstk8 ⊢
    rw [hstk0, hstk8]; rfl
  have hReads : (project e f evs).reads =
      ((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hstk0 : ((List.range 8).map fun j => s7.sp + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
        rw [hs7_sp]; unfold Within; rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hstk8 : ((List.range 8).map fun j => (s7.sp + 8#64) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
        rw [hs7_sp]; unfold Within; rw [bv_add_toNat (by rw [hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          hsp1_8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    dsimp only [project, dataBytes, hmk, evs]
    simp only [List.flatMap_append, List.filter_append, hs5_rd, evsPost]
    simp only [List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccesses, evalAddrMode,
      i5, i20, i21, i22, MemWidth.bytes, Bool.false_eq_true, List.filter_cons, List.filter_nil,
      beq_self_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.filter_append]
    rw [show s7.readReg64 Reg.sp = s7.sp from rfl]
    dsimp only [DataAccess.addresses] at hstk0 hstk8 ⊢
    rw [hstk0, hstk8]; simp only [List.append_nil]
  have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := by
        show spec.result m a ((project e f evs).status) (project e f evs).after
        dsimp only [spec, GetSeed.spec, GetSeed.result, project]
        rw [ethLibSeed_eq_overflow m a (by have := seedLookaheadOffset_lt a.preset; omega), hf_x0]
        refine ⟨rfl, fun p hp => ?_⟩
        rw [hf_mem]
        exact hs5_out p fun hw => (hadm.stackApart p (hstk_80 p hw)).2.2 hp
      writes := fun p hp => by rw [hWrites] at hp; cases hp
      reads := fun p hp => by
        rw [hReads] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        left; right; left; unfold Within; unfold Fits at hEpFit
        rw [addr_add_nat a.epoch j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      unchanged := fun p _ _ hns => by
        dsimp only [project]; rw [hf_mem]
        exact hs5_out p fun hw => hns (hstk_80 p hw)
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCalls] at hc; cases hc
      stack := by
        dsimp only [project, stackUse, hmk]
        rw [List.foldl_map]
        apply foldl_max_le (fun ev : Event => (e.state.sp - ev.low).toNat) evs 0 640 (by omega)
        intro ev hev
        simp only [evs, evsPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        have h80 : ∀ s : Arm64.State, s.sp = e.state.sp - 80#64 → (e.state.sp - s.sp).toNat ≤ 640 := by
          intro s hs; rw [hs, bv_sub_toNat (by omega), hsp1_nat]; omega
        rcases hev with hev5 | (rfl | rfl | rfl | rfl)
        · exact Nat.le_trans (hs5_low ev (by simp [hev5])) (by decide)
        · exact h80 _ hs5_sp
        · exact h80 _ (by rw [s6_eq]; exact hs5_sp)
        · exact h80 _ hs7_sp
        · rw [s8_eq]; change (e.state.sp - e.state.sp).toNat ≤ 640; rw [BitVec.sub_self]; decide
      steps := by
        dsimp only [project, stepBound, evs, evsPost]
        simp only [hOv, ↓reduceIte]
        simp
      effects := rfl }
  have hRet : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f_eq]; rfl
    · rw [f_eq, s8_eq]; rfl
    · intro k hk1 hk2
      rw [f_eq, readReg64_setPC, s8_eq, readReg64_advancePC]
      dsimp only [argReg]
      rw [readReg64_writeReg64_sp]
      by_cases hk29 : k = 29
      · subst hk29; rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
        exact writeReg64_readReg64_same _ 29#5 (by decide) _
      · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
          intro heq; apply hk29
          have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (29#5 : BitVec 5).toNat = 29 from rfl] at this; exact this
        have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
          intro heq
          have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (30#5 : BitVec 5).toNat = 30 from rfl] at this; omega
        have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (9#5 : BitVec 5).toNat = 9 from rfl] at this; omega
        have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (10#5 : BitVec 5).toNat = 10 from rfl] at this; omega
        have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (31#5 : BitVec 5).toNat = 31 from rfl] at this; omega
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#5 : BitVec 5).toNat = 0 from rfl] at this; omega
        rw [writeReg64_readReg64_diff _ _ _ _ hne30, writeReg64_readReg64_diff _ _ _ _ hne29,
          s7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne0, s6_eq]
        exact hs5_other _ hne9 hne10 hne29 hne31
    · rw [f_eq, readReg64_setPC, s8_eq, readReg64_advancePC, show argReg 18 = .gpr 18#5 from rfl,
        readReg64_writeReg64_sp, writeReg64_readReg64_diff _ _ _ _ (by decide),
        writeReg64_readReg64_diff _ _ _ _ (by decide), s7_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), s6_eq]
      exact hs5_other 18#5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨evs, f, hWalk, hGuar, hRet,
    by rw [hf_mem]; exact hs5_perm, by rw [hf_mem]; exact hs5_lazy,
    by unfold evs; rw [List.map_append,hPfxPC]
       simp only [evsPost,List.map_cons,List.map_nil,mkEvent,hs5_pc,hs6_pc,hs7_pc,hs8_pc]; rfl, hCalls, by simp [project, evs, evsPost], hWrites, hReads⟩

private def beforeHashPCs (e : SeedEnv) (p : Preset) :=
  [caller e, caller e + 4#64, caller e + 8#64, caller e + 12#64, caller e + 16#64, caller e + 20#64, caller e + 24#64, caller e + 28#64, caller e + 32#64, caller e + 36#64, caller e + 40#64, caller e + 44#64, caller e + 48#64, caller e + 52#64, caller e + 56#64] ++
  mixPCs (mix e) p ++ [caller e + 60#64, caller e + 64#64, caller e + 68#64, caller e + 72#64, caller e + 76#64, caller e + 80#64]

private theorem eval_ok_pre_sha (e : SeedEnv) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hNoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ∃ (sPre : Arm64.State) (preEvs : List Event),
      (∀ (evsPost : List Event) (f : Arm64.State),
        DWalk e.prog e.mkEvent 1 sPre f evsPost →
        DWalk e.prog e.mkEvent 0 e.state f (preEvs ++ evsPost)) ∧
      preEvs.map Event.pc = beforeHashPCs e a.preset ∧
      sPre.status = .Running ∧
      sPre.pc = (short e) ∧
      sPre.sp = e.state.sp - 80#64 ∧
      (Arm64.Program.ofWords ((short e)) (shaLinkedWords e) [] Arm64.noSyscalls).CodeLoaded sPre.mem ∧
      (Crypto.ARM64.Imported.program ((crypto e))).CodeLoaded sPre.mem ∧
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded sPre.mem ∧
      (∀ p, sPre.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → sPre.mem.isLazyFree p = false) ∧
      (∀ p, ¬Within (e.state.sp - 80#64).toNat 80 p → sPre.mem.read8 p = m p) ∧
      sPre.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (.gpr 29#5) ∧
      sPre.mem.read64 (e.state.sp - 80#64 + 8#64) = e.state.readReg64 (.gpr 30#5) ∧
      bytesAt sPre.mem.read8 (e.state.sp.toNat - 60) 44 = seedMsgBytes m a ∧
      u64At sPre.mem.read8 (e.state.sp.toNat - 16) = 44 ∧
      (∀ k, (k < 8 ∨ k = 30) →
        sPre.readReg64 (argReg k) =
          if k = 0 then BitVec.ofNat 64 (e.state.sp.toNat - 60)
          else if k = 1 then addr (e.state.sp.toNat - 16)
          else if k = 2 then addr a.out
          else if k = 3 then BitVec.ofNat 64 (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)
          else if k = 4 then addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset))
          else if k = 5 then e.state.readReg64 (.gpr 5#5)
          else if k = 6 then e.state.readReg64 (.gpr 6#5)
          else if k = 7 then e.state.readReg64 (.gpr 7#5)
          else (caller e) + 84#64) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sPre.readReg64 (argReg k) = if k = 29 then e.state.sp - 80#64 else e.state.readReg64 (argReg k)) ∧
      sPre.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) ∧
      preEvs.length = (match a.preset with | .mainnet => 33 | .minimal => 32) ∧
      calls e preEvs = ["lantern_get_randao_mix", "lantern_sha256_short"] ∧
      (∀ ev ∈ preEvs, (e.state.sp - ev.low).toNat ≤ 80) ∧
      dataBytes e false preEvs =
        (((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         ((List.range 4).map fun j => addr a.domain_type + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + 8#64 + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + 8#64 + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true preEvs = [] := by
  have himg0 := himg
  have hent0 := hent
  rcases himg with ⟨_, _, _, _, _, hmk, hprog, hcnMix, hcnSha, _, hmixLoad, hshaLoad, hcryLoad, _⟩
  change e.mkEvent = mkEvent at hmk
  rcases hent with ⟨hStateAlign, hFullStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
    hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hStateLength⟩
  have hStateFit : Fits a.state (beaconStateMinBytes a.preset) := by
    unfold Fits at hFullStateFit ⊢; omega
  have hNoOvV : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := hNoOv
  have hShiftedNoOv : u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 := by
    have hle : seedLookaheadOffset a.preset ≤ epochsPerHistoricalVector a.preset := by
      cases a.preset <;> decide
    omega
  have hsb : e.stackBytes = 640 := hadm.stackBytes
  have hroom : 640 ≤ e.state.sp.toNat := hadm.stackRoom
  have hsp0_lt := e.state.sp.isLt
  let sp0 := e.state.sp
  have hsp0_room : 640 ≤ sp0.toNat := hroom
  have hsp0_al : sp0.toNat % 16 = 0 := hadm.spAligned
  let sp1 := sp0 - 80#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := by
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    have hle : (80#64 : BitVec 64).toNat ≤ sp0.toNat := by dsimp only [sp0]; rw [h80]; omega
    exact (bv_sub_toNat hle).trans (by rw [h80])
  have hstkApart := hadm.stackApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  have hstk_80 : ∀ p, Within sp1.toNat 80 p → stack e p := by
    intro p ⟨hp1, hp2⟩; unfold stack; rw [hsb]
    change sp0.toNat - 640 ≤ p.toNat ∧ p.toNat < sp0.toNat; rw [hsp1_nat] at hp1 hp2; omega
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have h40 : (0x40#64 : BitVec 64).toNat = 0x40 := rfl
  have h48 : (0x48#64 : BitVec 64).toNat = 0x48 := rfl
  have h14 : (0x14#64 : BitVec 64).toNat = 0x14 := rfl
  have h18 : (0x18#64 : BitVec 64).toNat = 0x18 := rfl
  have h20 : (0x20#64 : BitVec 64).toNat = 0x20 := rfl
  have hsp1_8 : (sp1 + 8#64).toNat = sp0.toNat - 72 := by
    rw [bv_add_toNat (by rw [hsp1_nat, h8]; omega), hsp1_nat, h8]; omega
  have hplaced := hadm.placed
  have hmem0 := hadm.memory
  have hcl_caller0 : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset)
      [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hcl_mix0 := hmixLoad
  have hcl_sha0 := hshaLoad
  have hstk_in : ∀ off < 80, stack e (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hstk_80 _ (by
      unfold Within
      rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have hfetch_caller : ∀ (s : Arm64.State) (k : Fin 26) (inst : Arm64.Instr),
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val) →
      decode (callerLinkedWords e a.preset)[k.val]! = some inst →
      e.prog.fetchMem s.mem s.pc = some inst := by
    intro s k inst hcl hpc hdec
    rw [hprog, hpc]
    have hk : k.val < (callerLinkedWords e a.preset).length := by rw [callerLinkedWords_length]; exact k.isLt
    rw [getElem!_pos (callerLinkedWords e a.preset) k.val hk] at hdec
    exact fetch_word_list (caller e) (callerLinkedWords e a.preset) s.mem hcl k.val hk inst hdec
  obtain ⟨s5, hs5_wrap, hPfxPC, hs5_run, hs5_pc, hs5_sp, hs5_spAl, hs5_c, hs5_cload, hs5_mixLoad,
      hs5_shaLoad, hs5_cryLoad, hs5_perm, hs5_lazy, hs5_out, hs5_slot0, hs5_slot8,
      hs5_x0, hs5_x1, hs5_x2, hs5_x3, hs5_x9, hs5_x10, hs5_x29, hs5_other, hs5_low, hs5_rd, hs5_wr⟩ :=
    eval_prefix_5 e m a hent0 himg0 hadm
  have hs5_cfalse : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false (by omega)
  -- Step 5: i5 (b.cs not taken -> (caller e) + 24)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 :=
    hfetch_caller s5 ⟨5, by decide⟩ i5 hs5_cload hs5_pc (by simpa using dec_caller e a.preset ⟨5, by decide⟩)
  obtain ⟨sBeforeSub, hsBeforeSub_def⟩ : ∃ s, s = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have sBeforeSub_eq : sBeforeSub = s5.advancePC := by
    rw [hsBeforeSub_def, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, Arm64.ConditionHolds]
    simp only [hs5_cfalse, Bool.false_eq_true, ite_false]
  have hsBeforeSub_run : sBeforeSub.status = .Running := by rw [sBeforeSub_eq]; exact hs5_run
  have hsBeforeSub_pc : sBeforeSub.pc = caller e + 24#64 := by
    rw [sBeforeSub_eq, pc_advancePC, hs5_pc, BitVec.add_assoc]; rfl
  have hfSub : e.prog.fetchMem sBeforeSub.mem sBeforeSub.pc = some iSubtract :=
    hfetch_caller sBeforeSub ⟨6, by decide⟩ iSubtract
      (by rw [sBeforeSub_eq]; exact hs5_cload) hsBeforeSub_pc
      (by simpa using dec_caller e a.preset ⟨6, by decide⟩)
  obtain ⟨s6, hs6_def⟩ : ∃ s, s = e.prog.evalInst iSubtract sBeforeSub := ⟨_, rfl⟩
  have hsBeforeSub_x10 : sBeforeSub.readReg64 (.gpr 10#5) =
      BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) := by
    rw [sBeforeSub_eq, readReg64_advancePC]; exact hs5_x10
  have hVector : epochsPerHistoricalVector a.preset = seedLookaheadOffset a.preset + 2 := by
    cases a.preset <;> decide
  have hsSubValue :
      BitVec.ofNat 64 (u64At m a.epoch + epochsPerHistoricalVector a.preset) - 2#64 =
        BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset) := by
    rw [hVector, ← Nat.add_assoc, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hSubExec : e.prog.evalInst iSubtract sBeforeSub =
      (sBeforeSub.writeReg64 (.gpr 10#5) (sBeforeSub.readReg64 (.gpr 10#5) - 2#64)).advancePC := by
    have hsub (x : BitVec 64) : (AddWithCarry64 x (~~~(2#64)) true).1 = x - 2#64 := by
      apply BitVec.eq_of_toNat_eq
      change (1#65 + (0xfffffffffffffffd#65 + x.setWidth 65)).toNat % 2^64 =
        (x - 2#64).toNat
      have hx := x.isLt
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide),
        BitVec.toNat_sub]
      change (1 + (18446744073709551613 + x.toNat) % 2^65) % 2^65 % 2^64 =
        (18446744073709551616 - 2 + x.toNat) % 2^64
      have hinner : 18446744073709551613 + x.toNat < 2^65 := by omega
      have houter : 1 + (18446744073709551613 + x.toNat) < 2^65 := by omega
      rw [Nat.mod_eq_of_lt hinner, Nat.mod_eq_of_lt houter]
      congr 1
      omega
    rw [hprog]
    change (sBeforeSub.writeReg64 (.gpr 10#5)
      (AddWithCarry64 (sBeforeSub.readReg64 (.gpr 10#5)) (~~~(2#64)) true).1).advancePC = _
    rw [hsub]
  have s6_eq : s6 = (s5.writeReg64 (.gpr 10#5)
      (BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset))).advancePC.advancePC := by
    rw [hs6_def, hSubExec, hsBeforeSub_x10, hsSubValue, sBeforeSub_eq]
    rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs6_pc : s6.pc = caller e + 28#64 := by
    rw [s6_eq, pc_advancePC, pc_advancePC, pc_writeReg64, hs5_pc]; bv_omega
  have hs6_sp : s6.sp = sp1 := by rw [s6_eq]; exact hs5_sp
  have hs6_spAl : s6.spAligned = true := by rw [s6_eq]; exact hs5_spAl
  -- Step 6: i6 (str x10, [sp, #64])
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 :=
    hfetch_caller s6 ⟨7, by decide⟩ i6 (by rw [s6_eq]; exact hs5_cload) hs6_pc (by simpa using dec_caller e a.preset ⟨7, by decide⟩)
  have hcw6 : s6.mem.canWrite (s6.sp + 0x40#64) 8 = true := by
    have hs6_mem : s6.mem = s5.mem := by rw [s6_eq]; rfl
    rw [hs6_sp, hs6_mem]
    exact canWrite_of_perm_eq hs5_perm _ _ |>.trans (canWrite8_of_canWrite1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (64 + j) (by omega))).2)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  let shEpNat := sp0.toNat - 16
  have hshEp_eq : sp1 + 0x40#64 = addr shEpNat := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [hsp1_nat, h40]; omega), hsp1_nat, h40, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [shEpNat]; omega
  have hshEp_fit : Fits shEpNat 8 := by unfold Fits; dsimp only [shEpNat]; omega
  have hs6_x10 : s6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset) := by
    rw [s6_eq, readReg64_advancePC, readReg64_advancePC]; exact writeReg64_readReg64_same _ _ (by decide) _
  have s7_eq : s7 = (s6.setMem (s5.mem.write64 (addr shEpNat) (BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset)))).advancePC := by
    rw [hs7_def, hprog]; dsimp only [Arm64.Program.evalInst, i6]
    rw [exec_str_sp_x64 _ 10#5 0x40#64 s6 hs6_spAl hcw6, hs6_sp, hshEp_eq, hs6_x10, s6_eq]; rfl
  -- Step 7: i7 (str x3, [sp, #72])
  have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
  have hs7_pc : s7.pc = (caller e) + 32#64 := by rw [s7_eq, pc_advancePC, pc_setMem, hs6_pc, BitVec.add_assoc]; rfl
  have hs7_sp : s7.sp = sp1 := by rw [s7_eq]; exact hs6_sp
  have hs7_spAl : s7.spAligned = true := by rw [s7_eq]; exact hs6_spAl
  have hs7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := fun p => by
    rw [s7_eq]; dsimp only [State.advancePC, State.setMem]; rw [perm_write64]; exact hs5_perm p
  have hs7_lazy : ∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := fun p hp => by
    rw [s7_eq]; dsimp only [State.advancePC, State.setMem]; exact isLazyFree_write64_false _ _ _ _ (hs5_lazy p hp)
  have hs7_out : ∀ p, ¬Within sp1.toNat 80 p → s7.mem.read8 p = m p := fun p hp => by
    rw [s7_eq]; dsimp only [State.advancePC, State.setMem]
    rw [read8_write64_outside _ _ hshEp_fit _ _ (fun hw => hp (by unfold Within at hw ⊢; dsimp only [shEpNat] at hw; omega))]
    exact hs5_out p hp
  have hs7_pres_80 : ∀ {base_w len_w}, base_w + len_w ≤ 80 →
      ∀ p, ¬Within (sp1.toNat + base_w) len_w p →
        ∀ q, ¬Within shEpNat 8 q → True := fun _ _ _ _ _ => trivial
  have hcw7 : s7.mem.canWrite (s7.sp + 0x48#64) 8 = true := by
    rw [hs7_sp]
    exact canWrite_of_perm_eq hs7_perm _ _ |>.trans (canWrite8_of_canWrite1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (72 + j) (by omega))).2)
  let outSlotNat := sp0.toNat - 8
  have houtSlot_eq : sp1 + 0x48#64 = addr outSlotNat := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [hsp1_nat, h48]; omega), hsp1_nat, h48, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [outSlotNat]; omega
  have houtSlot_fit : Fits outSlotNat 8 := by unfold Fits; dsimp only [outSlotNat]; omega
  have hs7_caller_load : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s7.mem := by
    refine codeLoaded_of_mem_eq hs5_cload (fun i hi => ?_) (fun p => (hs7_perm p).trans (hs5_perm p).symm)
      (fun p hp => by rw [s7_eq]; exact isLazyFree_write64_false _ _ _ _ hp)
    rw [s7_eq]; dsimp only [State.advancePC, State.setMem]
    rw [show (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).base = (caller e) from rfl]
    refine read8_write64_outside _ _ hshEp_fit _ ((caller e) + BitVec.ofNat 64 i) fun hw =>
      (hstkApart ((caller e) + BitVec.ofNat 64 i) (hstk_80 ((caller e) + BitVec.ofNat 64 i) (by
        unfold Within at hw ⊢
        dsimp only [shEpNat] at hw; rw [hsp1_nat]; omega))).1 (by
        apply callerByte himg0 hplaced
        rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi
        exact hi)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 :=
    hfetch_caller s7 ⟨8, by decide⟩ i7 hs7_caller_load hs7_pc (by simpa using dec_caller e a.preset ⟨8, by decide⟩)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.out := by
    rw [s7_eq, s6_eq]; exact hs5_x3
  have s8_eq : s8 = (s7.setMem (s7.mem.write64 (addr outSlotNat) (addr a.out))).advancePC := by
    rw [hs8_def, hprog]; dsimp only [Arm64.Program.evalInst, i7]
    rw [exec_str_sp_x64 _ 3#5 0x48#64 s7 hs7_spAl hcw7, hs7_sp, houtSlot_eq, hs7_x3]
  -- Step 8: i8 (ldr w10, [x2])
  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
  have hs8_pc : s8.pc = (caller e) + 36#64 := by rw [s8_eq, pc_advancePC, pc_setMem, hs7_pc, BitVec.add_assoc]; rfl
  have hs8_sp : s8.sp = sp1 := by rw [s8_eq]; exact hs7_sp
  have hs8_spAl : s8.spAligned = true := by rw [s8_eq]; exact hs7_spAl
  have hs8_perm : ∀ p, s8.mem.perm p = e.state.mem.perm p := fun p => by
    rw [s8_eq]; dsimp only [State.advancePC, State.setMem]; rw [perm_write64]; exact hs7_perm p
  have hs8_lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false := fun p hp => by
    rw [s8_eq]; dsimp only [State.advancePC, State.setMem]; exact isLazyFree_write64_false _ _ _ _ (hs7_lazy p hp)
  have hs8_out : ∀ p, ¬Within sp1.toNat 80 p → s8.mem.read8 p = m p := fun p hp => by
    rw [s8_eq]; dsimp only [State.advancePC, State.setMem]
    rw [read8_write64_outside _ _ houtSlot_fit _ _ (fun hw => hp (by unfold Within at hw ⊢; dsimp only [outSlotNat] at hw; omega))]
    exact hs7_out p hp
  have hs8_caller_load : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s8.mem := by
    refine codeLoaded_of_mem_eq hs7_caller_load (fun i hi => ?_) (fun p => (hs8_perm p).trans (hs7_perm p).symm)
      (fun p hp => by rw [s8_eq]; exact isLazyFree_write64_false _ _ _ _ hp)
    rw [s8_eq]; dsimp only [State.advancePC, State.setMem]
    rw [show (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).base = (caller e) from rfl]
    refine read8_write64_outside _ _ houtSlot_fit _ ((caller e) + BitVec.ofNat 64 i) fun hw =>
      (hstkApart ((caller e) + BitVec.ofNat 64 i) (hstk_80 ((caller e) + BitVec.ofNat 64 i) (by
        unfold Within at hw ⊢
        dsimp only [outSlotNat] at hw; rw [hsp1_nat]; omega))).1 (by
        apply callerByte himg0 hplaced
        rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi
        exact hi)
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.domain_type := by rw [s8_eq, s7_eq, s6_eq]; exact hs5_x2
  have hcr8 : s8.mem.canRead (addr a.domain_type) 4 = true :=
    canRead_of_perm_mono hs8_perm hs8_lazy _ _ (canRead4_of_canRead1 _ _ fun j hj =>
      hreadPerm _ (Or.inr (Or.inr (show Within a.domain_type 4 (addr a.domain_type + BitVec.ofNat 64 j) from by
        unfold Within; unfold Fits at hDomFit; rw [addr_add_nat a.domain_type j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 :=
    hfetch_caller s8 ⟨9, by decide⟩ i8 hs8_caller_load hs8_pc (by simpa using dec_caller e a.preset ⟨9, by decide⟩)
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  let domVal32 := s8.mem.read32 (addr a.domain_type)
  have s9_eq : s9 = (s8.writeReg32 (.gpr 10#5) domVal32).advancePC := by
    rw [hs9_def, hprog]; dsimp only [Arm64.Program.evalInst, i8]
    rw [exec_ldr_gpr_w32 _ 10#5 2#5 s8 (by rw [hs8_x2]; exact hcr8), hs8_x2]
  -- Step 9: i9 (str w10, [sp, #16])
  have hs9_run : s9.status = .Running := by rw [s9_eq]; exact hs8_run
  have hs9_pc : s9.pc = (caller e) + 40#64 := by rw [s9_eq, pc_advancePC, pc_writeReg32, hs8_pc, BitVec.add_assoc]; rfl
  have hs9_sp : s9.sp = sp1 := by rw [s9_eq]; exact hs8_sp
  have hs9_spAl : s9.spAligned = true := by rw [s9_eq]; exact hs8_spAl
  have hs9_mem : s9.mem = s8.mem := by rw [s9_eq]; rfl
  have hs9_x10_tr : (s9.readReg64 (.gpr 10#5)).truncate 32 = domVal32 := by
    rw [s9_eq, readReg64_advancePC]; dsimp only [State.writeReg32]
    rw [writeReg64_readReg64_same _ 10#5 (by decide) _]; bv_omega
  let msgAddr := sp0.toNat - 60
  have hmsg_eq : sp1 + 0x14#64 = addr msgAddr := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [hsp1_nat, h14]; omega), hsp1_nat, h14, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [msgAddr]; omega
  have hmsg_fit : Fits msgAddr 44 := by unfold Fits; dsimp only [msgAddr]; omega
  have hmsg_fit4 : Fits msgAddr 4 := by unfold Fits at hmsg_fit ⊢; omega
  have hcw9 : s9.mem.canWrite (s9.sp + 0x14#64) 4 = true := by
    rw [hs9_mem, hs9_sp]
    exact canWrite_of_perm_eq hs8_perm _ _ |>.trans (canWrite4_of_canWrite1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (20 + j) (by omega))).2)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 :=
    hfetch_caller s9 ⟨10, by decide⟩ i9 (by rw [hs9_mem]; exact hs8_caller_load) hs9_pc (by simpa using dec_caller e a.preset ⟨10, by decide⟩)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have s10_eq : s10 = (s9.setMem (s8.mem.write32 (addr msgAddr) domVal32)).advancePC := by
    rw [hs10_def, hprog]; dsimp only [Arm64.Program.evalInst, i9]
    rw [exec_str_sp_w32 _ 10#5 0x14#64 s9 hs9_spAl hcw9, hs9_sp, hmsg_eq, hs9_x10_tr, hs9_mem]
  -- Step 10: i10 (stur x9, [sp, #20])
  have hs10_run : s10.status = .Running := by rw [s10_eq]; exact hs9_run
  have hs10_pc : s10.pc = (caller e) + 44#64 := by rw [s10_eq, pc_advancePC, pc_setMem, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_sp : s10.sp = sp1 := by rw [s10_eq]; exact hs9_sp
  have hs10_spAl : s10.spAligned = true := by rw [s10_eq]; exact hs9_spAl
  have hs10_perm : ∀ p, s10.mem.perm p = e.state.mem.perm p := fun p => by
    rw [s10_eq]; dsimp only [State.advancePC, State.setMem]; rw [perm_write32]; exact hs8_perm p
  have hs10_lazy : ∀ p, e.state.mem.isLazyFree p = false → s10.mem.isLazyFree p = false := fun p hp => by
    rw [s10_eq]; dsimp only [State.advancePC, State.setMem]; exact isLazyFree_write32_false _ _ _ _ (hs8_lazy p hp)
  have hs10_out : ∀ p, ¬Within sp1.toNat 80 p → s10.mem.read8 p = m p := fun p hp => by
    rw [s10_eq]; dsimp only [State.advancePC, State.setMem]
    rw [read8_write32_outside _ _ hmsg_fit4 _ _ (fun hw => hp (by unfold Within at hw ⊢; dsimp only [msgAddr] at hw; rw [hsp1_nat]; omega))]
    exact hs8_out p hp
  have hs10_caller_load : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s10.mem := by
    refine codeLoaded_of_mem_eq hs8_caller_load (fun i hi => ?_) (fun p => (hs10_perm p).trans (hs8_perm p).symm)
      (fun p hp => by rw [s10_eq]; exact isLazyFree_write32_false _ _ _ _ hp)
    rw [s10_eq]; dsimp only [State.advancePC, State.setMem]
    refine read8_write32_outside _ _ hmsg_fit4 _ ((caller e) + BitVec.ofNat 64 i) fun hw =>
      (hstkApart ((caller e) + BitVec.ofNat 64 i) (hstk_80 ((caller e) + BitVec.ofNat 64 i) (by
        unfold Within at hw ⊢
        dsimp only [msgAddr] at hw; rw [hsp1_nat]; omega))).1 (by
        apply callerByte himg0 hplaced
        rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi
        exact hi)
  have hcw10 : s10.mem.canWrite (s10.sp + 0x18#64) 8 = true := by
    rw [hs10_sp]
    exact canWrite_of_perm_eq hs10_perm _ _ |>.trans (canWrite8_of_canWrite1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (24 + j) (by omega))).2)
  have hmsg4_eq : sp1 + 0x18#64 = addr (msgAddr + 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [hsp1_nat, h18]; omega), hsp1_nat, h18, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [msgAddr]; omega
  have hmsg4_fit : Fits (msgAddr + 4) 8 := by unfold Fits at hmsg_fit ⊢; omega
  have hs10_x9 : s10.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [s10_eq, readReg64_advancePC, readReg64_setMem, s9_eq, readReg64_advancePC]
    dsimp only [State.writeReg32]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s8_eq, readReg64_advancePC, readReg64_setMem,
      s7_eq, readReg64_advancePC, readReg64_setMem, s6_eq, readReg64_advancePC, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hs5_x9
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 :=
    hfetch_caller s10 ⟨11, by decide⟩ i10 hs10_caller_load hs10_pc (by simpa using dec_caller e a.preset ⟨11, by decide⟩)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have s11_eq : s11 = (s10.setMem (s10.mem.write64 (addr (msgAddr + 4)) (BitVec.ofNat 64 (u64At m a.epoch)))).advancePC := by
    rw [hs11_def, hprog]; dsimp only [Arm64.Program.evalInst, i10]
    rw [exec_str_sp_x64 _ 9#5 0x18#64 s10 hs10_spAl hcw10, hs10_sp, hmsg4_eq, hs10_x9]
  -- Step 11: i11 (add x1, sp, #0x40)
  have hs11_run : s11.status = .Running := by rw [s11_eq]; exact hs10_run
  have hs11_pc : s11.pc = (caller e) + 48#64 := by rw [s11_eq, pc_advancePC, pc_setMem, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_sp : s11.sp = sp1 := by rw [s11_eq]; exact hs10_sp
  have hs11_perm : ∀ p, s11.mem.perm p = e.state.mem.perm p := fun p => by
    rw [s11_eq]; dsimp only [State.advancePC, State.setMem]; rw [perm_write64]; exact hs10_perm p
  have hs11_lazy : ∀ p, e.state.mem.isLazyFree p = false → s11.mem.isLazyFree p = false := fun p hp => by
    rw [s11_eq]; dsimp only [State.advancePC, State.setMem]; exact isLazyFree_write64_false _ _ _ _ (hs10_lazy p hp)
  have hs11_caller_load : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s11.mem := by
    refine codeLoaded_of_mem_eq hs10_caller_load (fun i hi => ?_) (fun p => (hs11_perm p).trans (hs10_perm p).symm)
      (fun p hp => by rw [s11_eq]; exact isLazyFree_write64_false _ _ _ _ hp)
    rw [s11_eq]; dsimp only [State.advancePC, State.setMem]
    refine read8_write64_outside _ _ hmsg4_fit _ ((caller e) + BitVec.ofNat 64 i) fun hw =>
      (hstkApart ((caller e) + BitVec.ofNat 64 i) (hstk_80 ((caller e) + BitVec.ofNat 64 i) (by
        unfold Within at hw ⊢
        dsimp only [msgAddr] at hw; rw [hsp1_nat]; omega))).1 (by
        apply callerByte himg0 hplaced
        rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi
        exact hi)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 :=
    hfetch_caller s11 ⟨12, by decide⟩ i11 hs11_caller_load hs11_pc (by simpa using dec_caller e a.preset ⟨12, by decide⟩)
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have s12_eq : s12 = (s11.writeReg64 (.gpr 1#5) (addr shEpNat)).advancePC := by
    rw [hs12_def, hprog]; dsimp only [Arm64.Program.evalInst, i11]
    rw [exec_add_imm _ (.gpr 1#5) .sp 0x40#12 s11, show s11.readReg64 .sp = s11.sp from rfl, hs11_sp,
      show (0x40#12 : BitVec 12).zeroExtend 64 = 0x40#64 from rfl, hshEp_eq]
  -- Step 12: i12 (add x2, sp, #0x1c)
  have hs12_run : s12.status = .Running := by rw [s12_eq]; exact hs11_run
  have hs12_pc : s12.pc = (caller e) + 52#64 := by rw [s12_eq, pc_advancePC, pc_writeReg64, hs11_pc, BitVec.add_assoc]; rfl
  have hs12_sp : s12.sp = sp1 := by rw [s12_eq]; exact hs11_sp
  have hs12_mem : s12.mem = s11.mem := by rw [s12_eq]; rfl
  let scratchOutNat := msgAddr + 12
  have hscr_eq : sp1 + 0x20#64 = addr scratchOutNat := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [hsp1_nat, h20]; omega), hsp1_nat, h20, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [scratchOutNat, msgAddr]; omega
  have hscr_fit : Fits scratchOutNat 32 := by unfold Fits at hmsg_fit ⊢; dsimp only [scratchOutNat]; omega
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 :=
    hfetch_caller s12 ⟨13, by decide⟩ i12 (by rw [hs12_mem]; exact hs11_caller_load) hs12_pc (by simpa using dec_caller e a.preset ⟨13, by decide⟩)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have s13_eq : s13 = (s12.writeReg64 (.gpr 2#5) (addr scratchOutNat)).advancePC := by
    rw [hs13_def, hprog]; dsimp only [Arm64.Program.evalInst, i12]
    rw [exec_add_imm _ (.gpr 2#5) .sp 0x20#12 s12, show s12.readReg64 .sp = s12.sp from rfl, hs12_sp,
      show (0x20#12 : BitVec 12).zeroExtend 64 = 0x20#64 from rfl, hscr_eq]
  -- Step 13: (i13 e) (bl +0x28 -> (mix e))
  have hs13_run : s13.status = .Running := by rw [s13_eq]; exact hs12_run
  have hs13_pc : s13.pc = (caller e) + 56#64 := by rw [s13_eq, pc_advancePC, pc_writeReg64, hs12_pc, BitVec.add_assoc]; rfl
  have hs13_sp : s13.sp = sp1 := by rw [s13_eq]; exact hs12_sp
  have hs13_mem : s13.mem = s11.mem := by rw [s13_eq]; exact hs12_mem
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some (i13 e) :=
    hfetch_caller s13 ⟨14, by decide⟩ (i13 e) (by rw [hs13_mem]; exact hs11_caller_load) hs13_pc (by simpa using dec_caller e a.preset ⟨14, by decide⟩)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst (i13 e) s13 := ⟨_, rfl⟩
  have s14_eq : s14 = (s13.writeReg64 (.gpr 30#5) ((caller e) + 60#64)).setPC ((mix e)) := by
    rw [hs14_def, hprog]; change (s13.writeReg64 (.gpr 30#5) (s13.pc + 4#64)).setPC
      (s13.pc + ((mixImm e).signExtend 64 <<< 2)) = _
    rw [hs13_pc, himg0.mixTarget, BitVec.add_assoc]; rfl
  -- Check memory facts on s14 (= s11.mem)
  have hs14_run : s14.status = .Running := by rw [s14_eq]; exact hs13_run
  have hs14_pc : s14.pc = (mix e) := by rw [s14_eq]; rfl
  have hs14_sp : s14.sp = sp1 := by rw [s14_eq]; exact hs13_sp
  have hs14_spAl : s14.spAligned = true := by rw [s14_eq, s13_eq, s12_eq, s11_eq]; exact hs10_spAl
  have hs14_mem : s14.mem = s11.mem := by rw [s14_eq]; exact hs13_mem
  have hs14_perm : ∀ p, s14.mem.perm p = e.state.mem.perm p := fun p => by rw [hs14_mem]; exact hs11_perm p
  have hs14_lazy : ∀ p, e.state.mem.isLazyFree p = false → s14.mem.isLazyFree p = false := fun p hp => by
    rw [hs14_mem]; exact hs11_lazy p hp
  have hs14_out : ∀ p, ¬Within sp1.toNat 80 p → s14.mem.read8 p = m p := fun p hp => by
    rw [hs14_mem, s11_eq]; dsimp only [State.advancePC, State.setMem]
    rw [read8_write64_outside _ _ hmsg4_fit _ _ (fun hw => hp (by unfold Within at hw ⊢; dsimp only [msgAddr] at hw; rw [hsp1_nat]; omega))]
    exact hs10_out p hp
  have hs14_x0 : s14.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s13_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s11_eq, readReg64_advancePC, readReg64_setMem,
      s10_eq, readReg64_advancePC, readReg64_setMem,
      s9_eq, readReg64_advancePC]
    dsimp only [State.writeReg32]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide),
      s8_eq, readReg64_advancePC, readReg64_setMem,
      s7_eq, readReg64_advancePC, readReg64_setMem,
      s6_eq, readReg64_advancePC, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hs5_x0
  have hs14_x1 : s14.readReg64 (.gpr 1#5) = addr shEpNat := by
    rw [s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s13_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s12_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs14_x2 : s14.readReg64 (.gpr 2#5) = addr scratchOutNat := by
    rw [s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      s13_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs14_shEp_val : u64At s14.mem.read8 shEpNat = u64At m a.epoch + seedLookaheadOffset a.preset := by
    have h64 : s14.mem.read64 (addr shEpNat) = BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset) := by
      rw [hs14_mem]
      refine read64_of_read8_eq _ s7.mem (addr shEpNat) (fun j hj => ?_) |>.trans ?_
      · rw [addr_add_nat shEpNat j (by unfold Fits at hshEp_fit; omega)]
        rw [s11_eq, State.advancePC, State.setMem,
          read8_write64_outside _ _ hmsg4_fit _ _ (by unfold Within; dsimp only [shEpNat, msgAddr] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          s10_eq, State.advancePC, State.setMem,
          read8_write32_outside _ _ hmsg_fit4 _ _ (by unfold Within; dsimp only [shEpNat, msgAddr] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          s8_eq, State.advancePC, State.setMem,
          read8_write64_outside _ _ houtSlot_fit _ _ (by unfold Within; dsimp only [shEpNat, outSlotNat] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
      · rw [s7_eq, State.advancePC, State.setMem, read64_write64_self _ shEpNat hshEp_fit]
    have hto := read64_toNat_eq_u64At s14.mem s14.mem.read8 (fun _ => rfl) shEpNat
    rw [h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hShiftedNoOv] at hto
    exact hto.symm
  have hs14_not_stk_load : ∀ {progB : Arm64.Program} (himg_sub : ∀ i, i < progB.code.length → image e (progB.base + BitVec.ofNat 64 i)),
      progB.CodeLoaded e.state.mem → progB.CodeLoaded s14.mem := fun {progB} himg_sub hcl =>
    codeLoaded_of_mem_eq hcl (fun i hi => by
      have hw : ¬Within sp1.toNat 80 (progB.base + BitVec.ofNat 64 i) := fun h =>
        (hstkApart _ (hstk_80 _ h)).1 (himg_sub i hi)
      exact (hs14_out _ hw).trans (hmem0 _).symm) hs14_perm hs14_lazy
  have hs14_mixLoad := hs14_not_stk_load (progB :=
      Arm64.Program.ofWords (mix e) (mixWords a.preset) [] Arm64.noSyscalls)
        (fun i hi => mixByte himg0 hplaced (by
          rw [ofWords_noSyscalls_code_length] at hi
          exact lt_of_lt_of_le hi (mixCodeSize_le a.preset)))
        hcl_mix0
  -- Call lantern_get_randao_mix at +92
  have hs14_epPerm : s14.mem.canRead (addr shEpNat) 8 = true :=
    canRead_of_perm_mono hs14_perm hs14_lazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
      (hstkPerm _ (hstk_80 _ (by
        unfold Within; unfold Fits at hshEp_fit
        rw [addr_add_nat shEpNat j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [shEpNat]; rw [hsp1_nat]; omega))).1)
  have hs14_srcPerm : ∀ k < 32, s14.mem.canRead (addr (a.state + randaoMixesOffset a.preset +
      32 * (u64At s14.mem.read8 shEpNat % epochsPerHistoricalVector a.preset) + k)) 1 = true := fun k hk => by
    rw [hs14_shEp_val]
    have hidx : (u64At m a.epoch + seedLookaheadOffset a.preset) % epochsPerHistoricalVector a.preset <
        epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
    have hmix := mix_bounds a.preset
    exact canRead_of_perm_mono hs14_perm hs14_lazy _ _ (hreadPerm _ (Or.inl (by
      unfold Within; unfold Fits at hStateFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
  have hs14_outPerm : ∀ k < 32, s14.mem.canWrite (addr (scratchOutNat + k)) 1 = true := fun k hk =>
    canWrite_of_perm_eq hs14_perm _ _ |>.trans (hstkPerm _ (hstk_80 _ (by
      unfold Within; unfold Fits at hscr_fit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega))).2
  have hs14_srcNotOut : ∀ j < 32, ¬Within scratchOutNat 32 (addr (a.state + randaoMixesOffset a.preset +
      32 * (u64At s14.mem.read8 shEpNat % epochsPerHistoricalVector a.preset) + j)) := fun j hj hw => by
    rw [hs14_shEp_val] at hw
    have hidx : (u64At m a.epoch + seedLookaheadOffset a.preset) % epochsPerHistoricalVector a.preset <
        epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
    have hmix := mix_bounds a.preset
    have hstk_p : stack e (addr (a.state + randaoMixesOffset a.preset +
        32 * ((u64At m a.epoch + seedLookaheadOffset a.preset) % epochsPerHistoricalVector a.preset) + j)) :=
      hstk_80 _ (by unfold Within at hw ⊢; dsimp only [scratchOutNat, msgAddr] at hw; rw [hsp1_nat]; omega)
    exact (hstkApart _ hstk_p).2.1 (Or.inl (by
      unfold Within; unfold Fits at hStateFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hs14_outNotCode : ∀ k < 32, ¬Within ((mix e)).toNat (4 * (mixWords a.preset).length) (addr (scratchOutNat + k)) := fun k hk hw => by
    have hstk_p : stack e (addr (scratchOutNat + k)) := hstk_80 _ (by
      unfold Within; unfold Fits at hscr_fit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega)
    apply (hstkApart _ hstk_p).1
    unfold image Within at *
    have hmixSize := mixCodeSize_le a.preset
    have h0 := himg0.mixBeforeShort
    have h1 := himg0.shortBeforeSeed
    have h2 := himg0.seedBeforeCrypto
    change e.base.toNat ≤ (addr (scratchOutNat + k)).toNat ∧
      (addr (scratchOutNat + k)).toNat < e.base.toNat + 4 * (mixWords a.preset).length at hw
    omega
  obtain ⟨fMix, evsMix, hWalkMix, hLenMix, hMixPC, hfm_run, hfm_pc, hfm_sp, hfm_spAl, _, hfm_x3, hfm_x4, hfm_regs,
      hfm_perm, hfm_lazy, hfm_out, hfm_in, hfm_evs, hfm_rd, hfm_wr⟩ :=
    step_mix_call e.prog (mix e) (caller e) (callerLinkedWords e a.preset) a.preset s14 a.state shEpNat scratchOutNat hprog hs14_mixLoad
      hs14_run hs14_pc hs14_x0 hs14_x1 hs14_x2 hStateFit hshEp_fit hscr_fit
      hs14_epPerm hs14_srcPerm hs14_outPerm hs14_srcNotOut hs14_outNotCode
  -- Post-mix caller instructions: i14..i17
  have hfm_pc_eq : fMix.pc = (caller e) + 60#64 := by rw [hfm_pc, s14_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hfm_sp_eq : fMix.sp = sp1 := by rw [hfm_sp, hs14_sp]
  have hfm_spAl_eq : fMix.spAligned = true := by rw [hfm_spAl, hs14_spAl]
  have hfm_perm_e : ∀ p, fMix.mem.perm p = e.state.mem.perm p := fun p => (hfm_perm p).trans (hs14_perm p)
  have hfm_lazy_e : ∀ p, e.state.mem.isLazyFree p = false → fMix.mem.isLazyFree p = false := fun p hp =>
    hfm_lazy p (hs14_lazy p hp)
  have hfm_outside_80 : ∀ p, ¬Within sp1.toNat 80 p → fMix.mem.read8 p = m p := fun p hp =>
    (hfm_out p (fun hw => hp (by unfold Within at hw ⊢; dsimp only [scratchOutNat, msgAddr] at hw; rw [hsp1_nat]; omega))).trans
      (hs14_out p hp)
  have hfm_not_stk_load : ∀ {progB : Arm64.Program} (himg_sub : ∀ i, i < progB.code.length → image e (progB.base + BitVec.ofNat 64 i)),
      progB.CodeLoaded e.state.mem → progB.CodeLoaded fMix.mem := fun {progB} himg_sub hcl =>
    codeLoaded_of_mem_eq hcl (fun i hi => by
      have hw : ¬Within sp1.toNat 80 (progB.base + BitVec.ofNat 64 i) := fun h =>
        (hstkApart _ (hstk_80 _ h)).1 (himg_sub i hi)
      exact (hfm_outside_80 _ hw).trans (hmem0 _).symm) hfm_perm_e hfm_lazy_e
  have hfm_caller_load := hfm_not_stk_load (progB := Arm64.Program.ofWords (caller e)
      (callerLinkedWords e a.preset) [] Arm64.noSyscalls) (fun i hi =>
        callerByte himg0 hplaced (by rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi; exact hi)) hcl_caller0
  -- Step 14: i14 (add x0, sp, #0x10)
  have hf14 : e.prog.fetchMem fMix.mem fMix.pc = some i14 :=
    hfetch_caller fMix ⟨15, by decide⟩ i14 hfm_caller_load hfm_pc_eq (by simpa using dec_caller e a.preset ⟨15, by decide⟩)
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = e.prog.evalInst i14 fMix := ⟨_, rfl⟩
  have s15_eq : s15 = (fMix.writeReg64 (.gpr 0#5) (addr msgAddr)).advancePC := by
    rw [hs15_def, hprog]; dsimp only [Arm64.Program.evalInst, i14]
    rw [exec_add_imm _ (.gpr 0#5) .sp 0x14#12 fMix, show fMix.readReg64 .sp = fMix.sp from rfl,
      hfm_sp_eq, show (0x14#12 : BitVec 12).zeroExtend 64 = 0x14#64 from rfl, hmsg_eq]
  have hs15_run : s15.status = .Running := by rw [s15_eq]; exact hfm_run
  have hs15_pc : s15.pc = (caller e) + 64#64 := by rw [s15_eq, pc_advancePC, pc_writeReg64, hfm_pc_eq, BitVec.add_assoc]; rfl
  have hs15_sp : s15.sp = sp1 := by rw [s15_eq]; exact hfm_sp_eq
  have hs15_spAl : s15.spAligned = true := by rw [s15_eq]; exact hfm_spAl_eq
  have hs15_mem : s15.mem = fMix.mem := by rw [s15_eq]; rfl
  -- Store the public byte count, then pass its stack address in x1.
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 :=
    hfetch_caller s15 ⟨16, by decide⟩ i15 (by rw [hs15_mem]; exact hfm_caller_load)
      hs15_pc (by simpa using dec_caller e a.preset ⟨16, by decide⟩)
  obtain ⟨sCount, hsCount_def⟩ : ∃ s, s = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have sCount_eq : sCount = (s15.writeReg64 (.gpr 1#5) 44#64).advancePC := by
    rw [hsCount_def, hprog]; dsimp only [Arm64.Program.evalInst, i15]
    rw [exec_movz_64 _ (.gpr 1#5) 0x2c#16 s15]; rfl
  have hsCount_run : sCount.status = .Running := by rw [sCount_eq]; exact hs15_run
  have hsCount_pc : sCount.pc = caller e + 68#64 := by
    rw [sCount_eq, pc_advancePC, pc_writeReg64, hs15_pc, BitVec.add_assoc]; rfl
  have hsCount_sp : sCount.sp = sp1 := by rw [sCount_eq]; exact hs15_sp
  have hsCount_spAl : sCount.spAligned = true := by rw [sCount_eq]; exact hs15_spAl
  have hsCount_mem : sCount.mem = fMix.mem := by rw [sCount_eq]; exact hs15_mem
  have hsCount_x1 : sCount.readReg64 (.gpr 1#5) = 44#64 := by
    rw [sCount_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hfStoreLength : e.prog.fetchMem sCount.mem sCount.pc = some iStoreLength :=
    hfetch_caller sCount ⟨17, by decide⟩ iStoreLength (by rw [hsCount_mem]; exact hfm_caller_load)
      hsCount_pc (by simpa using dec_caller e a.preset ⟨17, by decide⟩)
  have hcwLength : sCount.mem.canWrite (sCount.sp + 0x40#64) 8 = true := by
    rw [hsCount_mem, hsCount_sp]
    exact (canWrite_of_perm_eq hfm_perm_e _ _).trans (canWrite8_of_canWrite1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (64 + j) (by omega))).2)
  obtain ⟨sLenMem, hsLenMem_def⟩ : ∃ s, s = e.prog.evalInst iStoreLength sCount := ⟨_, rfl⟩
  have sLenMem_eq : sLenMem = (sCount.setMem (fMix.mem.write64 (addr shEpNat) 44#64)).advancePC := by
    rw [hsLenMem_def, hprog]; dsimp only [Arm64.Program.evalInst, iStoreLength]
    rw [exec_str_sp_x64 _ 1#5 0x40#64 sCount hsCount_spAl hcwLength,
      hsCount_sp, hshEp_eq, hsCount_x1, hsCount_mem]
  have hsLenMem_run : sLenMem.status = .Running := by rw [sLenMem_eq]; exact hsCount_run
  have hsLenMem_pc : sLenMem.pc = caller e + 72#64 := by
    rw [sLenMem_eq, pc_advancePC, pc_setMem, hsCount_pc, BitVec.add_assoc]; rfl
  have hsLenMem_sp : sLenMem.sp = sp1 := by rw [sLenMem_eq]; exact hsCount_sp
  have hsLenMem_spAl : sLenMem.spAligned = true := by rw [sLenMem_eq]; exact hsCount_spAl
  have hsLenMem_mem : sLenMem.mem = fMix.mem.write64 (addr shEpNat) 44#64 := by
    rw [sLenMem_eq]; rfl
  have hLenPres : ∀ p, ¬Within shEpNat 8 p → sLenMem.mem.read8 p = fMix.mem.read8 p :=
    fun p hp => by
      rw [hsLenMem_mem]; exact read8_write64_outside _ _ hshEp_fit _ _ hp
  have hLenStack : ∀ p, Within shEpNat 8 p → stack e p := fun p hp => by
    apply hstk_80
    unfold Within at hp ⊢; rw [hsp1_nat]; dsimp only [shEpNat] at hp; omega
  have hLenPerm : ∀ p, sLenMem.mem.perm p = fMix.mem.perm p := fun p => by
    rw [hsLenMem_mem, perm_write64]
  have hLenLazy : ∀ p, fMix.mem.isLazyFree p = false → sLenMem.mem.isLazyFree p = false :=
    fun p hp => by rw [hsLenMem_mem]; exact isLazyFree_write64_false _ _ _ _ hp
  have hLenLoad : ∀ {progB : Arm64.Program},
      (∀ i, i < progB.code.length → image e (progB.base + BitVec.ofNat 64 i)) →
      progB.CodeLoaded fMix.mem → progB.CodeLoaded sLenMem.mem :=
    fun himg_sub hcl => codeLoaded_of_mem_eq hcl
      (fun i hi => hLenPres _ (fun hp => (hstkApart _ (hLenStack _ hp)).1 (himg_sub i hi)))
      hLenPerm hLenLazy
  have hLenCaller := hLenLoad (progB := Arm64.Program.ofWords (caller e)
      (callerLinkedWords e a.preset) [] Arm64.noSyscalls) (fun i hi =>
        callerByte himg0 hplaced (by rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi; exact hi))
      hfm_caller_load
  have hfLengthAddress : e.prog.fetchMem sLenMem.mem sLenMem.pc = some iLengthAddress :=
    hfetch_caller sLenMem ⟨18, by decide⟩ iLengthAddress hLenCaller hsLenMem_pc
      (by simpa using dec_caller e a.preset ⟨18, by decide⟩)
  obtain ⟨s16, hs16_def⟩ : ∃ s, s = e.prog.evalInst iLengthAddress sLenMem := ⟨_, rfl⟩
  have s16_eq : s16 = (sLenMem.writeReg64 (.gpr 1#5) (addr shEpNat)).advancePC := by
    rw [hs16_def, hprog]; dsimp only [Arm64.Program.evalInst, iLengthAddress, i11]
    rw [exec_add_imm _ (.gpr 1#5) .sp 0x40#12 sLenMem,
      show sLenMem.readReg64 .sp = sLenMem.sp from rfl, hsLenMem_sp,
      show (0x40#12 : BitVec 12).zeroExtend 64 = 0x40#64 from rfl, hshEp_eq]
  have hs16_run : s16.status = .Running := by rw [s16_eq]; exact hsLenMem_run
  have hs16_pc : s16.pc = caller e + 76#64 := by
    rw [s16_eq, pc_advancePC, pc_writeReg64, hsLenMem_pc, BitVec.add_assoc]; rfl
  have hs16_sp : s16.sp = sp1 := by rw [s16_eq]; exact hsLenMem_sp
  have hs16_spAl : s16.spAligned = true := by rw [s16_eq]; exact hsLenMem_spAl
  have hs16_mem : s16.mem = sLenMem.mem := by rw [s16_eq]; rfl
  have hs16_reg (r : BitVec 5) (h : r ≠ 1#5) :
      s16.readReg64 (.gpr r) = s15.readReg64 (.gpr r) := by
    rw [s16_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h,
      sLenMem_eq, readReg64_advancePC, readReg64_setMem, sCount_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ h]
  have hs16_x1 : s16.readReg64 (.gpr 1#5) = addr shEpNat := by
    rw [s16_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ _ (by decide) _
  -- Step 16: i16 (ldr x2, [sp, #72])
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 :=
    hfetch_caller s16 ⟨19, by decide⟩ i16 (by rw [hs16_mem]; exact hLenCaller) hs16_pc (by simpa using dec_caller e a.preset ⟨19, by decide⟩)
  have hcr16 : s16.mem.canRead (s16.sp + 0x48#64) 8 = true := by
    rw [hs16_mem, hs16_sp]
    exact canRead_of_perm_mono (fun p => (hLenPerm p).trans (hfm_perm_e p))
      (fun p hp => hLenLazy p (hfm_lazy_e p hp)) _ _ (canRead8_of_canRead1 _ _ fun j hj =>
      (hstkPerm _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (72 + j) (by omega))).1)
  have hs16_outSlot : s16.mem.read64 (addr outSlotNat) = addr a.out := by
    rw [hs16_mem]
    refine read64_of_read8_eq _ s8.mem (addr outSlotNat) (fun j hj => ?_) |>.trans ?_
    · rw [addr_add_nat outSlotNat j (by unfold Fits at houtSlot_fit; omega),
        hLenPres _ (by
          unfold Within
          dsimp only [outSlotNat, shEpNat] at *
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)]
      rw [hfm_out _ (by unfold Within; dsimp only [scratchOutNat, outSlotNat, msgAddr] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        hs14_mem, s11_eq, State.advancePC, State.setMem,
        read8_write64_outside _ _ hmsg4_fit _ _ (by unfold Within; dsimp only [outSlotNat, msgAddr] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        s10_eq, State.advancePC, State.setMem,
        read8_write32_outside _ _ hmsg_fit4 _ _ (by unfold Within; dsimp only [outSlotNat, msgAddr] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
]
    · rw [s8_eq, State.advancePC, State.setMem, read64_write64_self _ outSlotNat houtSlot_fit]
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
  have s17_eq : s17 = (s16.writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    rw [hs17_def, hprog]; dsimp only [Arm64.Program.evalInst, i16]
    rw [exec_ldr_sp_x64 _ 2#5 0x48#64 s16 hs16_spAl hcr16, hs16_sp, houtSlot_eq, hs16_outSlot]
  -- Step 17: i17 (bl shaOff)
  have hs17_run : s17.status = .Running := by rw [s17_eq]; exact hs16_run
  have hs17_pc : s17.pc = (caller e) + 80#64 := by rw [s17_eq, pc_advancePC, pc_writeReg64, hs16_pc, BitVec.add_assoc]; rfl
  have hs17_mem : s17.mem = sLenMem.mem := by rw [s17_eq]; exact hs16_mem
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some (i17 e) :=
    hfetch_caller s17 ⟨20, by decide⟩ (i17 e) (by rw [hs17_mem]; exact hLenCaller) hs17_pc (by simpa using dec_caller e a.preset ⟨20, by decide⟩)
  obtain ⟨sPre, hsPre_def⟩ : ∃ sPre, sPre = e.prog.evalInst (i17 e) s17 := ⟨_, rfl⟩
  have sPre_eq : sPre = (s17.writeReg64 (.gpr 30#5) ((caller e) + 84#64)).setPC ((short e)) := by
    rw [hsPre_def, hprog]; change (s17.writeReg64 (.gpr 30#5) (s17.pc + 4#64)).setPC
      (s17.pc + ((shortImm e).signExtend 64 <<< 2)) = _
    rw [hs17_pc, himg0.shortTarget, BitVec.add_assoc]; rfl
  have hsPre_mem : sPre.mem = sLenMem.mem := by rw [sPre_eq]; exact hs17_mem
  have hsPre_sp : sPre.sp = sp1 := by rw [sPre_eq, s17_eq]; exact hs16_sp
  -- Check seedMsgBytes at sPre.mem
  have hmsg_bytes : bytesAt sPre.mem.read8 (sp0.toNat - 60) 44 = seedMsgBytes m a := by
    change bytesAt sPre.mem.read8 msgAddr 44 = seedMsgBytes m a
    refine seedMsgBytes_eq_of_parts sPre.mem.read8 m a msgAddr hmsg_fit hDomFit hNoOvV ?_ ?_ ?_
    · intro j hj
      rw [hsPre_mem, hLenPres _ (by
        unfold Within
        dsimp only [msgAddr, shEpNat] at *
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
        omega),
        hfm_out _ (by unfold Within; dsimp only [scratchOutNat] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]; omega)]
      rw [hs14_mem, s11_eq, State.advancePC, State.setMem,
        read8_write64_outside _ _ hmsg4_fit _ _ (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]; omega)]
      rw [s10_eq, State.advancePC, State.setMem, read32_write32_byte_eq s8.mem s8.mem a.domain_type msgAddr hDomFit hmsg_fit4 j hj]
      rw [hs8_out _ fun hw => (hstkApart _ (hstk_80 _ hw)).2.1 (Or.inr (Or.inr (by
        unfold Within; unfold Fits at hDomFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))]
    · intro j hj
      rw [hsPre_mem, hLenPres _ (by
        unfold Within
        dsimp only [msgAddr, shEpNat] at *
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
        omega),
        hfm_out _ (by unfold Within; dsimp only [scratchOutNat] at *; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]; omega)]
      rw [hs14_mem, s11_eq, State.advancePC, State.setMem]
      exact read8_write64_u64LE_byte s10.mem (msgAddr + 4) hmsg4_fit (u64At m a.epoch)
        (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch) j hj
    · intro j hj
      rw [hsPre_mem, hLenPres _ (by
        unfold Within
        dsimp only [msgAddr, shEpNat] at *
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
        omega),
        show msgAddr + 12 + j = scratchOutNat + j by rfl]
      rw [hfm_in j hj, hs14_shEp_val]
      have hidx : (u64At m a.epoch + seedLookaheadOffset a.preset) % epochsPerHistoricalVector a.preset <
          epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
      have hmix := mix_bounds a.preset
      dsimp only [shiftedEpoch]
      exact hs14_out _ fun hw => (hstkApart _ (hstk_80 _ hw)).2.1 (Or.inl (by
        unfold Within; unfold Fits at hStateFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  -- Preserved caller stack slots at sPre
  have hj_lt_64 : ∀ j < 8, (BitVec.ofNat 64 j).toNat = j := fun j hj => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hslot0_nat : ∀ j < 8, (sp1 + BitVec.ofNat 64 j).toNat = sp0.toNat - 80 + j := fun j hj => by
    rw [bv_add_toNat (by rw [hsp1_nat, hj_lt_64 j hj]; omega), hsp1_nat, hj_lt_64 j hj]
  have hslot8_nat : ∀ j < 8, (sp1 + 8#64 + BitVec.ofNat 64 j).toNat = sp0.toNat - 72 + j := fun j hj => by
    rw [bv_add_toNat (by rw [hsp1_8, hj_lt_64 j hj]; omega), hsp1_8, hj_lt_64 j hj]
  have hsPre_slot0 : sPre.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [hsPre_mem, ← hs5_slot0]
    refine read64_of_read8_eq _ s5.mem sp1 fun j hj => ?_
    rw [hLenPres _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [shEpNat]; omega),
      hfm_out _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [scratchOutNat, msgAddr]; omega)]
    rw [hs14_mem, s11_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ hmsg4_fit _ _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [msgAddr]; omega)]
    rw [s10_eq, State.advancePC, State.setMem,
      read8_write32_outside _ _ hmsg_fit4 _ _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [msgAddr]; omega)]
    rw [s8_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ houtSlot_fit _ _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [outSlotNat]; omega)]
    rw [s7_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ hshEp_fit _ _ (by unfold Within; rw [hslot0_nat j hj]; dsimp only [shEpNat]; omega)]
  have hsPre_slot8 : sPre.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [hsPre_mem, ← hs5_slot8]
    refine read64_of_read8_eq _ s5.mem (sp1 + 8#64) fun j hj => ?_
    rw [hLenPres _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [shEpNat]; omega),
      hfm_out _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [scratchOutNat, msgAddr]; omega)]
    rw [hs14_mem, s11_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ hmsg4_fit _ _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [msgAddr]; omega)]
    rw [s10_eq, State.advancePC, State.setMem,
      read8_write32_outside _ _ hmsg_fit4 _ _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [msgAddr]; omega)]
    rw [s8_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ houtSlot_fit _ _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [outSlotNat]; omega)]
    rw [s7_eq, State.advancePC, State.setMem,
      read8_write64_outside _ _ hshEp_fit _ _ (by unfold Within; rw [hslot8_nat j hj]; dsimp only [shEpNat]; omega)]
  have hsPre_count : u64At sPre.mem.read8 shEpNat = 44 := by
    have hcount : sPre.mem.read64 (addr shEpNat) = 44#64 :=
      (congrArg (fun mem : Arm64.Memory => mem.read64 (addr shEpNat)) (hsPre_mem.trans hsLenMem_mem)).trans
        (read64_write64_self fMix.mem shEpNat hshEp_fit _)
    calc
      _ = (sPre.mem.read64 (addr shEpNat)).toNat :=
        (read64_toNat_eq_u64At sPre.mem sPre.mem.read8 (fun _ => rfl) shEpNat).symm
      _ = 44 := congrArg BitVec.toNat hcount
  -- Combine DWalk
  let evsMid := [mkEvent i14 fMix, mkEvent i15 s15, mkEvent iStoreLength sCount, mkEvent iLengthAddress sLenMem, mkEvent i16 s16, mkEvent (i17 e) s17]
  let evsPre1 := [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
    mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
    mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
    mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)))),
    mkEvent i5 s5, mkEvent iSubtract sBeforeSub, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9,
    mkEvent i10 s10, mkEvent i11 s11, mkEvent i12 s12, mkEvent (i13 e) s13]
  have hPreMix_wrap : ∀ (evsRest : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 fMix f evsRest →
      DWalk e.prog e.mkEvent 0 e.state f (evsPre1 ++ evsMix ++ evsRest) := by
    intro evsRest f hw
    rw [List.append_assoc]
    have hw' : DWalk e.prog mkEvent 0 fMix f evsRest := by rw [← hmk]; exact hw
    have hbind := dwalk_bind0 hWalkMix hw'
    have hstep13 : DWalk e.prog mkEvent 0 s13 f (mkEvent (i13 e) s13 :: (evsMix ++ evsRest)) :=
      .step hs13_run hf13 (by simp [isReturn]) (by rw [depthAfter_call 0 rfl, ← hs14_def]; exact hbind)
    have hw_5 : DWalk e.prog mkEvent 0 s5 f
        ([mkEvent i5 s5, mkEvent iSubtract sBeforeSub, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9,
          mkEvent i10 s10, mkEvent i11 s11, mkEvent i12 s12] ++ (mkEvent (i13 e) s13 :: (evsMix ++ evsRest))) := by
      refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_
      rw [← hsBeforeSub_def]; refine dwalk_flat_step hsBeforeSub_run hfSub (by decide) (by decide) ?_
      rw [← hs6_def]; refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_
      rw [← hs7_def]; refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_
      rw [← hs8_def]; refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_
      rw [← hs9_def]; refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_
      rw [← hs10_def]; refine dwalk_flat_step hs10_run hf10 (by decide) (by decide) ?_
      rw [← hs11_def]; refine dwalk_flat_step hs11_run hf11 (by decide) (by decide) ?_
      rw [← hs12_def]; exact dwalk_flat_step hs12_run hf12 (by decide) (by decide) (by rw [← hs13_def]; exact hstep13)
    simpa [evsPre1, List.append_assoc, hmk] using hs5_wrap _ f (by rw [hmk]; exact hw_5)
  refine ⟨sPre, evsPre1 ++ evsMix ++ evsMid, fun evsPost f hw => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hw_mid : DWalk e.prog mkEvent 0 fMix f (evsMid ++ evsPost) := by
      rw [hmk] at hw
      refine dwalk_flat_step hfm_run hf14 (by decide) (by decide) ?_
      rw [← hs15_def]; refine dwalk_flat_step hs15_run hf15 (by decide) (by decide) ?_
      rw [← hsCount_def]; refine dwalk_flat_step hsCount_run hfStoreLength (by decide) (by decide) ?_
      rw [← hsLenMem_def]; refine dwalk_flat_step hsLenMem_run hfLengthAddress (by decide) (by decide) ?_
      rw [← hs16_def]; refine dwalk_flat_step hs16_run hf16 (by decide) (by decide) ?_
      have hdc : depthAfter (i17 e) 0 = 1 := by cases a.preset <;> rfl
      have hw_pre : DWalk e.prog mkEvent (depthAfter (i17 e) 0) (e.prog.evalInst (i17 e) s17) f evsPost := by
        rw [hdc, ← hsPre_def]; exact hw
      rw [← hs17_def]; exact .step hs17_run hf17 (by simp [isReturn]) hw_pre
    have hcomb := hPreMix_wrap (evsMid ++ evsPost) f (by rw [hmk]; exact hw_mid)
    simpa [List.append_assoc] using hcomb
  · have init : evsPre1.map Event.pc = [caller e, caller e + 4#64, caller e + 8#64, caller e + 12#64, caller e + 16#64, caller e + 20#64, caller e + 24#64, caller e + 28#64, caller e + 32#64, caller e + 36#64, caller e + 40#64, caller e + 44#64, caller e + 48#64, caller e + 52#64, caller e + 56#64] := by
      change ([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))] ++ [mkEvent i5 s5, mkEvent iSubtract sBeforeSub, mkEvent i6 s6,
        mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9, mkEvent i10 s10, mkEvent i11 s11, mkEvent i12 s12,
        mkEvent (i13 e) s13]).map Event.pc = _
      rw [List.map_append,hPfxPC]
      simp only [List.map_cons,List.map_nil,mkEvent,hs5_pc,hsBeforeSub_pc,hs6_pc,hs7_pc,hs8_pc,hs9_pc,
        hs10_pc,hs11_pc,hs12_pc,hs13_pc]
      rfl
    rw [List.map_append,List.map_append,init,hMixPC]
    simp only [evsMid,beforeHashPCs,List.map_cons,List.map_nil,mkEvent,hfm_pc_eq,hs15_pc,hsCount_pc,
      hsLenMem_pc,hs16_pc,hs17_pc]
  · rw [sPre_eq]; exact hs17_run
  · rw [sPre_eq]; rfl
  · exact hsPre_sp
  · rw [hsPre_mem]
    have hbytes : ∀ i, i < (shortProg e).code.length →
        image e ((shortProg e).base + BitVec.ofNat 64 i) := fun i hi =>
      shortByte himg0 hplaced (by
        change i < (Arm64.Program.ofWords (short e) (shaLinkedWords e)).code.length at hi
        rw [ofWords_code_length, shaLinkedWords_length] at hi; exact hi)
    exact hLenLoad hbytes (hfm_not_stk_load hbytes hcl_sha0)
  · rw [hsPre_mem]
    have hbytes : ∀ i, i < (Crypto.ARM64.Imported.program (crypto e)).code.length →
        image e ((Crypto.ARM64.Imported.program (crypto e)).base + BitVec.ofNat 64 i) := fun i hi =>
      cryptoByte himg0 hplaced (by rwa [Crypto.ARM64.Imported.program_code_length] at hi)
    exact hLenLoad hbytes (hfm_not_stk_load hbytes hcryLoad)
  · rw [hsPre_mem]; exact hLenCaller
  · intro p; rw [hsPre_mem]; exact (hLenPerm p).trans (hfm_perm_e p)
  · intro p hp; rw [hsPre_mem]; exact hLenLazy p (hfm_lazy_e p hp)
  · intro p hp; rw [hsPre_mem, hLenPres _ (fun h => hp (by
      unfold Within at h ⊢; rw [hsp1_nat]; dsimp only [shEpNat] at h; omega))]
    exact hfm_outside_80 p hp
  · exact hsPre_slot0
  · exact hsPre_slot8
  · exact hmsg_bytes
  · exact hsPre_count
  · intro k hk
    have hnon : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 9#5 →
        r ≠ 10#5 → r ≠ 16#5 → r ≠ 17#5 → r ≠ 29#5 → r ≠ 30#5 → r ≠ 31#5 →
        sPre.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      intro r hr0 hr1 hr2 hr3 hr4 hr9 hr10 hr16 hr17 hr29 hr30 hr31
      rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ hr30, s17_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hr2, hs16_reg _ hr1, s15_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hr0, hfm_regs r hr0 hr3 hr4 hr16 hr17 hr31,
        s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ hr30, s13_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hr2, s12_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hr1, s11_eq, readReg64_advancePC, readReg64_setMem,
        s10_eq, readReg64_advancePC, readReg64_setMem, s9_eq, readReg64_advancePC]
      dsimp only [State.writeReg32]
      rw [writeReg64_readReg64_diff _ _ _ _ hr10, s8_eq, readReg64_advancePC, readReg64_setMem,
        s7_eq, readReg64_advancePC, readReg64_setMem, s6_eq, readReg64_advancePC, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hr10]
      exact hs5_other r hr9 hr10 hr29 hr31
    rcases hk with hk8 | rfl
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [argReg, ↓reduceIte]
        rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_reg _ (by decide), s15_eq, readReg64_advancePC]
        exact writeReg64_readReg64_same _ 0#5 (by decide) _
      · simp only [argReg, ↓reduceIte]
        rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide)]
        exact hs16_x1
      · simp only [argReg, ↓reduceIte]
        rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC]
        exact writeReg64_readReg64_same _ 2#5 (by decide) _
      · simp only [argReg, ↓reduceIte]
        rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_reg _ (by decide), s15_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hfm_x3, hs14_shEp_val]
        rfl
      · simp only [argReg, ↓reduceIte]
        rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_reg _ (by decide), s15_eq, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hfm_x4, hs14_shEp_val]
        rfl
      · simp only [argReg, ↓reduceIte]
        exact hnon 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [argReg, ↓reduceIte]
        exact hnon 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [argReg, ↓reduceIte]
        exact hnon 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · simp only [argReg]; rw [sPre_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  · intro k hk1 hk2
    rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
    · rw [show argReg 29 = .gpr 29#5 from rfl]; simp only [↓reduceIte]
      rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_reg _ (by decide), s15_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), hfm_regs 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s13_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), s12_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ (by decide), s11_eq, readReg64_advancePC, readReg64_setMem,
        s10_eq, readReg64_advancePC, readReg64_setMem, s9_eq, readReg64_advancePC]
      dsimp only [State.writeReg32]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s8_eq, readReg64_advancePC, readReg64_setMem,
        s7_eq, readReg64_advancePC, readReg64_setMem, s6_eq, readReg64_advancePC, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact hs5_x29
    · have hk_ne : ∀ m : Nat, (m < 19 ∨ m = 29 ∨ m = 30 ∨ m = 31) → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
        intro m hm heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [ite_eq_right (fun h => absurd h (by omega))]
      have h0 := hk_ne 0 (Or.inl (by decide)); have h1 := hk_ne 1 (Or.inl (by decide))
      have h2 := hk_ne 2 (Or.inl (by decide)); have h3 := hk_ne 3 (Or.inl (by decide))
      have h4 := hk_ne 4 (Or.inl (by decide)); have h9 := hk_ne 9 (Or.inl (by decide))
      have h10 := hk_ne 10 (Or.inl (by decide)); have h16 := hk_ne 16 (Or.inl (by decide))
      have h17 := hk_ne 17 (Or.inl (by decide)); have h29 := hk_ne 29 (Or.inr (Or.inl rfl))
      have h30 := hk_ne 30 (Or.inr (Or.inr (Or.inl rfl))); have h31 := hk_ne 31 (Or.inr (Or.inr (Or.inr rfl)))
      change sPre.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ h30, s17_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ h2, hs16_reg _ h1, s15_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ h0, hfm_regs _ h0 h3 h4 h16 h17 h31,
        s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ h30, s13_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ h2, s12_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ h1, s11_eq, readReg64_advancePC, readReg64_setMem,
        s10_eq, readReg64_advancePC, readReg64_setMem, s9_eq, readReg64_advancePC]
      dsimp only [State.writeReg32]
      rw [writeReg64_readReg64_diff _ _ _ _ h10, s8_eq, readReg64_advancePC, readReg64_setMem,
        s7_eq, readReg64_advancePC, readReg64_setMem, s6_eq, readReg64_advancePC, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ h10]
      exact hs5_other _ h9 h10 h29 h31
  · rw [sPre_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s17_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_reg _ (by decide), s15_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide),
      hfm_regs 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      s14_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide), s13_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), s12_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), s11_eq, readReg64_advancePC, readReg64_setMem,
      s10_eq, readReg64_advancePC, readReg64_setMem, s9_eq, readReg64_advancePC]
    dsimp only [State.writeReg32]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), s8_eq, readReg64_advancePC, readReg64_setMem,
      s7_eq, readReg64_advancePC, readReg64_setMem, s6_eq, readReg64_advancePC, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hs5_other 18#5 (by decide) (by decide) (by decide) (by decide)
  · simp [evsPre1, evsMid, hLenMix]; cases a.preset <;> decide
  · have hcalls_app : ∀ l1 l2 : List Event, Contract.calls e (l1 ++ l2) = Contract.calls e l1 ++ Contract.calls e l2 := by
      intro l1 l2; unfold Contract.calls; exact List.filterMap_append
    have hcalls_pre1 : Contract.calls e evsPre1 = ["lantern_get_randao_mix"] := by
      have ht13 : s13.pc + ((mixImm e).signExtend 64 <<< 2) = mix e := by
        rw [hs13_pc, himg0.mixTarget]
      simp [Contract.calls, evsPre1, mkEvent, i0, i1, i2, i3, i4, i5, iSubtract, i6, i7, i8, i9, i10, i11, i12, i13,
        ht13, hcnMix]
    have hcalls_mix : Contract.calls e evsMix = [] := by
      unfold Contract.calls
      rw [List.filterMap_eq_nil_iff]
      intro ev hev
      simp [(hfm_evs ev hev).2]
    have hcalls_mid : Contract.calls e evsMid = ["lantern_sha256_short"] := by
      have ht17 : s17.pc + ((shortImm e).signExtend 64 <<< 2) = short e := by
        rw [hs17_pc, himg0.shortTarget]
      simp [Contract.calls, evsMid, mkEvent, i14, i15, iStoreLength, iLengthAddress, i11, i16, i17, ht17, hcnSha]
    rw [hcalls_app, hcalls_app, hcalls_pre1, hcalls_mix, hcalls_mid]
    rfl
  · intro ev hev
    have h80 : (e.state.sp - sp1).toNat = 80 := by
      have : e.state.sp - sp1 = 80#64 := by dsimp only [sp1, sp0]; bv_omega
      rw [this]; rfl
    simp only [List.mem_append] at hev
    rcases hev with (hev1 | hevM) | hevMid
    · simp only [evsPre1, List.mem_cons, List.not_mem_nil, or_false] at hev1
      rcases hev1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs5_low _ (by simp)
      · exact hs5_low _ (by simp)
      · exact hs5_low _ (by simp)
      · exact hs5_low _ (by simp)
      · exact hs5_low _ (by simp)
      · change (e.state.sp - s5.sp).toNat ≤ 80; rw [hs5_sp, h80]
      · change (e.state.sp - sBeforeSub.sp).toNat ≤ 80; rw [sBeforeSub_eq]; change (e.state.sp - s5.sp).toNat ≤ 80; rw [hs5_sp, h80]
      · change (e.state.sp - s6.sp).toNat ≤ 80; rw [hs6_sp, h80]
      · change (e.state.sp - s7.sp).toNat ≤ 80; rw [hs7_sp, h80]
      · change (e.state.sp - s8.sp).toNat ≤ 80; rw [hs8_sp, h80]
      · change (e.state.sp - s9.sp).toNat ≤ 80; rw [hs9_sp, h80]
      · change (e.state.sp - s10.sp).toNat ≤ 80; rw [hs10_sp, h80]
      · change (e.state.sp - s11.sp).toNat ≤ 80; rw [hs11_sp, h80]
      · change (e.state.sp - s12.sp).toNat ≤ 80; rw [hs12_sp, h80]
      · change (e.state.sp - s13.sp).toNat ≤ 80; rw [hs13_sp, h80]
    · rw [(hfm_evs ev hevM).1, hs14_sp, h80]
    · simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hevMid
      rcases hevMid with rfl | rfl | rfl | rfl | rfl | rfl
      · change (e.state.sp - fMix.sp).toNat ≤ 80; rw [hfm_sp_eq, h80]
      · change (e.state.sp - s15.sp).toNat ≤ 80; rw [hs15_sp, h80]
      · change (e.state.sp - sCount.sp).toNat ≤ 80; rw [hsCount_sp, h80]
      · change (e.state.sp - sLenMem.sp).toNat ≤ 80; rw [hsLenMem_sp, h80]
      · change (e.state.sp - s16.sp).toNat ≤ 80; rw [hs16_sp, h80]
      · change (e.state.sp - s17.sp).toNat ≤ 80; rw [s17_eq]; change (e.state.sp - s16.sp).toNat ≤ 80; rw [hs16_sp, h80]
  · have hdb_app : ∀ (b : Bool) (l1 l2 : List Event),
        Contract.dataBytes e b (l1 ++ l2) = Contract.dataBytes e b l1 ++ Contract.dataBytes e b l2 := by
      intro b l1 l2; unfold Contract.dataBytes; simp [List.flatMap_append, List.filter_append]
    have hrd_pre1 : Contract.dataBytes e false evsPre1 =
        (((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         ((List.range 4).map fun j => addr a.domain_type + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      dsimp only [Contract.dataBytes, evsPre1]
      rw [show [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
          mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
          mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
          mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)))),
          mkEvent i5 s5, mkEvent iSubtract sBeforeSub, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9,
          mkEvent i10 s10, mkEvent i11 s11, mkEvent i12 s12, mkEvent (i13 e) s13] =
        [mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
          mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
          mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
          mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))] ++
        [mkEvent i5 s5, mkEvent iSubtract sBeforeSub, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9,
          mkEvent i10 s10, mkEvent i11 s11, mkEvent i12 s12, mkEvent (i13 e) s13] from rfl]
      simp only [List.flatMap_append, List.filter_append, hs5_rd]
      simp [mkEvent, dataAccesses, evalAddrMode, i5, iSubtract, i6, i7, i8, i9, i10, i11, i12,
        hs8_x2, MemWidth.bytes, DataAccess.addresses]
    have hrd_mix : Contract.dataBytes e false evsMix =
        (((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
          ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + 8#64 + BitVec.ofNat 64 j) ++
          ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
          ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + 8#64 + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      dsimp only [Contract.dataBytes]
      rw [hfm_rd, hs14_shEp_val]
      dsimp only [shiftedEpoch]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
        List.filter_append]
      have hshEp_nil : ((List.range 8).map fun j => addr shEpNat + BitVec.ofNat 64 j).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
        filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
          unfold Within; rw [addr_add_nat shEpNat j (by unfold Fits at hshEp_fit; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hshEp_fit; omega)]
          dsimp only [shEpNat]; rw [hsp1_nat]; omega)
      rw [hshEp_nil, List.nil_append]
      simp only [List.append_assoc]
    have hrd_mid : Contract.dataBytes e false evsMid = [] := by
      dsimp only [Contract.dataBytes, evsMid]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        mkEvent, dataAccesses, evalAddrMode, i14, i15, iStoreLength, iLengthAddress, i11, i16,
        MemWidth.bytes, List.nil_append]
      rw [show s16.readReg64 Reg.sp = sp1 from hs16_sp, houtSlot_eq]
      exact filter_stack_range_eq_nil e _ 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat outSlotNat j (by unfold Fits at houtSlot_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtSlot_fit; omega)]
        dsimp only [outSlotNat]; rw [hsp1_nat]; omega)
    rw [hdb_app, hdb_app, hrd_pre1, hrd_mix, hrd_mid, List.append_nil]
    simp only [List.filter_append, List.append_assoc]
  · have hdb_app : ∀ (b : Bool) (l1 l2 : List Event),
        Contract.dataBytes e b (l1 ++ l2) = Contract.dataBytes e b l1 ++ Contract.dataBytes e b l2 := by
      intro b l1 l2; unfold Contract.dataBytes; simp [List.flatMap_append, List.filter_append]
    have hwr_pre1 : Contract.dataBytes e true evsPre1 = [] := by
      have h5 : (((([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
            mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
            mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
            mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))]).flatMap
          Event.accesses).filter (fun a => a.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
        rw [hs5_wr]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append]
        have hsp0_nil := filter_stack_range_eq_nil e sp1 8 fun j hj => hstk_in j (by omega)
        have hsp8_nil := filter_stack_range_eq_nil e (sp1 + 8#64) 8 fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega)
        rw [hsp0_nil, hsp8_nil, List.nil_append]
      have h_shEp_nil := filter_stack_range_eq_nil e (addr shEpNat) 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat shEpNat j (by unfold Fits at hshEp_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hshEp_fit; omega)]
        dsimp only [shEpNat]; rw [hsp1_nat]; omega)
      have h_out_nil := filter_stack_range_eq_nil e (addr outSlotNat) 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat outSlotNat j (by unfold Fits at houtSlot_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtSlot_fit; omega)]
        dsimp only [outSlotNat]; rw [hsp1_nat]; omega)
      have h_msg_nil := filter_stack_range_eq_nil e (addr msgAddr) 4 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat msgAddr j (by unfold Fits at hmsg_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
        dsimp only [msgAddr]; rw [hsp1_nat]; omega)
      have h_msg4_nil := filter_stack_range_eq_nil e (addr (msgAddr + 4)) 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat (msgAddr + 4) j (by unfold Fits at hmsg_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
        dsimp only [msgAddr]; rw [hsp1_nat]; omega)
      have h_i5 : Contract.dataBytes e true [mkEvent i5 s5, mkEvent iSubtract sBeforeSub] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, i5, iSubtract]
      have h_i6 : Contract.dataBytes e true [mkEvent i6 s6] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, evalAddrMode, i6, MemWidth.bytes, DataAccess.addresses]
        rw [hs6_sp, hshEp_eq]; intro j hj hns
        exact False.elim (hns (hstk_80 _ (by
          unfold Within; rw [addr_add_nat shEpNat j (by unfold Fits at hshEp_fit; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hshEp_fit; omega)]
          dsimp only [shEpNat]; rw [hsp1_nat]; omega)))
      have h_i7 : Contract.dataBytes e true [mkEvent i7 s7] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, evalAddrMode, i7, MemWidth.bytes, DataAccess.addresses]
        rw [hs7_sp, houtSlot_eq]; intro j hj hns
        exact False.elim (hns (hstk_80 _ (by
          unfold Within; rw [addr_add_nat outSlotNat j (by unfold Fits at houtSlot_fit; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtSlot_fit; omega)]
          dsimp only [outSlotNat]; rw [hsp1_nat]; omega)))
      have h_i8 : Contract.dataBytes e true [mkEvent i8 s8] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, i8]
      have h_i9 : Contract.dataBytes e true [mkEvent i9 s9] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, evalAddrMode, i9, MemWidth.bytes, DataAccess.addresses]
        rw [hs9_sp, hmsg_eq]; intro j hj hns
        exact False.elim (hns (hstk_80 _ (by
          unfold Within; rw [addr_add_nat msgAddr j (by unfold Fits at hmsg_fit; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg_fit; omega)]
          dsimp only [msgAddr]; rw [hsp1_nat]; omega)))
      have h_i10 : Contract.dataBytes e true [mkEvent i10 s10] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, evalAddrMode, i10, MemWidth.bytes, DataAccess.addresses]
        rw [hs10_sp, hmsg4_eq]; intro j hj hns
        exact False.elim (hns (hstk_80 _ (by
          unfold Within; rw [addr_add_nat (msgAddr + 4) j (by unfold Fits at hmsg4_fit; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hmsg4_fit; omega)]
          dsimp only [msgAddr]; rw [hsp1_nat]; omega)))
      have h_i11_13 : Contract.dataBytes e true [mkEvent i11 s11, mkEvent i12 s12, mkEvent (i13 e) s13] = [] := by
        simp [Contract.dataBytes, mkEvent, dataAccesses, i11, i12]
      change Contract.dataBytes e true
        ([mkEvent i0 e.state, mkEvent i1 (e.prog.evalInst i0 e.state),
          mkEvent i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state)),
          mkEvent (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))),
          mkEvent i4 (e.prog.evalInst (i3 a.preset) (e.prog.evalInst i2 (e.prog.evalInst i1 (e.prog.evalInst i0 e.state))))] ++
         [mkEvent i5 s5, mkEvent iSubtract sBeforeSub] ++ [mkEvent i6 s6] ++ [mkEvent i7 s7] ++ [mkEvent i8 s8] ++
         [mkEvent i9 s9] ++ [mkEvent i10 s10] ++ [mkEvent i11 s11, mkEvent i12 s12, mkEvent (i13 e) s13]) = []
      rw [hdb_app, hdb_app, hdb_app, hdb_app, hdb_app, hdb_app, hdb_app,
        h_i5, h_i6, h_i7, h_i8, h_i9, h_i10, h_i11_13]
      simp only [List.append_nil]; exact h5
    have hwr_mix : Contract.dataBytes e true evsMix = [] := by
      dsimp only [Contract.dataBytes]
      rw [hfm_wr]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append]
      have h0 := filter_stack_range_eq_nil e (addr scratchOutNat) 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat scratchOutNat j (by unfold Fits at hscr_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hscr_fit; omega)]
        dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega)
      have h8 := filter_stack_range_eq_nil e (addr scratchOutNat + 8#64) 8 fun j hj => hstk_80 _ (by
        rw [addr_add_nat scratchOutNat 8 (by unfold Fits at hscr_fit; omega),
          addr_add_nat (scratchOutNat + 8) j (by unfold Fits at hscr_fit; omega)]
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hscr_fit; omega)]
        dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega)
      have h16 := filter_stack_range_eq_nil e (addr (scratchOutNat + 16)) 8 fun j hj => hstk_80 _ (by
        unfold Within; rw [addr_add_nat (scratchOutNat + 16) j (by unfold Fits at hscr_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hscr_fit; omega)]
        dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega)
      have h24 := filter_stack_range_eq_nil e (addr (scratchOutNat + 16) + 8#64) 8 fun j hj => hstk_80 _ (by
        rw [addr_add_nat (scratchOutNat + 16) 8 (by unfold Fits at hscr_fit; omega),
          addr_add_nat (scratchOutNat + 16 + 8) j (by unfold Fits at hscr_fit; omega)]
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hscr_fit; omega)]
        dsimp only [scratchOutNat, msgAddr]; rw [hsp1_nat]; omega)
      rw [h0, h8, h16, h24]; rfl
    have hwr_mid : Contract.dataBytes e true evsMid = [] := by
      have hlen_stack := filter_stack_range_eq_nil e (addr shEpNat) 8 fun j hj => hLenStack _ (by
        unfold Within; rw [addr_add_nat shEpNat j (by unfold Fits at hshEp_fit; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hshEp_fit; omega)]
        omega)
      simp only [Contract.dataBytes, evsMid, mkEvent, dataAccesses, i14, i15, iStoreLength,
        iLengthAddress, i11, i16, List.flatMap_cons, List.flatMap_nil, List.filter_append,
        List.filter_nil, List.append_nil, List.nil_append, List.filter_cons,
        evalAddrMode, MemWidth.bytes, beq_self_eq_true,
        ↓reduceIte]
      rw [show sCount.readReg64 .sp = sp1 from hsCount_sp, hshEp_eq]
      exact hlen_stack
    rw [hdb_app, hdb_app, hwr_pre1, hwr_mix, hwr_mid]
    rfl

private theorem eval_ok_full (e : SeedEnv) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hNoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ∃ (evs : List Event) (f : Arm64.State)
      (sPre fSha : Arm64.State) (evsSha : List Event),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      Lantern.ARM64.lantern_sha256_short.machine.admissible (mkShaEnv e sPre) sPre.mem.read8 ⟨e.state.sp.toNat - 60, e.state.sp.toNat - 16, a.out⟩ ∧
      shaShortSpec.entry sPre.mem.read8 ⟨e.state.sp.toNat - 60, e.state.sp.toNat - 16, a.out⟩ ∧
      DWalk (mkShaEnv e sPre).prog (mkShaEnv e sPre).mkEvent 0 sPre fSha evsSha ∧
      sPre.pc = (short e) ∧
      sPre.sp = e.state.sp - 80#64 ∧
      u64At sPre.mem.read8 (e.state.sp.toNat - 16) = 44 ∧
      (∀ k, (k < 8 ∨ k = 30) →
        sPre.readReg64 (argReg k) =
          if k = 0 then BitVec.ofNat 64 (e.state.sp.toNat - 60)
          else if k = 1 then addr (e.state.sp.toNat - 16)
          else if k = 2 then addr a.out
          else if k = 3 then BitVec.ofNat 64 (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)
          else if k = 4 then addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset))
          else if k = 5 then e.state.readReg64 (.gpr 5#5)
          else if k = 6 then e.state.readReg64 (.gpr 6#5)
          else if k = 7 then e.state.readReg64 (.gpr 7#5)
          else (caller e) + 84#64) ∧
      bytesAt sPre.mem.read8 (e.state.sp.toNat - 60) 44 = seedMsgBytes m a ∧
      evs.map Event.pc = beforeHashPCs e a.preset ++ (evsSha.map Event.pc ++ [caller e + 84#64, caller e + 88#64]) ∧
      (project e f evs).reads =
        (((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         ((List.range 4).map fun j => addr a.domain_type + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + 8#64 + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
           32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + 8#64 + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ++
        (project (mkShaEnv e sPre) fSha evsSha).reads.filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (project (mkShaEnv e sPre) fSha evsSha).writes.filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls =
        "lantern_get_randao_mix" :: "lantern_sha256_short" :: (project (mkShaEnv e sPre) fSha evsSha).calls ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (match a.preset with | .mainnet => 35 | .minimal => 34) +
        (project (mkShaEnv e sPre) fSha evsSha).steps := by
  have himg0 := himg
  have hent0 := hent
  rcases himg with ⟨_, _, _, _, _, hmk, hprog, _, hcnSha, hcnCry, _, _, _, _⟩
  change e.mkEvent = mkEvent at hmk
  rcases hent with ⟨hStateAlign, hFullStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
    hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hStateLength⟩
  have hStateFit : Fits a.state (beaconStateMinBytes a.preset) := by
    unfold Fits at hFullStateFit ⊢; omega
  have hNoOvV : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := hNoOv
  have hShiftedNoOv : u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 := by
    have hle : seedLookaheadOffset a.preset ≤ epochsPerHistoricalVector a.preset := by
      cases a.preset <;> decide
    omega
  have hsb : e.stackBytes = 640 := hadm.stackBytes
  have hroom : 640 ≤ e.state.sp.toNat := hadm.stackRoom
  have hplaced := hadm.placed
  have hstkApart := hadm.stackApart
  have hdatApart := hadm.dataApart
  have hstkPerm := hadm.stackPerm
  have hwrtPerm := hadm.writePerm
  let sp0 := e.state.sp
  have hsp0_room : 640 ≤ sp0.toNat := hroom
  have hsp0_al : sp0.toNat % 16 = 0 := hadm.spAligned
  let sp1 := sp0 - 80#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := by
    have h80 : (80#64 : BitVec 64).toNat = 80 := rfl
    have hle : (80#64 : BitVec 64).toNat ≤ sp0.toNat := by dsimp only [sp0]; rw [h80]; omega
    exact (bv_sub_toNat hle).trans (by rw [h80])
  have hsp1_aligned : (sp1 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp1.toNat &&& 15) = 0
    have hsp0_al' : sp0.toNat % 16 = 0 := hsp0_al
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsp1_nat]; omega
  have hstk_80 : ∀ p, Within sp1.toNat 80 p → stack e p := by
    intro p ⟨hp1, hp2⟩; unfold stack; rw [hsb]
    change sp0.toNat - 640 ≤ p.toNat ∧ p.toNat < sp0.toNat; rw [hsp1_nat] at hp1 hp2; omega
  have hstk_in : ∀ off < 80, stack e (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hstk_80 _ (by
      unfold Within
      rw [bv_add_toNat (by rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  obtain ⟨sPre, preEvs, hpre_wrap, hPrePC, hsPre_run, hsPre_pc, hsPre_sp, hsPre_shaLoad, hsPre_cryLoad,
      hsPre_callerLoad, hsPre_perm, hsPre_lazy, hsPre_out80, hsPre_slot0, hsPre_slot8,
      hsPre_msg, hsPre_count, hsPre_regs, hsPre_nv, hsPre_x18, hsPre_len, hsPre_calls, hsPre_low,
      hsPre_rd, hsPre_wr⟩ :=
    eval_ok_pre_sha e m a hent0 himg0 hadm hNoOv
  let eSha := mkShaEnv e sPre
  let shaArgs : Lantern.Reference.Sha256Short.Args := ⟨sp0.toNat - 60, sp0.toNat - 16, a.out⟩
  have hCount : shaArgs.byteCount sPre.mem.read8 = 44 := hsPre_count
  have hFrame (offset size : Nat) (ho : offset + size ≤ 80) (p : BitVec 64)
      (hp : Within (sp0.toNat - 80 + offset) size p) : stack e p := by
    apply hstk_80
    unfold Within at hp ⊢
    rw [hsp1_nat]
    omega
  have hMsgFrame (p : BitVec 64) (hp : Within (sp0.toNat - 60) 44 p) : stack e p :=
    hFrame 20 44 (by decide) p (by convert hp using 1; omega)
  have hLenFrame (p : BitVec 64) (hp : Within (sp0.toNat - 16) 8 p) : stack e p :=
    hFrame 64 8 (by decide) p (by convert hp using 1; omega)
  have hShaReadable (p : BitVec 64) (hp : shaShortSpec.readable sPre.mem.read8 shaArgs p) :
      stack e p := by
    change Within (sp0.toNat - 60) (shaArgs.byteCount sPre.mem.read8) p ∨
      Within (sp0.toNat - 16) 8 p at hp
    rw [hCount] at hp
    exact hp.elim (hMsgFrame p) (hLenFrame p)
  have hShaEnt : shaShortSpec.entry sPre.mem.read8 shaArgs := by
    change Sha256Short.entry sPre.mem.read8 shaArgs
    have hstackOut (q n : Nat) (hn : 0 < n) (hq : Fits q n)
        (hInside : ∀ p, Within q n p → stack e p) : Apart q n a.out 32 := by
      unfold Apart
      by_contra hnot
      have hmid_lt : max q a.out < 2 ^ 64 := by unfold Fits at hOutFit hq; omega
      let p := addr (max q a.out)
      have hp_nat : p.toNat = max q a.out := by
        dsimp only [p, addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmid_lt]
      have hstk_p := hInside p (by unfold Within; rw [hp_nat]; omega)
      have hwrt_p : spec.writable m a p := by
        change Within a.out 32 p; unfold Within; rw [hp_nat]; omega
      exact (hstkApart p hstk_p).2.2 hwrt_p
    refine ⟨?_, ?_, ?_, hOutAlign, hOutFit, ?_, ?_, ?_, ?_⟩
    · dsimp only [shaArgs]; have := sp0.isLt; omega
    · rw [hCount]; decide
    · rw [hCount]; change Fits (sp0.toNat - 60) 44; unfold Fits; have := sp0.isLt; omega
    · rw [hCount]
      exact hstackOut (sp0.toNat - 60) 44 (by decide) (by unfold Fits; have := sp0.isLt; omega) hMsgFrame
    · change (sp0.toNat - 16) % 8 = 0; omega
    · change Fits (sp0.toNat - 16) 8; unfold Fits; have := sp0.isLt; omega
    · exact hstackOut (sp0.toNat - 16) 8 (by decide) (by unfold Fits; have := sp0.isLt; omega) hLenFrame
  have heSha_stk_sub : ∀ p, stack eSha p → stack e p := by
    intro p ⟨hp1, hp2⟩
    unfold stack; dsimp only [eSha, mkShaEnv] at hp1 hp2
    rw [hsPre_sp, hsp1_nat] at hp1 hp2
    rw [hsb]; change sp0.toNat - 640 ≤ p.toNat ∧ p.toNat < sp0.toNat
    omega
  have hshortNat := shortBaseNat himg0 hplaced
  have heSha_img_sub : ∀ p, image eSha p → image e p := by
    intro p ⟨hp1, hp2⟩
    unfold image Within
    dsimp only [eSha, mkShaEnv] at hp1 hp2
    rw [hshortNat] at hp1 hp2
    have := himg0.shortBeforeSeed
    have := himg0.seedBeforeCrypto
    omega
  have hShaStackDisjoint (p : BitVec 64) (hp : stack eSha p)
      (hr : shaShortSpec.readable sPre.mem.read8 shaArgs p) : False := by
    change Within (sp0.toNat - 60) (shaArgs.byteCount sPre.mem.read8) p ∨ Within (sp0.toNat - 16) 8 p at hr
    rw [hCount] at hr
    unfold stack at hp
    dsimp only [eSha, mkShaEnv] at hp
    rw [hsPre_sp, hsp1_nat] at hp
    rcases hr with hr | hr <;> unfold Within at hr <;> omega
  have hShaAdm : Lantern.ARM64.lantern_sha256_short.machine.admissible eSha sPre.mem.read8 shaArgs := by
    refine ⟨himg0.toShort hsPre_cryLoad, ?_⟩
    · refine
        { loaded := hsPre_shaLoad
          placed := by
            change (short e).toNat + (e.textBytes - e.shortOffset) ≤ 2^64
            rw [hshortNat]
            have := himg0.shortBeforeSeed
            have := himg0.seedBeforeCrypto
            omega
          running := hsPre_run
          pc := by
            change sPre.pc = short e + 0#64
            simpa using hsPre_pc
          memory := fun _ => rfl
          argCount := by simp [shaArgs, Sha256Short.argsList]
          argRegs := fun i hi => by
            match i with
            | 0 => simpa [eSha, mkShaEnv, shaArgs, Sha256Short.argsList, sp0] using hsPre_regs 0 (Or.inl (by decide))
            | 1 => simpa [eSha, mkShaEnv, shaArgs, Sha256Short.argsList] using hsPre_regs 1 (Or.inl (by decide))
            | 2 => simpa [eSha, mkShaEnv, shaArgs, Sha256Short.argsList, addr] using hsPre_regs 2 (Or.inl (by decide))
            | _ + 3 => change _ < 3 at hi; omega
          argFit := fun v hv => by
            simp only [shaArgs, Sha256Short.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · have := sp0.isLt; omega
            · have := sp0.isLt; omega
            · unfold Fits at hOutFit; omega
          spAligned := by
            dsimp only [eSha, mkShaEnv]; rw [hsPre_sp, hsp1_nat]
            have := hadm.spAligned; omega
          stackBytes := rfl
          stackRoom := by
            dsimp only [eSha, mkShaEnv]
            rw [hsPre_sp, hsp1_nat]
            change 560 ≤ sp0.toNat - 80
            omega
          stackApart := fun p hp => by
            have hstk_p := heSha_stk_sub p hp
            refine ⟨fun hc => (hstkApart p hstk_p).1 (heSha_img_sub p hc), ?_, ?_⟩
            · exact hShaStackDisjoint p hp
            · exact (hstkApart p hstk_p).2.2
          dataApart := fun p hw hc => hdatApart p hw (heSha_img_sub p hc)
          stackPerm := fun p hp => by
            have hstk_p := heSha_stk_sub p hp
            exact ⟨canRead_of_perm_mono hsPre_perm hsPre_lazy p 1 (hstkPerm p hstk_p).1,
              (canWrite_of_perm_eq hsPre_perm p 1).trans (hstkPerm p hstk_p).2⟩
          readPerm := fun p hp => by
            exact canRead_of_perm_mono hsPre_perm hsPre_lazy p 1 (hstkPerm p (hShaReadable p hp)).1
          writePerm := fun p hp => by
            exact ⟨canRead_of_perm_mono hsPre_perm hsPre_lazy p 1 (hwrtPerm p hp).1,
              (canWrite_of_perm_eq hsPre_perm p 1).trans (hwrtPerm p hp).2⟩ }
  obtain ⟨⟨fSha, runSha, evsSha, hwSha, rfl⟩, hAllSha⟩ :=
    Lantern.ARM64.lantern_sha256_short.equal eSha sPre.mem.read8 shaArgs hShaEnt hShaAdm
  obtain ⟨hGuarSha, hRetSha⟩ := hAllSha fSha (project eSha fSha evsSha) ⟨evsSha, hwSha, rfl⟩
  change Arm64.State at fSha
  have hwSha_lifted : DWalk e.prog e.mkEvent 0 sPre fSha evsSha := by
    rw [hprog, hmk]
    have hwSha' : DWalk eSha.prog mkEvent 0 eSha.state fSha evsSha := by
      rwa [show mkEvent = Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent from rfl]
    exact dwalk_ofWords_lift (b1 := (short e)) (w1 := (shaLinkedWords e)) hwSha'
  obtain ⟨hfsha_perm_pre, hfsha_lazy_pre⟩ := dwalk_noSyscalls_perm_lazy hwSha
  have hfsha_perm : ∀ p, fSha.mem.perm p = e.state.mem.perm p := fun p => (hfsha_perm_pre p).trans (hsPre_perm p)
  have hfsha_lazy : ∀ p, e.state.mem.isLazyFree p = false → fSha.mem.isLazyFree p = false := fun p hp =>
    hfsha_lazy_pre p (hsPre_lazy p hp)
  have hfsha_run : fSha.status = .Running := hwSha.alive
  have hfsha_pc : fSha.pc = (caller e) + 84#64 := by
    have hpc := hRetSha.1
    dsimp only [Contract.ret, eSha, mkShaEnv] at hpc
    rw [hpc]
    simpa using hsPre_regs 30 (Or.inr rfl)
  have hfsha_sp : fSha.sp = sp1 := by simpa [eSha, mkShaEnv, hsPre_sp] using hRetSha.2.1
  have hfsha_spAl : fSha.spAligned = true := by
    unfold State.spAligned; rw [hfsha_sp]; exact hsp1_aligned
  have hfsha_mem_out_sha : ∀ p, ¬Within a.out 32 p → ¬stack eSha p → fSha.mem.read8 p = sPre.mem.read8 p :=
    fun p hnw hns => hGuarSha.unchanged p hnw (fun h => h) hns
  have hfsha_mem_out_80 : ∀ p, ¬Within a.out 32 p → ¬stack e p → fSha.mem.read8 p = m p := by
    intro p hnw hns
    have hns_sha : ¬stack eSha p := mt (heSha_stk_sub p) hns
    have hnw80 : ¬Within sp1.toNat 80 p := fun h => hns (hstk_80 p h)
    exact (hfsha_mem_out_sha p hnw hns_sha).trans (hsPre_out80 p hnw80)
  have hfsha_caller_load : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded fSha.mem := by
    have hcl_caller0 : (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset)
        [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
      rw [← hprog]; exact hadm.loaded
    refine codeLoaded_of_mem_eq hcl_caller0 (fun i hi => ?_) hfsha_perm hfsha_lazy
    rw [ofWords_noSyscalls_code_length, callerLinkedWords_length] at hi
    have himg_i := callerByte himg0 hplaced hi
    have hnw : ¬Within a.out 32 ((Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).base + BitVec.ofNat 64 i) :=
      fun hw => hdatApart _ hw himg_i
    have hns : ¬stack e ((Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).base + BitVec.ofNat 64 i) :=
      fun hw => (hstkApart _ hw).1 himg_i
    exact (hfsha_mem_out_80 _ hnw hns).trans (hadm.memory _).symm
  have hfsha_sp_slot_eq : ∀ (off : Nat) (j : Nat), off + j < 80 →
      fSha.mem.read8 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        sPre.mem.read8 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off j hoffj
    have h_eq : sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j = sp1 + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hoffj_nat : (BitVec.ofNat 64 (off + j)).toNat = off + j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h_nat : (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp1.toNat + off + j := by
      rw [h_eq, (bv_add_toNat (by rw [hsp1_nat, hoffj_nat]; omega)).trans (by rw [hoffj_nat])]
      omega
    apply hfsha_mem_out_sha
    · intro hw
      apply (hstkApart _ (hstk_in (off + j) hoffj)).2.2
      rwa [h_eq] at hw
    · intro hst
      unfold stack at hst; dsimp only [eSha, mkShaEnv] at hst
      rw [hsPre_sp, hsp1_nat, h_nat] at hst; omega
  have hfsha_slot0 : fSha.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [← hsPre_slot0]; apply read64_of_read8_eq; intro j hj
    simpa [BitVec.add_zero] using hfsha_sp_slot_eq 0 j (by omega)
  have hfsha_slot8 : fSha.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [← hsPre_slot8]; apply read64_of_read8_eq; intro j hj
    exact hfsha_sp_slot_eq 8 j (by omega)
  have hfetch_caller : ∀ (s : Arm64.State) (k : Fin 26) (inst : Arm64.Instr),
      (Arm64.Program.ofWords (caller e) (callerLinkedWords e a.preset) [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val) →
      decode (callerLinkedWords e a.preset)[k.val]! = some inst →
      e.prog.fetchMem s.mem s.pc = some inst := by
    intro s k inst hcl hpc hdec
    rw [hprog, hpc]
    have hk : k.val < (callerLinkedWords e a.preset).length := by rw [callerLinkedWords_length]; exact k.isLt
    rw [getElem!_pos (callerLinkedWords e a.preset) k.val hk] at hdec
    exact fetch_word_list (caller e) (callerLinkedWords e a.preset) s.mem hcl k.val hk inst hdec
  -- Step 18: i18 (ldp x29, x30, [sp], #80)
  have hf18 : e.prog.fetchMem fSha.mem fSha.pc = some i18 :=
    hfetch_caller fSha ⟨21, by decide⟩ i18 hfsha_caller_load hfsha_pc (by simpa using dec_caller e a.preset ⟨21, by decide⟩)
  have hfsha_cr0 : fSha.mem.canRead fSha.sp 8 = true := by
    rw [hfsha_sp]
    exact canRead_of_perm_mono hfsha_perm hfsha_lazy sp1 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by simpa using hstk_in j (by omega))).1)
  have hfsha_cr8 : fSha.mem.canRead (fSha.sp + 8#64) 8 = true := by
    rw [hfsha_sp]
    exact canRead_of_perm_mono hfsha_perm hfsha_lazy (sp1 + 8#64) 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega))).1)
  obtain ⟨s19, hs19_def⟩ : ∃ s19, s19 = e.prog.evalInst i18 fSha := ⟨_, rfl⟩
  have s19_eq : s19 = (((fSha.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64
      (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).writeReg64 .sp sp0).advancePC := by
    rw [hs19_def, hprog]; dsimp only [Arm64.Program.evalInst, i18]
    rw [exec_ldp_post_29_30 _ fSha 0x50#64 hfsha_spAl hfsha_cr0 hfsha_cr8,
      hfsha_sp, hfsha_slot0, hfsha_slot8, show sp1 + 0x50#64 = sp0 by dsimp only [sp1]; bv_omega]
  have hs19_run : s19.status = .Running := by rw [s19_eq]; exact hfsha_run
  have hs19_pc : s19.pc = (caller e) + 88#64 := by
    rw [s19_eq, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, hfsha_pc, BitVec.add_assoc]; rfl
  have hs19_sp : s19.sp = sp0 := by rw [s19_eq]; rfl
  have hs19_mem : s19.mem = fSha.mem := by rw [s19_eq]; rfl
  have hs19_x30 : s19.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s19_eq, readReg64_advancePC, readReg64_writeReg64_sp]
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  -- Step 19: i19 (ret)
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 :=
    hfetch_caller s19 ⟨22, by decide⟩ i19 (by rw [hs19_mem]; exact hfsha_caller_load) hs19_pc (by simpa using dec_caller e a.preset ⟨22, by decide⟩)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i19 s19 := ⟨_, rfl⟩
  have f_eq : f = s19.setPC (e.state.readReg64 (.gpr 30#5)) := by
    rw [hf_def, hprog]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i19]
    rw [hs19_x30]
  have hf_run : f.status = .Running := by rw [f_eq]; exact hs19_run
  have hf_pc : f.pc = Contract.ret e := by rw [f_eq]; rfl
  have hf_sp : f.sp = sp0 := by rw [f_eq]; exact hs19_sp
  have hf_mem : f.mem = fSha.mem := by rw [f_eq]; exact hs19_mem
  have hf_x0_toNat : (f.readReg64 (argReg 0)).toNat = 0 := by
    have hsha_x0 : (fSha.readReg64 (argReg 0)).toNat = 0 := hGuarSha.result.1
    rw [show argReg 0 = .gpr 0#5 from rfl] at hsha_x0 ⊢
    rw [f_eq, readReg64_setPC, s19_eq, readReg64_advancePC, readReg64_writeReg64_sp,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hsha_x0
  have hf_nv : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
    · rw [show argReg 29 = .gpr 29#5 from rfl, f_eq, readReg64_setPC, s19_eq, readReg64_advancePC,
        readReg64_writeReg64_sp, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact writeReg64_readReg64_same _ 29#5 (by decide) _
    · have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (30#5 : BitVec 5).toNat = 30 from rfl] at this; omega
      have hk29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (29#5 : BitVec 5).toNat = 29 from rfl] at this; omega
      have hsha_nv := hRetSha.2.2.1 k hk1 hk2
      change fSha.readReg64 (argReg k) = sPre.readReg64 (argReg k) at hsha_nv
      rw [f_eq, readReg64_setPC, s19_eq, readReg64_advancePC]
      dsimp only [argReg] at hsha_nv ⊢
      rw [readReg64_writeReg64_sp, writeReg64_readReg64_diff _ _ _ _ hk30, writeReg64_readReg64_diff _ _ _ _ hk29, hsha_nv]
      have hpre_nv := hsPre_nv k hk1 hk2
      simp only [show ¬(k = 29) by omega, ↓reduceIte] at hpre_nv
      exact hpre_nv
  have hf_x18 : f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) := by
    have hsha_x18 := hRetSha.2.2.2
    change fSha.readReg64 (argReg 18) = sPre.readReg64 (argReg 18) at hsha_x18
    rw [show argReg 18 = .gpr 18#5 from rfl] at hsha_x18
    rw [f_eq, readReg64_setPC, s19_eq, readReg64_advancePC, readReg64_writeReg64_sp,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide), hsha_x18]
    exact hsPre_x18
  -- Assemble DWalk
  let postEvs := [mkEvent i18 fSha, mkEvent i19 s19]
  let evs := preEvs ++ (evsSha ++ postEvs)
  have hwPost : DWalk e.prog e.mkEvent 0 fSha f postEvs := by
    rw [hmk]
    refine dwalk_flat_step hfsha_run hf18 (by decide) (by decide) ?_
    rw [← hs19_def, hf_def]; exact .last hs19_run hf19 rfl (by rw [← hf_def]; exact hf_run)
  have hwCallPlusPost : DWalk e.prog e.mkEvent 1 sPre f (evsSha ++ postEvs) :=
    dwalk_bind0 hwSha_lifted hwPost
  have hwAll : DWalk e.prog e.mkEvent 0 e.state f evs :=
    hpre_wrap _ f hwCallPlusPost
  -- Trace equations
  have h_dataBytes_app : ∀ (b : Bool) (l1 l2 : List Event),
      Contract.dataBytes e b (l1 ++ l2) = Contract.dataBytes e b l1 ++ Contract.dataBytes e b l2 := by
    intro b l1 l2; unfold Contract.dataBytes; simp [List.flatMap_append, List.filter_append]
  have hrd_post : Contract.dataBytes e false postEvs = [] := by
    have hsp0 : ((List.range 8).map fun j => sp1 + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e sp1 8 fun j hj => hstk_in j (by omega)
    have hsp8 : ((List.range 8).map fun j => (sp1 + 8#64) + BitVec.ofNat 64 j).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] :=
      filter_stack_range_eq_nil e (sp1 + 8#64) 8 fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega)
    dsimp only [Contract.dataBytes, postEvs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
      mkEvent, dataAccesses, evalAddrMode, i18, i19, MemWidth.bytes, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte, DataAccess.addresses, List.filter_append]
    rw [show fSha.readReg64 .sp = sp1 from hfsha_sp]
    rw [hsp0, hsp8]; rfl
  have hwr_post : Contract.dataBytes e true postEvs = [] := by
    simp [Contract.dataBytes, postEvs, mkEvent, dataAccesses, i18, i19]
  have hfilter_sha (b : Bool) :
      Contract.dataBytes e b evsSha =
        (Contract.dataBytes eSha b evsSha).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [Contract.dataBytes]
    rw [List.filter_filter]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hse : stack e p <;> by_cases hie : image e p
    · simp [hse, hie]
    · simp [hse, hie]
    · simp [hse, hie]
    · simp [hse, hie, mt (heSha_stk_sub p) hse, mt (heSha_img_sub p) hie]
  have hreads_eq : (project e f evs).reads =
      (((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j) ++
       ((List.range 4).map fun j => addr a.domain_type + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
         32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
         32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)) + 8#64 + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
         32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j => addr (a.state + randaoMixesOffset a.preset +
         32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16) + 8#64 + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) ++
      (project eSha fSha evsSha).reads.filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [project]
    rw [show evs = preEvs ++ (evsSha ++ postEvs) from rfl, h_dataBytes_app, h_dataBytes_app,
      hsPre_rd, hrd_post, List.append_nil]
    exact congrArg (_ ++ ·) (hfilter_sha false)
  have hwrites_eq : (project e f evs).writes =
      (project eSha fSha evsSha).writes.filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [project]
    rw [show evs = preEvs ++ (evsSha ++ postEvs) from rfl, h_dataBytes_app, h_dataBytes_app,
      hsPre_wr, hwr_post, List.nil_append, List.append_nil]
    exact hfilter_sha true
  have hcalls_app : ∀ l1 l2 : List Event, Contract.calls e (l1 ++ l2) = Contract.calls e l1 ++ Contract.calls e l2 := by
    intro l1 l2; unfold Contract.calls; exact List.filterMap_append
  have hcalls_post : Contract.calls e postEvs = [] := by
    simp [Contract.calls, postEvs, mkEvent, i18, i19]
  have hcalls_sha : Contract.calls e evsSha = Contract.calls eSha evsSha := rfl
  have hcalls_eq : (project e f evs).calls =
      "lantern_get_randao_mix" :: "lantern_sha256_short" :: (project eSha fSha evsSha).calls := by
    dsimp only [project]
    rw [show evs = preEvs ++ (evsSha ++ postEvs) from rfl, hcalls_app, hcalls_app,
      hsPre_calls, hcalls_post, List.append_nil, hcalls_sha]
    rfl
  have hsteps_eq : (project e f evs).steps =
      (match a.preset with | .mainnet => 35 | .minimal => 34) +
      (project eSha fSha evsSha).steps := by
    simp only [project, evs, postEvs, List.length_append, List.length_cons, List.length_nil, hsPre_len]
    cases a.preset <;> dsimp only at * <;> omega
  -- Guarantees
  have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := by
        show spec.result m a ((project e f evs).status) (project e f evs).after
        dsimp only [spec, GetSeed.spec, GetSeed.result, project]
        have hf_after_out : ∀ p, Within a.out 32 p → f.mem.read8 p = fSha.mem.read8 p := fun p _ => by
          rw [hf_mem]
        have hsha_out : HoldsBytes f.mem.read8 a.out (Sha256Short.sha256Digest sPre.mem.read8 shaArgs) := by
          have h := hGuarSha.result.2
          dsimp only [project] at h
          rwa [← hf_mem] at h
        obtain ⟨seed, hseed_ok, hseed_holds⟩ :=
          holdsBytes_of_sha256Short m sPre.mem.read8 f.mem.read8 a (sp0.toNat - 60) (sp0.toNat - 16)
            hsPre_count hNoOvV hsPre_msg hsha_out
        rw [hseed_ok, hf_x0_toNat]
        exact ⟨rfl, hseed_holds⟩
      writes := fun p hp => by
        rw [hwrites_eq, List.mem_filter] at hp
        rcases hGuarSha.writes p hp.1 with hw | hrf
        · exact Or.inl hw
        · cases hrf
      reads := fun p hp => by
        rw [hreads_eq, List.mem_append] at hp
        rcases hp with hp_pre | hp_sha
        · rw [List.mem_filter] at hp_pre
          rcases hp_pre with ⟨hp_list, _⟩
          have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
              epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
          have hmix := mix_bounds a.preset
          simp only [List.mem_append, List.mem_map, List.mem_range] at hp_list
          rcases hp_list with (((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · left; right; left; unfold Within; unfold Fits at hEpFit
            rw [addr_add_nat a.epoch j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · left; right; right; unfold Within; unfold Fits at hDomFit
            rw [addr_add_nat a.domain_type j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · left; left; unfold Within; unfold Fits at hStateFit
            rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · left; left; unfold Within; unfold Fits at hStateFit
            rw [addr_add_nat _ 8 (by omega), addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · left; left; unfold Within; unfold Fits at hStateFit
            rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · left; left; unfold Within; unfold Fits at hStateFit
            rw [addr_add_nat _ 8 (by omega), addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [List.mem_filter] at hp_sha
          rcases hp_sha with ⟨hp_s, hp_f⟩
          rcases hGuarSha.reads p hp_s with hr | hw | hrf
          · exfalso
            have hstk_p := hShaReadable p hr
            simp [hstk_p] at hp_f
          · exact Or.inr (Or.inl hw)
          · cases hrf
      unchanged := fun p hnw _ hns => by
        dsimp only [project]; rw [hf_mem]
        exact hfsha_mem_out_80 p hnw hns
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        rw [hcalls_eq, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · decide
        · rw [List.mem_cons] at hc'
          rcases hc' with rfl | hc''
          · decide
          · have hcs := hGuarSha.calls c hc''
            dsimp only [shaShortSpec, Lantern.Reference.Sha256Short.spec] at hcs
            rcases List.mem_singleton.mp hcs with rfl
            decide
      stack := by
        dsimp only [project, stackUse, evs]
        rw [List.foldl_map]
        apply foldl_max_le (fun ev : Event => (sp0 - ev.low).toNat) (preEvs ++ (evsSha ++ postEvs)) 0 640 (by omega)
        intro ev hev
        have h80_ev : ∀ ev0 ∈ postEvs, (e.state.sp - ev0.low).toNat ≤ 640 := by
          intro ev0 hev0
          simp only [postEvs, List.mem_cons, List.not_mem_nil, or_false] at hev0
          have h80 : (e.state.sp - sp1).toNat = 80 := by
            have : e.state.sp - sp1 = 80#64 := by dsimp only [sp1, sp0]; bv_omega
            rw [this]; rfl
          rcases hev0 with rfl | rfl
          · simp [mkEvent, hfsha_sp, h80]
          · change (sp0 - s19.sp).toNat ≤ 640
            rw [hs19_sp, BitVec.sub_self]; decide
        have hev00 : ev ∈ preEvs ++ (evsSha ++ postEvs) := hev
        rcases List.mem_append.mp hev00 with hev_pre | hev_rest
        · exact Nat.le_trans (hsPre_low ev hev_pre) (by omega)
        rcases List.mem_append.mp hev_rest with hev_sha | hev_post
        · have hsha_stk : (eSha.state.sp - ev.low).toNat ≤ 560 := by
            have h := hGuarSha.stack
            dsimp only [project, stackUse] at h
            rw [List.foldl_map] at h
            exact le_trans (foldl_max_ge (fun ev => (eSha.state.sp - ev.low).toNat) evsSha 0 ev hev_sha) h
          dsimp only [eSha, mkShaEnv] at hsha_stk
          rw [hsPre_sp] at hsha_stk
          have hsp1_le : sp1.toNat ≤ sp0.toNat := by rw [hsp1_nat]; omega
          have hsha_stk' : (sp1 - ev.low).toNat ≤ 560 := hsha_stk
          have hsub_tot : (sp0 - ev.low).toNat ≤ 640 := by
            by_cases h1 : ev.low.toNat ≤ sp1.toNat
            · rw [bv_sub_toNat h1] at hsha_stk'
              rw [hsp1_nat] at hsha_stk'
              rw [bv_sub_toNat (by omega)]
              omega
            · have hgt : sp1.toNat < ev.low.toNat := Nat.lt_of_not_le h1
              have hwrap : (sp1 - ev.low).toNat = 2 ^ 64 - (ev.low.toNat - sp1.toNat) := by
                have := sp1.isLt; have := ev.low.isLt
                rw [BitVec.toNat_sub]; omega
              rw [hwrap] at hsha_stk'
              have : 2 ^ 64 - (ev.low.toNat - sp1.toNat) ≤ 560 := hsha_stk'
              have := ev.low.isLt; have := sp1.isLt
              have hle_sp0 : ev.low.toNat ≤ sp0.toNat := by omega
              rw [bv_sub_toNat hle_sp0]; rw [hsp1_nat] at *; omega
          exact hsub_tot
        · exact h80_ev ev hev_post
      steps := by
        rw [hsteps_eq]
        have hstep_sha : (project eSha fSha evsSha).steps ≤
            Lantern.ARM64.lantern_sha256_short.stepBound sPre.mem.read8 shaArgs := hGuarSha.steps
        change (project eSha fSha evsSha).steps ≤ 9000 at hstep_sha
        dsimp only [stepBound]
        simp only [hNoOv, ↓reduceIte]
        change _ ≤ 35 + 9000
        cases a.preset <;> dsimp only <;> omega
      effects := rfl }
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_nv, hf_x18⟩
  exact ⟨evs, f, sPre, fSha, evsSha, hwAll, hGuar, hret,
    by rw [hf_mem]; exact hfsha_perm, by rw [hf_mem]; exact hfsha_lazy, hShaAdm, hShaEnt, hwSha,
    hsPre_pc, hsPre_sp, hsPre_count, hsPre_regs, hsPre_msg,
    by simp only [evs,List.map_append,hPrePC,postEvs,List.map_cons,List.map_nil,mkEvent,hfsha_pc,hs19_pc],
    hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨himg, hadm⟩
  change SeedEnv at e
  by_cases hNoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64
  · obtain ⟨evs, f, _, _, _, hw, hguar, hret, _⟩ := eval_ok_full e m a hent himg hadm hNoOv
    refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
    rw [hproj]
    exact ⟨hguar, hret⟩
  · obtain ⟨evs, f, hw, hguar, hret, _⟩ := eval_fn_overflow e m a hent himg hadm hNoOv
    refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
    rw [hproj]
    exact ⟨hguar, hret⟩

/-- The caller retains its page permissions and live mappings on both paths. -/
theorem resume {e : SeedEnv} {m : Lantern.Reference.Memory} {a : Args}
    {f : Arm64.State} {evs : List Event}
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (walk : DWalk e.prog e.mkEvent 0 e.state f evs) :
    (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
    (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  by_cases ok : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2^64
  · obtain ⟨_,_,_,_,_,hw,_,_,perm,live,_⟩ := eval_ok_full e m a hent hadm.1 hadm.2 ok
    obtain ⟨rfl,_⟩ := DWalk.unique hw walk
    exact ⟨perm,live⟩
  · obtain ⟨_,_,hw,_,_,perm,live,_⟩ := eval_fn_overflow e m a hent hadm.1 hadm.2 ok
    obtain ⟨rfl,_⟩ := DWalk.unique hw walk
    exact ⟨perm,live⟩

theorem pairedTrace {e1 e2 : SeedEnv} {m1 m2 : Lantern.Reference.Memory} {a : Args}
    {f1 f2 : Arm64.State} {evs1' evs2' : List Event}
    (hent1 : spec.entry m1 a) (hent2 : spec.entry m2 a)
    (ha : machine.admissible e1 m1 a) (hb : machine.admissible e2 m2 a)
    (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes)
    (hentry : e1.entryOffset = e2.entryOffset) (hsb : e1.stackBytes = e2.stackBytes)
    (hsp : e1.state.sp = e2.state.sp) (hshortOffset : e1.shortOffset = e2.shortOffset)
    (names : e1.calleeName = e2.calleeName)
    (hEpEq : u64At m1 a.epoch = u64At m2 a.epoch)
    (hw1' : DWalk e1.prog e1.mkEvent 0 e1.state f1 evs1')
    (hw2' : DWalk e2.prog e2.mkEvent 0 e2.state f2 evs2') :
    evs1'.map Event.pc = evs2'.map Event.pc ∧
    (project e1 f1 evs1').reads = (project e2 f2 evs2').reads ∧
    (project e1 f1 evs1').writes = (project e2 f2 evs2').writes ∧
    (project e1 f1 evs1').calls = (project e2 f2 evs2').calls := by
  obtain ⟨himg1,hadm1⟩ := ha
  obtain ⟨himg2,hadm2⟩ := hb
  have hpred_eq : ∀ p,
      (!decide (stack e1 p) && !decide (image e1 p)) =
      (!decide (stack e2 p) && !decide (image e2 p)) := by
    intro p
    have hstk_iff : stack e1 p ↔ stack e2 p := by unfold stack; rw [hsp, hsb]
    have himg_iff : image e1 p ↔ image e2 p := by unfold image Within; rw [hbase, htext]
    have hds : decide (stack e1 p) = decide (stack e2 p) := by rw [decide_eq_decide]; exact hstk_iff
    have hdi : decide (image e1 p) = decide (image e2 p) := by rw [decide_eq_decide]; exact himg_iff
    rw [hds, hdi]
  have hfilter_eq : ∀ (l1 l2 : List Lantern.Reference.Address), l1 = l2 →
      l1.filter (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      l2.filter (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    intro l1 l2 h12; subst h12
    exact congrArg (fun f => List.filter f l1) (funext hpred_eq)
  by_cases hNoOv1 : u64At m1 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64
  · have hNoOv2 : u64At m2 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := hEpEq ▸ hNoOv1
    obtain ⟨evs1, f1', sPre1, fSha1, evsSha1, hw1, _, _, _, _, hShaAdm1, hShaEnt1, hwSha1,
        hs1_pc, hs1_sp, hs1_count, hs1_regs, hs1_msg, hpcs1, hrd1, hwr1, hcl1, heff1, hstp1⟩ :=
      eval_ok_full e1 m1 a hent1 himg1 hadm1 hNoOv1
    obtain ⟨evs2, f2', sPre2, fSha2, evsSha2, hw2, _, _, _, _, hShaAdm2, hShaEnt2, hwSha2,
        hs2_pc, hs2_sp, hs2_count, hs2_regs, hs2_msg, hpcs2, hrd2, hwr2, hcl2, heff2, hstp2⟩ :=
      eval_ok_full e2 m2 a hent2 himg2 hadm2 hNoOv2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
    let shaArgs : Lantern.Reference.Sha256Short.Args := ⟨e1.state.sp.toNat - 60, e1.state.sp.toNat - 16, a.out⟩
    have hShaArgs2 : (⟨e2.state.sp.toNat - 60, e2.state.sp.toNat - 16, a.out⟩ : Lantern.Reference.Sha256Short.Args) = shaArgs := by
      dsimp only [shaArgs]; rw [hsp]
    have same := (Lantern.Proofs.ARM64.lantern_sha256_short.pairedEvents
      (mkShaEnv e1 sPre1) (mkShaEnv e2 sPre2)
      sPre1.mem.read8 sPre2.mem.read8 shaArgs fSha1 fSha2 evsSha1 evsSha2
      hShaEnt1 (hShaArgs2 ▸ hShaEnt2) hShaAdm1 (hShaArgs2 ▸ hShaAdm2)
      (by simp [mkShaEnv,short,hbase,hshortOffset]) (by simp [mkShaEnv,htext,hshortOffset])
      (by dsimp only [mkShaEnv]; rw [hs1_sp,hs2_sp,hsp])
      (by dsimp only [Lantern.Reference.Sha256Short.Args.byteCount,shaArgs];rw [hs1_count,hsp,hs2_count])
      hwSha1 hwSha2).1
    refine ⟨?_,?_,?_,?_⟩
    · rw [hpcs1,hpcs2,same]
      simp only [beforeHashPCs,caller,mix,hbase,hentry]
    · rw [hrd1,hrd2,hEpEq]
      refine congrArg₂ (· ++ ·) (hfilter_eq _ _ rfl) (hfilter_eq _ _ ?_)
      simp only [project,dataBytes,stack,image,mkShaEnv,short,hbase,htext,hshortOffset,hs1_sp,hs2_sp,hsp,same]
      rfl
    · rw [hwr1,hwr2]
      apply hfilter_eq
      simp only [project,dataBytes,stack,image,mkShaEnv,short,hbase,htext,hshortOffset,hs1_sp,hs2_sp,hsp,same]
      rfl
    · rw [hcl1,hcl2]
      simp only [project,calls,mkShaEnv,same,names]
  · have hNoOv2 : ¬(u64At m2 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) := hEpEq ▸ hNoOv1
    obtain ⟨evs1, f1', hw1, _, _, _, _, hpcs1, hcl1, hst1, hwr1, hrd1⟩ :=
      eval_fn_overflow e1 m1 a hent1 himg1 hadm1 hNoOv1
    obtain ⟨evs2, f2', hw2, _, _, _, _, hpcs2, hcl2, hst2, hwr2, hrd2⟩ :=
      eval_fn_overflow e2 m2 a hent2 himg2 hadm2 hNoOv2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
    refine ⟨?_,?_,hwr1.trans hwr2.symm,hcl1.trans hcl2.symm⟩
    · rw [hpcs1,hpcs2];simp only [caller,hbase,hentry]
    · rw [hrd1,hrd2];exact hfilter_eq _ _ rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨himg1, hadm1⟩ ⟨himg2, hadm2⟩ hpub hpubMem hex1 hex2
  change SeedEnv at e1 e2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rcases hpub with ⟨⟨hbase, htext, hentry, hsb, _, hsp, harg⟩, hshortOffset⟩
  have hEpEq : u64At m1 a.epoch = u64At m2 a.epoch := by
    apply u64At_within_congr m1 m2 a.epoch hent1.2.2.2.1
    intro p hp
    exact hpubMem p (Or.inr (Or.inl hp)) (fun h => h)
  have hpred_eq : ∀ p,
      (!decide (stack e1 p) && !decide (image e1 p)) =
      (!decide (stack e2 p) && !decide (image e2 p)) := by
    intro p
    have hstk_iff : stack e1 p ↔ stack e2 p := by unfold stack; rw [hsp, hsb]
    have himg_iff : image e1 p ↔ image e2 p := by unfold image Within; rw [hbase, htext]
    have hds : decide (stack e1 p) = decide (stack e2 p) := by rw [decide_eq_decide]; exact hstk_iff
    have hdi : decide (image e1 p) = decide (image e2 p) := by rw [decide_eq_decide]; exact himg_iff
    rw [hds, hdi]
  have hfilter_eq : ∀ (l1 l2 : List Lantern.Reference.Address), l1 = l2 →
      l1.filter (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      l2.filter (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    intro l1 l2 h12; subst h12
    exact congrArg (fun f => List.filter f l1) (funext hpred_eq)
  by_cases hNoOv1 : u64At m1 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64
  · have hNoOv2 : u64At m2 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := hEpEq ▸ hNoOv1
    obtain ⟨evs1, f1', sPre1, fSha1, evsSha1, hw1, _, _, _, _, hShaAdm1, hShaEnt1, hwSha1,
        hs1_pc, hs1_sp, hs1_count, hs1_regs, hs1_msg, hpcs1, hrd1, hwr1, hcl1, heff1, hstp1⟩ :=
      eval_ok_full e1 m1 a hent1 himg1 hadm1 hNoOv1
    obtain ⟨evs2, f2', sPre2, fSha2, evsSha2, hw2, _, _, _, _, hShaAdm2, hShaEnt2, hwSha2,
        hs2_pc, hs2_sp, hs2_count, hs2_regs, hs2_msg, hpcs2, hrd2, hwr2, hcl2, heff2, hstp2⟩ :=
      eval_ok_full e2 m2 a hent2 himg2 hadm2 hNoOv2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
    let shaArgs : Lantern.Reference.Sha256Short.Args := ⟨e1.state.sp.toNat - 60, e1.state.sp.toNat - 16, a.out⟩
    have hShaArgs2 : (⟨e2.state.sp.toNat - 60, e2.state.sp.toNat - 16, a.out⟩ : Lantern.Reference.Sha256Short.Args) = shaArgs := by
      dsimp only [shaArgs]; rw [hsp]
    have hShaPub : Lantern.Proofs.ARM64.Contract.SamePublic
        (mkShaEnv e1 sPre1) (mkShaEnv e2 sPre2) := by
      have hShort : short e1 = short e2 := by unfold short; rw [hbase, hshortOffset]
      refine ⟨hShort, ?_, rfl, rfl, hs1_pc.trans (hShort.trans hs2_pc.symm), ?_, ?_⟩
      · dsimp only [mkShaEnv]; rw [htext, hshortOffset]
      · dsimp only [mkShaEnv]; rw [hs1_sp, hs2_sp, hsp]
      · intro k hk
        dsimp only [mkShaEnv]
        rw [hs1_regs k hk, hs2_regs k hk]
        rcases hk with hk | rfl
        · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ (5 ≤ k ∧ k < 8)) with
              rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩
          · simp [hsp]
          · simp [hsp]
          · simp
          · simp [hEpEq]
          · simp [hEpEq]
          · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
              show k ≠ 3 by omega, show k ≠ 4 by omega]
            rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl <;>
              simpa [argReg] using harg _ (Or.inl (by decide))
        · simp [caller, hbase, hentry]
    have hShaPubMem : ∀ p, shaShortSpec.readable sPre1.mem.read8 shaArgs p →
        ¬shaShortSpec.secret sPre1.mem.read8 shaArgs p →
        sPre1.mem.read8 p = sPre2.mem.read8 p := by
      intro p hp _
      change Within (e1.state.sp.toNat - 60)
        (u64At sPre1.mem.read8 (e1.state.sp.toNat - 16)) p ∨
        Within (e1.state.sp.toNat - 16) 8 p at hp
      rw [hs1_count] at hp
      rcases hp with hp | hp
      swap
      · let lenAddr := e1.state.sp.toNat - 16
        let j := p.toNat - lenAddr
        unfold Within at hp
        have hj : j < 8 := by omega
        have hp_eq : p = addr (lenAddr + j) := by
          apply BitVec.eq_of_toNat_eq
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
          simp only [j]; omega
        have heq : readLE sPre1.mem.read8 lenAddr 8 = readLE sPre2.mem.read8 lenAddr 8 := by
          change u64At sPre1.mem.read8 lenAddr = u64At sPre2.mem.read8 lenAddr
          rw [show lenAddr = e1.state.sp.toNat - 16 from rfl, hs1_count, hsp, hs2_count]
        rw [hp_eq]
        change (byteAt sPre1.mem.read8 (lenAddr + j)).toBitVec =
          (byteAt sPre2.mem.read8 (lenAddr + j)).toBitVec
        rw [← byteAt_eq_readLE_shift sPre1.mem.read8 lenAddr 8 j hj,
          ← byteAt_eq_readLE_shift sPre2.mem.read8 lenAddr 8 j hj, heq]
      unfold Within at hp
      let msgAddr := e1.state.sp.toNat - 60
      let j := p.toNat - msgAddr
      have hj : j < 44 := by omega
      have hp_eq : p = addr (msgAddr + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
        simp [j, msgAddr]; omega
      have hdom : domainTypeAt m1 a.domain_type = domainTypeAt m2 a.domain_type := by
        unfold domainTypeAt; apply Vector.ext; intro i hi
        simp only [Vector.getElem_ofFn]; unfold byteAt; apply congrArg UInt8.ofBitVec
        exact hpubMem (addr (a.domain_type + i)) (Or.inr (Or.inr (by
          unfold Within; have hf := hent1.2.2.2.2.2.1; unfold Fits at hf
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))) (fun h => h)
      have hmix_eq : seedMixAt m1 a = seedMixAt m2 a := by
        unfold seedMixAt; apply Vector.ext; intro i hi
        simp only [Vector.getElem_ofFn]; rw [← hEpEq]; unfold byteAt; apply congrArg UInt8.ofBitVec
        have hidx : shiftedEpoch a.preset (u64At m1 a.epoch) % epochsPerHistoricalVector a.preset <
            epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
        have hmx := mix_bounds a.preset
        exact hpubMem _ (Or.inl (by
          unfold Within; have hf := hent1.2.1; have hlen := hent1.2.2.2.2.2.2.2.2.2.2.2; unfold Fits at hf
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) (fun h => h)
      have hseed_eq : seedMsgBytes m1 a = seedMsgBytes m2 a := by
        simp [seedMsgBytes, hdom, hEpEq, hmix_eq]
      have hmsg2' : bytesAt sPre2.mem.read8 msgAddr 44 = seedMsgBytes m2 a := by
        simpa [msgAddr, hsp] using hs2_msg
      have hba1 : (bytesAt sPre1.mem.read8 msgAddr 44).data[j]! =
          (bytesAt sPre2.mem.read8 msgAddr 44).data[j]! :=
        congrArg (fun ba : ByteArray => ba.data[j]!) (hs1_msg.trans (hseed_eq.trans hmsg2'.symm))
      have hlen1 : j < (bytesAt sPre1.mem.read8 msgAddr 44).data.size := by simp [bytesAt, hj]
      have hlen2 : j < (bytesAt sPre2.mem.read8 msgAddr 44).data.size := by simp [bytesAt, hj]
      rw [getElem!_pos _ j hlen1, getElem!_pos _ j hlen2] at hba1
      have hb1 : (bytesAt sPre1.mem.read8 msgAddr 44).data[j]'hlen1 = byteAt sPre1.mem.read8 (msgAddr + j) := by
        simp [bytesAt]
      have hb2 : (bytesAt sPre2.mem.read8 msgAddr 44).data[j]'hlen2 = byteAt sPre2.mem.read8 (msgAddr + j) := by
        simp [bytesAt]
      rw [hb1, hb2] at hba1
      rw [hp_eq]
      exact congrArg UInt8.toBitVec hba1
    have hShaPT := Lantern.ARM64.lantern_sha256_short.publicTrace
      (mkShaEnv e1 sPre1) (mkShaEnv e2 sPre2)
      sPre1.mem.read8 sPre2.mem.read8 shaArgs
      fSha1 fSha2 (project (mkShaEnv e1 sPre1) fSha1 evsSha1)
      (project (mkShaEnv e2 sPre2) fSha2 evsSha2)
      hShaEnt1 (hShaArgs2 ▸ hShaEnt2) hShaAdm1 (hShaArgs2 ▸ hShaAdm2) hShaPub hShaPubMem
      ⟨evsSha1, hwSha1, rfl⟩ ⟨evsSha2, hwSha2, rfl⟩
    rcases hShaPT with ⟨hSrd, hSwr, hScl, _, hSst⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrd1, hrd2, hEpEq]
      exact congrArg₂ (· ++ ·) (hfilter_eq _ _ rfl) (hfilter_eq _ _ hSrd)
    · rw [hwr1, hwr2, hfilter_eq _ _ hSwr]
    · rw [hcl1, hcl2, hScl]
    · rw [heff1, heff2]
    · rw [hstp1, hstp2, hSst]
  · have hNoOv2 : ¬(u64At m2 a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) := hEpEq ▸ hNoOv1
    obtain ⟨evs1, f1', hw1, _, _, _, _, hpcs1, hcl1, hst1, hwr1, hrd1⟩ :=
      eval_fn_overflow e1 m1 a hent1 himg1 hadm1 hNoOv1
    obtain ⟨evs2, f2', hw2, _, _, _, _, hpcs2, hcl2, hst2, hwr2, hrd2⟩ :=
      eval_fn_overflow e2 m2 a hent2 himg2 hadm2 hNoOv2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · rw [hrd1, hrd2]; exact hfilter_eq _ _ rfl
    · rw [hwr1, hwr2]
    · rw [hcl1, hcl2]
    · rw [hst1, hst2]

/-! ## Non-Vacuity Witness -/

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShortBase : BitVec 64 := 0x100040#64
private def wSeedBase : BitVec 64 := 0x1000a0#64
private def wCryBase : BitVec 64 := 0x100110#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args :=
  ⟨.mainnet, 0x1000000, 0x2000000, 0x2100000, 0x2200000, beaconStateMinBytes .mainnet⟩

private def wRegs : RegFile :=
  (((RegFile.empty.write 0#5 (addr wArgs.state)).write 1#5 (addr wArgs.epoch)).write
    2#5 (addr wArgs.domain_type)).write 3#5 (addr wArgs.out)

private def wInitial (mem : Arm64.Memory) : Arm64.State :=
  { pc := wSeedBase
    sp := wSp
    regs := wRegs
    mem := mem
    status := .Running
    pstate := default }

private def wLayout : SeedEnv :=
  { state := wInitial ⟨fun _ => none⟩
    prog := Arm64.Program.ofWords wSeedBase []
    base := wBase
    textBytes := 1168
    calleeName := fun p =>
      if p = wBase then "lantern_get_randao_mix"
      else if p = wShortBase then "lantern_sha256_short"
      else if p = wCryBase then "crypto_sha256"
      else ""
    mkEvent := mkEvent
    stackBytes := 640
    entryOffset := 160
    shortOffset := 64 }

private def wMixFill : List (BitVec 32) := List.replicate 4 0xd503201f#32
private def wShortFill : List (BitVec 32) := List.replicate 3 0xd503201f#32
private def wSeedFill : List (BitVec 32) := List.replicate 2 0xd503201f#32
private def wCaller : List (BitVec 32) := callerLinkedWords wLayout .mainnet
private def wShort : List (BitVec 32) := shaLinkedWords wLayout

private def wWords : List (BitVec 32) :=
  mixWords .mainnet ++ (wMixFill ++ (wShort ++ (wShortFill ++ (wCaller ++ wSeedFill))))
private def wText : Arm64.Program := Arm64.Program.ofWords wBase wWords [] Arm64.noSyscalls
private def wProg : Arm64.Program := Arm64.Program.ofWords wSeedBase wCaller [] Arm64.noSyscalls
private def wCryProg : Arm64.Program := Crypto.ARM64.Imported.program wCryBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 272 then
        some (some Perm.rx, wText.code[p.toNat - wBase.toNat]!)
      else if wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896 then
        some (some Perm.rx, wCryProg.code[p.toNat - wCryBase.toNat]!)
      else if wSp.toNat - 640 ≤ p.toNat ∧ p.toNat < wSp.toNat then
        some (some Perm.rw, 0#8)
      else if 0x1000000 ≤ p.toNat ∧ p.toNat < 0x1000000 + beaconStateMinBytes .mainnet then
        some (some Perm.rw, 0#8)
      else if 0x2000000 ≤ p.toNat ∧ p.toNat < 0x2000008 then
        some (some Perm.rw, 0#8)
      else if 0x2100000 ≤ p.toNat ∧ p.toNat < 0x2100004 then
        some (some Perm.rw, 0#8)
      else if 0x2200000 ≤ p.toNat ∧ p.toNat < 0x2200020 then
        some (some Perm.rw, 0#8)
      else none }

private def wMemory : Lantern.Reference.Memory := wMem.read8
private def wState : Arm64.State := wInitial wMem
private def wEnv : SeedEnv := { wLayout with state := wState, prog := wProg }

private theorem mem_loaded_rx_of_cells (m : Arm64.Memory) (a : BitVec 64) (b : BitVec 8)
    (h : m.cells a = some (some Arm64.Perm.rx, b)) :
    m.read8 a = b ∧ m.perm a = some Arm64.Perm.rx ∧ m.isLazyFree a = false := by
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hbase : prog.base.toNat % 4 = 0)
    (hlen : prog.code.length = n)
    (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n → m.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hbase, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have hres := mem_loaded_rx_of_cells m (prog.base + BitVec.ofNat 64 i) prog.code[i]!
    (hcells i (by rw [← hlen]; exact hi))
  rwa [getElem!_pos prog.code i hi] at hres

private theorem wText_loaded : wText.CodeLoaded wMem := by
  have hlen : wText.code.length = 272 := by
    change (Arm64.Program.ofWords wBase wWords []).code.length = 272
    rw [ofWords_code_length]
    decide
  have hbase : wText.base = wBase := rfl
  have hbase_nat : wBase.toNat = 0x100000 := rfl
  refine codeLoaded_of_cells_fn wText wMem 272 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i hi => ?_)
  have hi_nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp : (wText.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
    rw [hbase]; exact (bv_add_toNat (by rw [hbase_nat, hi_nat]; omega)).trans (by rw [hi_nat])
  have hc1 : wBase.toNat ≤ (wText.base + BitVec.ofNat 64 i).toNat ∧
      (wText.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 272 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wText.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  simp only [hc1, and_self, ↓reduceIte, hidx]


private theorem wCodeLoaded :
    (Arm64.Program.ofWords (mix wEnv) (mixWords .mainnet) [] Arm64.noSyscalls).CodeLoaded wMem ∧
    (shortProg wEnv).CodeLoaded wMem ∧ wProg.CodeLoaded wMem := by
  have h0 := codeLoaded_append_split wBase (mixWords .mainnet)
    (wMixFill ++ (wShort ++ (wShortFill ++ (wCaller ++ wSeedFill)))) (by decide) wMem wText_loaded
  have h1 := codeLoaded_append_split (0x100030#64) wMixFill
    (wShort ++ (wShortFill ++ (wCaller ++ wSeedFill))) (by decide) wMem h0.2
  have h2 := codeLoaded_append_split wShortBase wShort
    (wShortFill ++ (wCaller ++ wSeedFill)) (by decide) wMem h1.2
  have h3 := codeLoaded_append_split (0x100094#64) wShortFill
    (wCaller ++ wSeedFill) (by decide) wMem h2.2
  have h4 := codeLoaded_append_split wSeedBase wCaller wSeedFill (by decide) wMem h3.2
  exact ⟨h0.1, h2.1, h4.1⟩

private theorem wCryProg_loaded : wCryProg.CodeLoaded wMem := by
  have hlen : wCryProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length wCryBase
  have hbase : wCryProg.base = wCryBase := rfl
  have hcry_nat : wCryBase.toNat = 0x100110 := rfl
  have hbase_nat : wBase.toNat = 0x100000 := rfl
  refine codeLoaded_of_cells_fn wCryProg wMem 896 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i hi => ?_)
  have hi_nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp : (wCryProg.base + BitVec.ofNat 64 i).toNat = wCryBase.toNat + i := by
    rw [hbase]; exact (bv_add_toNat (by rw [hcry_nat, hi_nat]; omega)).trans (by rw [hi_nat])
  have hnot1 : ¬(wBase.toNat ≤ (wCryProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCryProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 272) := by
    rw [hp, hcry_nat, hbase_nat]; omega
  have hc2 : wCryBase.toNat ≤ (wCryProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCryProg.base + BitVec.ofNat 64 i).toNat < wCryBase.toNat + 896 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wCryProg.base + BitVec.ofNat 64 i).toNat - wCryBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  simp only [hnot1, hc2, and_self, ↓reduceIte, hidx]

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨?_, ?_⟩
    · exact
        { mixBeforeShort := by decide
          shortBeforeSeed := by decide
          seedBeforeCrypto := by decide
          mixSigned := by decide
          shortSigned := by decide
          event := rfl
          program := rfl
          mixName := rfl
          shortName := rfl
          cryptoName := rfl
          mixLoaded := wCodeLoaded.1
          shortLoaded := wCodeLoaded.2.1
          cryptoLoaded := wCryProg_loaded
          cryptoDecode := by decide }
    refine
      { loaded := wCodeLoaded.2.2
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 | 1 | 2 | 3 => decide +revert
          | _ + 4 => change _ < 4 at hi; omega
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 640 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 1168 at hc
        rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
      · intro hr
        rcases hr with hr1 | hr2 | hr3
        · change Within wArgs.state (beaconStateMinBytes .mainnet) p at hr1
          unfold Within wArgs at hr1; dsimp only at hr1
          rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide] at hr1; omega
        · change Within wArgs.epoch 8 p at hr2
          unfold Within wArgs at hr2; dsimp only at hr2; omega
        · change Within wArgs.domain_type 4 p at hr3
          unfold Within wArgs at hr3; dsimp only at hr3; omega
      · intro hw; change Within wArgs.out 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 1168 at hc
      rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 640 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 272) := by
        rw [show wBase.toNat = 0x100000 from rfl, show wSp.toNat = 0x400000 from rfl,
          show 272 = 272 from rfl] at *; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100110 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        simp [hnot1, hnot2, hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩
    · intro p hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 272) := by
        rw [show wBase.toNat = 0x100000 from rfl]
        rcases hp with h | h | h
        · change Within wArgs.state (beaconStateMinBytes .mainnet) p at h
          unfold Within wArgs at h; dsimp only at h
          rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide] at h; omega
        · change Within wArgs.epoch 8 p at h; unfold Within wArgs at h; dsimp only at h; omega
        · change Within wArgs.domain_type 4 p at h; unfold Within wArgs at h; dsimp only at h; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100110 from rfl]
        rcases hp with h | h | h
        · change Within wArgs.state (beaconStateMinBytes .mainnet) p at h
          unfold Within wArgs at h; dsimp only at h
          rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide] at h; omega
        · change Within wArgs.epoch 8 p at h; unfold Within wArgs at h; dsimp only at h; omega
        · change Within wArgs.domain_type 4 p at h; unfold Within wArgs at h; dsimp only at h; omega
      have hnot3 : ¬(wSp.toNat - 640 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]
        rcases hp with h | h | h
        · change Within wArgs.state (beaconStateMinBytes .mainnet) p at h
          unfold Within wArgs at h; dsimp only at h
          rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide] at h; omega
        · change Within wArgs.epoch 8 p at h; unfold Within wArgs at h; dsimp only at h; omega
        · change Within wArgs.domain_type 4 p at h; unfold Within wArgs at h; dsimp only at h; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        simp only [hnot1, hnot2, hnot3, ite_false]
        rcases hp with h | h | h
        · change Within wArgs.state (beaconStateMinBytes .mainnet) p at h
          unfold Within wArgs at h; dsimp only at h
          simp [h]
        · change Within wArgs.epoch 8 p at h
          unfold Within wArgs at h; dsimp only at h
          have hnot4 : ¬(0x1000000 ≤ p.toNat ∧ p.toNat < 0x1000000 + beaconStateMinBytes .mainnet) := by
            rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide]; omega
          have hc5 : 0x2000000 ≤ p.toNat ∧ p.toNat < 0x2000008 := by omega
          simp [hnot4, hc5]
        · change Within wArgs.domain_type 4 p at h
          unfold Within wArgs at h; dsimp only at h
          have hnot4 : ¬(0x1000000 ≤ p.toNat ∧ p.toNat < 0x1000000 + beaconStateMinBytes .mainnet) := by
            rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide]; omega
          have hnot5 : ¬(0x2000000 ≤ p.toNat ∧ p.toNat < 0x2000008) := by omega
          have hc6 : 0x2100000 ≤ p.toNat ∧ p.toNat < 0x2100004 := by omega
          simp [hnot4, hnot5, hc6]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      change wMem.canRead p 1 = true
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 32 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 272) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100110 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 640 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hnot4 : ¬(0x1000000 ≤ p.toNat ∧ p.toNat < 0x1000000 + beaconStateMinBytes .mainnet) := by
        rw [show beaconStateMinBytes .mainnet = 0x2901e8 from by decide]; omega
      have hnot5 : ¬(0x2000000 ≤ p.toNat ∧ p.toNat < 0x2000008) := by omega
      have hnot6 : ¬(0x2100000 ≤ p.toNat ∧ p.toNat < 0x2100004) := by omega
      have hc7 : 0x2200000 ≤ p.toNat ∧ p.toNat < 0x2200020 := by omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        simp [hnot1, hnot2, hnot4, hnot5, hnot6, hc7]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Lantern.Proofs.ARM64.lantern_get_seed

namespace Lantern.ARM64.lantern_get_seed

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetSeed.Args :=
  Lantern.Proofs.ARM64.lantern_get_seed.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetSeed.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_seed.stepBound

theorem equal :
    Lantern.Reference.GetSeed.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_seed.equal

theorem publicTrace :
    Lantern.Reference.GetSeed.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_seed.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetSeed.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_seed.nonVacuity

end Lantern.ARM64.lantern_get_seed
