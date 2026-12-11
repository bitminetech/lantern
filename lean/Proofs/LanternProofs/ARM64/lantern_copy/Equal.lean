import LanternReference.Copy
import LanternModels.ARM64.lantern_copyImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_copy` on ARM64 (`Armv8.0-A`, AAPCS64)
across `mainnet` and `minimal` presets (17 words / 68 bytes `common` image),
covering all 7 guarantee groups of `ARCHITECTURE.md` §8.
-/
namespace Lantern.Proofs.ARM64.lantern_copy

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_copy
open Lantern.Reference
open Lantern.Reference.Copy
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.Copy.spec

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private abbrev i0  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x40#12 false
private abbrev i1  : Arm64.Instr := .bCond .CC 0x28#64
private abbrev i2  : Arm64.Instr := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 1#5) 0#64)
private abbrev i3  : Arm64.Instr := .ldpSimd .Q128 2#5 3#5 (.Offset (.gpr 1#5) 0x20#64)
private abbrev i4  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x40#12 false
private abbrev i5  : Arm64.Instr := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0#64)
private abbrev i6  : Arm64.Instr := .stpSimd .Q128 2#5 3#5 (.Offset (.gpr 0#5) 0x20#64)
private abbrev i7  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x40#12 false
private abbrev i8  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x40#12 false
private abbrev i9  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x40#12 false
private abbrev i10 : Arm64.Instr := .bCond .CS 0xffffffffffffffe0#64
private abbrev i11 : Arm64.Instr := .cbz .W64 false (.gpr 2#5) 0x14#64
private abbrev i12 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 3#5) (.PostIndex (.gpr 1#5) 1#64)
private abbrev i13 : Arm64.Instr := .str .B8 (.gpr 3#5) (.PostIndex (.gpr 0#5) 1#64)
private abbrev i14 : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false
private abbrev i15 : Arm64.Instr := .bCond .NE 0xfffffffffffffff4#64
private abbrev i16 : Arm64.Instr := .ret (.gpr 30#5)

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

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * (a.n / 64) + 4 * (a.n % 64) + 4

private theorem words0_size : words0.size = 17 := by decide

/-! ## Memory, Register & Flag Helpers -/

private theorem canRead16_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 16 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 16 fun j hj => ?_, allNoLazyFree_of_canRead1 16 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite16_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 16 = true := by
  apply allPerm_of_forall 16
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) :
    (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]
  exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem canRead1_of_perm_lazy {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m1.perm p = m2.perm p) (hl : m2.isLazyFree p = false → m1.isLazyFree p = false) :
    m2.canRead p 1 = true → m1.canRead p 1 = true := by
  intro h
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_eq_true, Bool.and_true] at h ⊢
  exact ⟨hp.symm ▸ h.1, by simpa using hl (by simpa using h.2)⟩

private theorem canWrite1_of_perm {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m1.perm p = m2.perm p) :
    m2.canWrite p 1 = true → m1.canWrite p 1 = true := by
  intro h
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h ⊢
  exact hp.symm ▸ h

private theorem read8_write128_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16)
    (v : BitVec 128) (p : BitVec 64) (hOut : ¬Within base 16 p) :
    (m.write128 (addr base) v).read8 p = m.read8 p := by
  have hFits0 : Fits base 8 := by unfold Fits at hFits ⊢; omega
  have hFits8 : Fits (base + 8) 8 := by unfold Fits at hFits ⊢; omega
  have hOut0 : ¬Within base 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hOut8 : ¬Within (base + 8) 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  unfold Arm64.Memory.write128
  rw [hadd8, read8_write64_outside _ _ hFits8 _ _ hOut8,
    read8_write64_outside _ _ hFits0 _ _ hOut0]

private theorem read64_extractLsb_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (j : Nat) (hj : j < 8) :
    (m.read64 (addr base)).extractLsb' (8 * j) 8 = m.read8 (addr (base + j)) := by
  have hAddr : ∀ k : Nat, k < 8 → addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hFits; omega)
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [Arm64.Memory.read64]
  rw [BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hAddr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hAddr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hAddr 7 (by omega)]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append]
  · simp [hb]
  · simp [show ¬(8 * 1 + b < 8) by omega, show 8 * 1 + b - 8 = b by omega, hb]
  · simp [show ¬(8 * 2 + b < 8) by omega, show ¬(8 * 2 + b - 8 < 8) by omega,
      show 8 * 2 + b - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 3 + b < 8) by omega, show ¬(8 * 3 + b - 8 < 8) by omega,
      show ¬(8 * 3 + b - 8 - 8 < 8) by omega, show 8 * 3 + b - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 4 + b < 8) by omega, show ¬(8 * 4 + b - 8 < 8) by omega,
      show ¬(8 * 4 + b - 8 - 8 < 8) by omega, show ¬(8 * 4 + b - 8 - 8 - 8 < 8) by omega,
      show 8 * 4 + b - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 5 + b < 8) by omega, show ¬(8 * 5 + b - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 < 8) by omega, show ¬(8 * 5 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 - 8 - 8 < 8) by omega, show 8 * 5 + b - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 6 + b < 8) by omega, show ¬(8 * 6 + b - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 < 8) by omega, show ¬(8 * 6 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 6 + b - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 7 + b < 8) by omega, show ¬(8 * 7 + b - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 < 8) by omega, show ¬(8 * 7 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]

private theorem read128_lo_hi (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16) :
    (m.read128 (addr base)).extractLsb' 0 64 = m.read64 (addr base) ∧
    (m.read128 (addr base)).extractLsb' 64 64 = m.read64 (addr (base + 8)) := by
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  dsimp only [Arm64.Memory.read128]
  rw [hadd8]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb, show ¬(64 + b < 64) by omega]

private theorem read8_write128_read128 (m m0 : Arm64.Memory) (dst src : Nat)
    (hFitD : Fits dst 16) (hFitS : Fits src 16) (j : Nat) (hj : j < 16) :
    (m.write128 (addr dst) (m0.read128 (addr src))).read8 (addr (dst + j)) =
      m0.read8 (addr (src + j)) := by
  have hFitsD0 : Fits dst 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsD8 : Fits (dst + 8) 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsS0 : Fits src 8 := by unfold Fits at hFitS ⊢; omega
  have hFitsS8 : Fits (src + 8) 8 := by unfold Fits at hFitS ⊢; omega
  have hadd8 : addr dst + 8#64 = addr (dst + 8) := addr_add_nat dst 8 (by unfold Fits at hFitD; omega)
  obtain ⟨hlo, hhi⟩ := read128_lo_hi m0 src hFitS
  unfold Arm64.Memory.write128
  rw [hadd8, hlo, hhi]
  by_cases hj8 : j < 8
  · have hOut : ¬Within (dst + 8) 8 (addr (dst + j)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFitD; omega)]
      omega
    rw [read8_write64_outside _ _ hFitsD8 _ _ hOut,
      read8_write64_byte _ _ hFitsD0 _ j hj8,
      read64_extractLsb_byte _ _ hFitsS0 j hj8]
  · have hj' : j - 8 < 8 := by omega
    have hidxD : dst + j = (dst + 8) + (j - 8) := by omega
    have hidxS : src + j = (src + 8) + (j - 8) := by omega
    rw [hidxD, read8_write64_byte _ _ hFitsD8 _ (j - 8) hj',
      read64_extractLsb_byte _ _ hFitsS8 (j - 8) hj', ← hidxS]

private theorem codeLoaded_write128 (e : Env) (m : Arm64.Memory) (dstBase : Nat)
    (hText : e.textBytes = 4 * words0.size)
    (hApart : ∀ p, Within dstBase 16 p → ¬image e p)
    (hFit : Fits dstBase 16) (v : BitVec 128)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords e.base words0.toList).CodeLoaded (m.write128 (addr dstBase) v) := by
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  have hNotW : ¬Within dstBase 16 (e.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hApart _ hw
    change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 68 := by
      rw [ofWords_code_length, Array.length_toList, words0_size]
    have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hcl] at hi
    have hfit : e.base.toNat + 68 ≤ 2 ^ 64 := by simpa [hcl, hb] using hLoad.2.1
    simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
    omega
  have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
  rw [hb0] at hc ⊢
  exact ⟨by rw [read8_write128_outside _ _ hFit _ _ hNotW]; exact hc.1,
    by rw [perm_write128]; exact hc.2.1,
    isLazyFree_write128_false _ _ _ _ hc.2.2⟩

private theorem codeLoaded_write8 (e : Env) (m : Arm64.Memory) (dstBase : Nat)
    (hText : e.textBytes = 4 * words0.size)
    (hApart : ¬image e (addr dstBase))
    (v : BitVec 8)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords e.base words0.toList).CodeLoaded (m.write8 (addr dstBase) v) := by
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  have hne : e.base + BitVec.ofNat 64 i ≠ addr dstBase := by
    intro heq
    apply hApart
    rw [← heq]
    change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 68 := by
      rw [ofWords_code_length, Array.length_toList, words0_size]
    have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hcl] at hi
    have hfit : e.base.toNat + 68 ≤ 2 ^ 64 := by simpa [hcl, hb] using hLoad.2.1
    simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
    omega
  have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
  rw [hb0] at hc ⊢
  exact ⟨by rw [read8_write8_ne _ _ hne]; exact hc.1,
    by rw [perm_write8]; exact hc.2.1,
    isLazyFree_write8_false _ _ _ _ hc.2.2⟩

private theorem cmp_imm_carry (x : BitVec 64) (imm12 : BitVec 12) :
    (AddWithCarry64 x (~~~(imm12.zeroExtend 64)) true).2.c =
      decide (imm12.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  simp only [↓reduceIte, BitVec.msb_eq_decide, BitVec.zeroExtend, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_not, show (1#65).toNat = 1 from rfl]
  have hx := x.isLt
  have hy : imm12.toNat < 2 ^ 12 := imm12.isLt
  rw [Nat.mod_eq_of_lt (by omega : imm12.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - imm12.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - imm12.toNat + x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - imm12.toNat + x.toNat) < 2 ^ 65)]
  by_cases hle : imm12.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem subs_imm1_res_z (x : BitVec 64) (hx : x.toNat ≥ 1) :
    (evalAddSub .W64 .SUBS x (BitVec.zeroExtend 64 (1#12 : BitVec 12)) none).1 = x - 1#64 ∧
    (evalAddSub .W64 .SUBS x (BitVec.zeroExtend 64 (1#12 : BitVec 12)) none).2 =
      some ((AddWithCarry64 x (~~~1#64) true).2) ∧
    (AddWithCarry64 x (~~~1#64) true).2.z = decide (x.toNat = 1) := by
  unfold evalAddSub
  have h1 : BitVec.zeroExtend 64 (1#12 : BitVec 12) = 1#64 := rfl
  rw [h1]
  have hres : (AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 := by
    unfold AddWithCarry64
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_not, BitVec.toNat_sub, show (1#65).toNat = 1 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - 1 < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 2 + x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 2 + x.toNat) < 2 ^ 65)]
    omega
  refine ⟨hres, rfl, ?_⟩
  unfold AddWithCarry64
  simp only [↓reduceIte]
  have hres' : (1#65 + ((~~~1#64).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - 1#64 := hres
  rw [hres']
  by_cases hx1 : x.toNat = 1
  · have hx' : x = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hx1)
    simp [hx']
  · have hne : x - 1#64 ≠ 0#64 := by
      intro h0
      have ht := congrArg BitVec.toNat h0
      have hlt := x.isLt
      simp only [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    simp [hne, hx1]

private theorem sub_imm64_eval (x : BitVec 64) :
    evalAddSub .W64 .SUB x (BitVec.zeroExtend 64 (0x40#12 : BitVec 12)) none = (x - 64#64, none) := by
  unfold evalAddSub
  have h64 : BitVec.zeroExtend 64 (0x40#12 : BitVec 12) = 64#64 := rfl
  rw [h64]
  refine Prod.ext ?_ rfl
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, show (1#65).toNat = 1 from rfl,
    show (64#64 : BitVec 64).toNat = 64 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - 64 < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 65 + x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 65 + x.toNat) < 2 ^ 65)]
  omega

private theorem writeVReg128_readReg64 (s : Arm64.State) (idx : BitVec 5) (v : BitVec 128) (r : Reg) :
    (s.writeVReg128 idx v).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem writeVReg128_readVReg128_same (s : Arm64.State) (idx : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 idx v).readVReg128 idx = v := by
  simp [Arm64.State.readVReg128, Arm64.State.writeVReg128, VRegFile.read, VRegFile.write]

private theorem writeVReg128_readVReg128_diff (s : Arm64.State) (i j : BitVec 5) (v : BitVec 128)
    (hne : j ≠ i) :
    (s.writeVReg128 i v).readVReg128 j = s.readVReg128 j := by
  simp [Arm64.State.readVReg128, Arm64.State.writeVReg128, VRegFile.read, VRegFile.write, hne]

private theorem reg_ofNat_ne_of_lt {i j : Nat} (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at ht
  exact hne ht

private theorem argReg_ne_gpr {i j : Nat} (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    argReg i ≠ .gpr (BitVec.ofNat 5 j) := by
  intro heq
  exact reg_ofNat_ne_of_lt hi hj hne (Reg.gpr.inj heq)

private theorem condHolds_ne (ps : PState) : ConditionHolds .NE ps = !ps.z := rfl
private theorem condHolds_cs (ps : PState) : ConditionHolds .CS ps = ps.c := rfl

private theorem addr_dst_ne_src_of_entry {dst src n j k : Nat}
    (hfitD : Fits dst n) (hfitS : Fits src n)
    (hord : Apart dst n src n ∨ dst ≤ src) (hj : j < k) (hk : k < n) :
    addr (src + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hs : src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
  have hd : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd] at ht
  rcases hord with (h1 | h2) | h3 <;> omega

private theorem addr_dst_ne_self_of_lt {dst n j k : Nat}
    (hfitD : Fits dst n) (hj : j < k) (hk : k < n) :
    addr (dst + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hklt : dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
  have hjlt : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hjlt] at ht
  omega

private theorem pc_add_word (base : BitVec 64) (w : Nat) :
    (base + BitVec.ofNat 64 (4 * w)) + 4#64 = base + BitVec.ofNat 64 (4 * (w + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem simd_accesses_perm (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (mem : Arm64.Memory)
    (hperm : ∀ p, mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false)
    (k : Nat) (hk : k + 64 ≤ a.n) :
    mem.canRead (addr (a.src + k)) 16 = true ∧
    mem.canRead (addr (a.src + k) + 16#64) 16 = true ∧
    mem.canRead (addr (a.src + k) + 32#64) 16 = true ∧
    mem.canRead (addr (a.src + k) + 32#64 + 16#64) 16 = true ∧
    mem.canWrite (addr (a.dst + k)) 16 = true ∧
    mem.canWrite (addr (a.dst + k) + 16#64) 16 = true ∧
    mem.canWrite (addr (a.dst + k) + 32#64) 16 = true ∧
    mem.canWrite (addr (a.dst + k) + 32#64 + 16#64) 16 = true := by
  rcases hent with ⟨hfitD, hfitS, _⟩
  have hR : ∀ off, off + 16 ≤ 64 → mem.canRead (addr (a.src + k + off)) 16 = true := by
    intro off hoff
    apply canRead16_of_canRead1
    intro j hj
    apply canRead1_of_perm_lazy (hperm _) (hlazy _)
    apply hadm.readPerm
    have hsum : a.src + k + off + j < 2 ^ 64 := by unfold Fits at hfitS; omega
    have heq : addr (a.src + k + off) + BitVec.ofNat 64 j = addr (a.src + k + off + j) :=
      addr_add_nat _ j hsum
    rw [heq]
    change Within a.src a.n (addr (a.src + k + off + j))
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
    omega
  have hW : ∀ off, off + 16 ≤ 64 → mem.canWrite (addr (a.dst + k + off)) 16 = true := by
    intro off hoff
    apply canWrite16_of_canWrite1
    intro j hj
    apply canWrite1_of_perm (hperm _)
    exact (hadm.writePerm _ (by
      have hsum : a.dst + k + off + j < 2 ^ 64 := by unfold Fits at hfitD; omega
      have heq : addr (a.dst + k + off) + BitVec.ofNat 64 j = addr (a.dst + k + off + j) :=
        addr_add_nat _ j hsum
      rw [heq]
      change Within a.dst a.n (addr (a.dst + k + off + j))
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      omega)).2
  have hs16 : addr (a.src + k) + 16#64 = addr (a.src + k + 16) :=
    addr_add_nat _ 16 (by unfold Fits at hfitS; omega)
  have hs32 : addr (a.src + k) + 32#64 = addr (a.src + k + 32) :=
    addr_add_nat _ 32 (by unfold Fits at hfitS; omega)
  have hs48 : addr (a.src + k + 32) + 16#64 = addr (a.src + k + 48) :=
    addr_add_nat _ 16 (by unfold Fits at hfitS; omega)
  have hd16 : addr (a.dst + k) + 16#64 = addr (a.dst + k + 16) :=
    addr_add_nat _ 16 (by unfold Fits at hfitD; omega)
  have hd32 : addr (a.dst + k) + 32#64 = addr (a.dst + k + 32) :=
    addr_add_nat _ 32 (by unfold Fits at hfitD; omega)
  have hd48 : addr (a.dst + k + 32) + 16#64 = addr (a.dst + k + 48) :=
    addr_add_nat _ 16 (by unfold Fits at hfitD; omega)
  refine ⟨by simpa using hR 0 (by omega), ?_, ?_, ?_, by simpa using hW 0 (by omega), ?_, ?_, ?_⟩
  · rw [hs16]; exact hR 16 (by omega)
  · rw [hs32]; exact hR 32 (by omega)
  · rw [hs32, hs48]; exact hR 48 (by omega)
  · rw [hd16]; exact hW 16 (by omega)
  · rw [hd32]; exact hW 32 (by omega)
  · rw [hd32, hd48]; exact hW 48 (by omega)

/-! ## Loop Access Specifications -/

private def evAccesses64 (dst src : Nat) : Nat → Nat → List (List DataAccess)
  | _, 0 => []
  | k, q + 1 =>
    [ [⟨false, addr (src + k), 16⟩, ⟨false, addr (src + k + 16), 16⟩],
      [⟨false, addr (src + k + 32), 16⟩, ⟨false, addr (src + k + 48), 16⟩],
      [],
      [⟨true, addr (dst + k), 16⟩, ⟨true, addr (dst + k + 16), 16⟩],
      [⟨true, addr (dst + k + 32), 16⟩, ⟨true, addr (dst + k + 48), 16⟩],
      [], [], [], [] ] ++ evAccesses64 dst src (k + 64) q

private def evAccesses1 (dst src : Nat) : Nat → Nat → List (List DataAccess)
  | _, 0 => []
  | k, r + 1 =>
    [ [⟨false, addr (src + k), 1⟩],
      [⟨true, addr (dst + k), 1⟩],
      [], [] ] ++ evAccesses1 dst src (k + 1) r

private theorem span16_within {base a n : Nat} (hfit : Fits base n)
    (hlo : base ≤ a) (hhi : a + 16 ≤ base + n)
    {p : BitVec 64} (hp : p ∈ (⟨w, addr a, 16⟩ : DataAccess).addresses) :
    Within base n p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hsum : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  have heq : addr a + BitVec.ofNat 64 j = addr (a + j) := addr_add_nat a j hsum
  rw [heq]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem span1_within {base off n : Nat} (hfit : Fits base n) (hoff : off + 1 ≤ n)
    {p : BitVec 64} (hp : p ∈ (⟨w, addr (base + off), 1⟩ : DataAccess).addresses) :
    Within base n p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hj0 : j = 0 := by omega
  subst hj0
  have hsum : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.add_zero, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem evAccesses64_within (dst src n : Nat) (hfitD : Fits dst n) (hfitS : Fits src n) :
    ∀ q k, k + 64 * q ≤ n →
      ∀ l ∈ evAccesses64 dst src k q, ∀ acc ∈ l,
        (acc.write = false → ∀ p ∈ acc.addresses, Within src n p) ∧
        (acc.write = true → ∀ p ∈ acc.addresses, Within dst n p)
  | 0, _, _, l, hl, _, _ => by simp [evAccesses64] at hl
  | q + 1, k, hle, l, hl, acc, hacc => by
    simp only [evAccesses64, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrec
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact ⟨fun _ p hp => span16_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
      · exact ⟨fun _ p hp => span16_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact ⟨fun _ p hp => span16_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
      · exact ⟨fun _ p hp => span16_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · cases hacc
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact ⟨(fun h => by cases h), fun _ p hp => span16_within hfitD (by omega) (by omega) hp⟩
      · exact ⟨(fun h => by cases h), fun _ p hp => span16_within hfitD (by omega) (by omega) hp⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact ⟨(fun h => by cases h), fun _ p hp => span16_within hfitD (by omega) (by omega) hp⟩
      · exact ⟨(fun h => by cases h), fun _ p hp => span16_within hfitD (by omega) (by omega) hp⟩
    · cases hacc
    · cases hacc
    · cases hacc
    · cases hacc
    · exact evAccesses64_within dst src n hfitD hfitS q (k + 64) (by omega) l hrec acc hacc

private theorem evAccesses1_within (dst src n : Nat) (hfitD : Fits dst n) (hfitS : Fits src n) :
    ∀ r k, k + r ≤ n →
      ∀ l ∈ evAccesses1 dst src k r, ∀ acc ∈ l,
        (acc.write = false → ∀ p ∈ acc.addresses, Within src n p) ∧
        (acc.write = true → ∀ p ∈ acc.addresses, Within dst n p)
  | 0, _, _, l, hl, _, _ => by simp [evAccesses1] at hl
  | r + 1, k, hle, l, hl, acc, hacc => by
    simp only [evAccesses1, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with (rfl | rfl | rfl | rfl) | hrec
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      subst hacc
      exact ⟨fun _ p hp => span1_within hfitS (by omega) hp, (fun h => by cases h)⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hacc
      subst hacc
      exact ⟨(fun h => by cases h), fun _ p hp => span1_within hfitD (by omega) hp⟩
    · cases hacc
    · cases hacc
    · exact evAccesses1_within dst src n hfitD hfitS r (k + 1) (by omega) l hrec acc hacc

/-! ## Loop Stepping Theorems -/

private theorem setPC_mem (st : Arm64.State) (p : BitVec 64) : (st.setPC p).mem = st.mem := rfl
private theorem setPC_status (st : Arm64.State) (p : BitVec 64) : (st.setPC p).status = st.status := rfl
private theorem setPC_sp (st : Arm64.State) (p : BitVec 64) : (st.setPC p).sp = st.sp := rfl
private theorem setPC_readReg64 (st : Arm64.State) (p : BitVec 64) (r : Reg) :
    (st.setPC p).readReg64 r = st.readReg64 r := rfl

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (heval : prog.evalInst i s = s')
    (hrest : DWalk prog mkEv 0 s' t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst heval; exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem step_tail_12 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (psrc : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 12))
    (hx1 : s.readReg64 (argReg 1) = psrc)
    (hload : e.prog.CodeLoaded s.mem)
    (hcanR : s.mem.canRead psrc 1 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 13) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      s'.readReg64 (argReg 1) = psrc + 1#64 ∧
      s'.readReg64 (argReg 3) = (s.mem.read8 psrc).zeroExtend 64 ∧
      (∀ r, r ≠ .gpr 1#5 → r ≠ .gpr 3#5 → s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [⟨false, psrc, 1⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf12 : e.prog.fetchMem s.mem s.pc = some i12 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨12, by decide⟩).trans (by simp [dec12])
  have hsp12 : checkAddrSPAligned s (.PostIndex (.gpr 1#5) 1#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have heval12 : e.prog.evalInst i12 s =
      ((s.writeReg64 (.gpr 1#5) (psrc + 1#64)).writeReg .W32 (.gpr 3#5)
        ((s.mem.read8 psrc).zeroExtend 64)).advancePC := by
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i12, execLdr, evalAddrMode]
    simp only [hsp12, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx1', hcanR, MemWidth.bytes]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i12 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i12 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf12 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval12]; exact hrun
  · rw [hs'_eq, heval12]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 12
  · rw [hs'_eq, heval12]; rfl
  · rw [hs'_eq, heval12]; rfl
  · rw [hs'_eq, heval12]
    change (((s.writeReg64 (.gpr 1#5) (psrc + 1#64)).writeReg64 (.gpr 3#5) _).readReg64 (.gpr 1#5)) = _
    rw [writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide), writeReg64_readReg64_same _ 1#5 (by decide)]
  · rw [hs'_eq, heval12]
    change (((s.writeReg64 (.gpr 1#5) _).writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5)) = _
    rw [writeReg64_readReg64_same _ 3#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend]
  · intro r hr1 hr3
    rw [hs'_eq, heval12]
    cases r with
    | gpr reg =>
      have hr1' : reg ≠ 1#5 := fun h => hr1 (congrArg Reg.gpr h)
      have hr3' : reg ≠ 3#5 := fun h => hr3 (congrArg Reg.gpr h)
      simp only [Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 3#5 reg _ hr3').trans
        (writeReg64_readReg64_diff _ 1#5 reg _ hr1')
    | sp => rfl
    | xzr => rfl
  · rw [hmk]
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    simp [mkEv, dataAccesses, evalAddrMode, hx1', Arm64.MemWidth.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_tail_13 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (pdst : BitVec 64) (v : BitVec 8)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 13))
    (hx0 : s.readReg64 (argReg 0) = pdst)
    (hx3 : s.readReg64 (argReg 3) = v.zeroExtend 64)
    (hload : e.prog.CodeLoaded s.mem)
    (hcanW : s.mem.canWrite pdst 1 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 14) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem.write8 pdst v ∧
      s'.readReg64 (argReg 0) = pdst + 1#64 ∧
      (∀ r, r ≠ .gpr 0#5 → s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [⟨true, pdst, 1⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf13 : e.prog.fetchMem s.mem s.pc = some i13 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨13, by decide⟩).trans (by simp [dec13])
  have hsp13 : checkAddrSPAligned s (.PostIndex (.gpr 0#5) 1#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have htr : (v.zeroExtend 64).truncate 8 = v := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
  have heval13 : e.prog.evalInst i13 s =
      ((s.setMem (s.mem.write8 pdst v)).writeReg64 (.gpr 0#5) (pdst + 1#64)).advancePC := by
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    have hx3' : s.readReg64 (.gpr 3#5) = v.zeroExtend 64 := hx3
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i13, execStr, evalAddrMode,
      Arm64.Memory.writeSized]
    simp only [hsp13, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx0', hcanW,
      hx3', htr, MemWidth.bytes]
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i13 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i13 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf13 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval13]; exact hrun
  · rw [hs'_eq, heval13]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 13
  · rw [hs'_eq, heval13]; rfl
  · rw [hs'_eq, heval13]; rfl
  · rw [hs'_eq, heval13]
    change (((s.setMem _).writeReg64 (.gpr 0#5) _).readReg64 (.gpr 0#5)) = _
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  · intro r hr0
    rw [hs'_eq, heval13]
    cases r with
    | gpr reg =>
      have hr0' : reg ≠ 0#5 := fun h => hr0 (congrArg Reg.gpr h)
      exact writeReg64_readReg64_diff _ 0#5 reg _ hr0'
    | sp => rfl
    | xzr => rfl
  · rw [hmk]
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    simp [mkEv, dataAccesses, evalAddrMode, hx0', Arm64.MemWidth.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_tail_14 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (rem : Nat) (hrem : rem ≥ 1) (hrem_lt : rem < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 14))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 15) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      s'.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 1) ∧
      (∀ r, r ≠ .gpr 2#5 → s'.readReg64 r = s.readReg64 r) ∧
      s'.pstate.z = decide (rem = 1) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf14 : e.prog.fetchMem s.mem s.pc = some i14 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨14, by decide⟩).trans (by simp [dec14])
  have hsub := subs_imm1_res_z (BitVec.ofNat 64 rem) (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]; exact hrem)
  have heval14 : e.prog.evalInst i14 s =
      ((s.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (rem - 1))).setPState
        (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~1#64) true).2).advancePC := by
    have hx2_eq : s.readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 rem := hx2
    have hres_eq : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, hx2_eq,
      Bool.false_eq_true, ite_false, hsub.1, hsub.2.1, hres_eq]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i14 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i14 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf14 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval14]; exact hrun
  · rw [hs'_eq, heval14]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 14
  · rw [hs'_eq, heval14]; rfl
  · rw [hs'_eq, heval14]; rfl
  · rw [hs'_eq, heval14]
    have adv_read : ∀ (st : Arm64.State) reg, st.advancePC.readReg64 reg = st.readReg64 reg := fun _ _ => rfl
    have setp_read : ∀ (st : Arm64.State) ps reg, (st.setPState ps).readReg64 reg = st.readReg64 reg := fun _ _ _ => rfl
    change (((s.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (rem - 1))).setPState _).advancePC.readReg64 (.gpr 2#5)) = _
    rw [adv_read, setp_read]
    exact writeReg64_readReg64_same _ 2#5 (by decide) _
  · intro r hr2
    rw [hs'_eq, heval14]
    cases r with
    | gpr reg =>
      have hr2' : reg ≠ 2#5 := fun h => hr2 (congrArg Reg.gpr h)
      exact writeReg64_readReg64_diff _ 2#5 reg _ hr2'
    | sp => rfl
    | xzr => rfl
  · rw [hs'_eq, heval14]
    show (AddWithCarry64 (BitVec.ofNat 64 rem) (~~~1#64) true).2.z = decide (rem = 1)
    rw [hsub.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
  · rw [hmk]; rfl
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_tail_15 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (rem : Nat)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 15))
    (hz : s.pstate.z = decide (rem = 1))
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = (if rem = 1 then e.base + BitVec.ofNat 64 (4 * 16)
               else e.base + BitVec.ofNat 64 (4 * 12)) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf15 : e.prog.fetchMem s.mem s.pc = some i15 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨15, by decide⟩).trans (by simp [dec15])
  by_cases h1 : rem = 1
  · have heval : e.prog.evalInst i15 s = s.advancePC := by
      dsimp only [Arm64.Program.evalInst, execInstWithSvc, i15]
      rw [condHolds_ne, hz, h1]; rfl
    obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = s.advancePC := ⟨_, rfl⟩
    refine ⟨s', e.mkEvent i15 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t evs' hw; rw [← heval] at hs'_eq; rw [hs'_eq] at hw
      exact dwalk_flat_step hrun hf15 rfl rfl hw
    · rw [hs'_eq]; exact hrun
    · rw [hs'_eq]; simp only [h1, ite_true]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 15
    · rw [hs'_eq]; rfl
    · rw [hs'_eq]; rfl
    · intro _; rw [hs'_eq]; rfl
    · rw [hmk]; rfl
    · rw [hmk]; exact ⟨rfl, rfl⟩
  · have heval : e.prog.evalInst i15 s = s.setPC (s.pc + 0xfffffffffffffff4#64) := by
      dsimp only [Arm64.Program.evalInst, execInstWithSvc, i15]
      rw [condHolds_ne, hz]
      simp only [h1, decide_false, Bool.not_false, ite_true]
    obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = s.setPC (s.pc + 0xfffffffffffffff4#64) := ⟨_, rfl⟩
    refine ⟨s', e.mkEvent i15 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t evs' hw; rw [← heval] at hs'_eq; rw [hs'_eq] at hw
      exact dwalk_flat_step hrun hf15 rfl rfl hw
    · rw [hs'_eq, setPC_status]; exact hrun
    · rw [hs'_eq]; simp only [h1, ite_false]; show s.pc + 0xfffffffffffffff4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
    · rw [hs'_eq, setPC_sp]
    · rw [hs'_eq, setPC_mem]
    · intro r; rw [hs'_eq, setPC_readReg64]
    · rw [hmk]; rfl
    · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem tail_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (k rem : Nat) (hk : k + rem = a.n) (hrem : rem ≥ 1) (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 12))
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (argReg 0) = addr (a.dst + k))
    (hx1 : s.readReg64 (argReg 1) = addr (a.src + k))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hsaved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s.readReg64 (argReg idx) = e.state.readReg64 (argReg idx))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hload : e.prog.CodeLoaded s.mem)
    (hperm : ∀ p, s.mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)
    (hcopied : ∀ j < k, s.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read8 p = m p) :
    ∃ s' evsStep,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' →
        DWalk e.prog e.mkEvent 0 s t (evsStep ++ evs')) ∧
      s'.status = .Running ∧
      s'.pc = (if rem = 1 then e.base + BitVec.ofNat 64 (4 * 16)
               else e.base + BitVec.ofNat 64 (4 * 12)) ∧
      s'.sp = e.state.sp ∧
      s'.readReg64 (argReg 0) = addr (a.dst + (k + 1)) ∧
      s'.readReg64 (argReg 1) = addr (a.src + (k + 1)) ∧
      s'.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 1) ∧
      s'.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s'.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      e.prog.CodeLoaded s'.mem ∧
      (∀ p, s'.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s'.mem.isLazyFree p = false) ∧
      (∀ j < k + 1, s'.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
      (∀ p, (∀ j < k + 1, p ≠ addr (a.dst + j)) → s'.mem.read8 p = m p) ∧
      evsStep.map Event.accesses =
        [ [⟨false, addr (a.src + k), 1⟩], [⟨true, addr (a.dst + k), 1⟩], [], [] ] ∧
      (∀ ev ∈ evsStep, ev.low = e.state.sp ∧ ev.target = none) ∧
      evsStep.length = 4 := by
  rcases hent with ⟨hfitD, hfitS, hord⟩
  have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList])
  have hrem_lt : rem < 2 ^ 64 := by omega
  have hk_lt : k < a.n := by omega
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have htext : e.textBytes = 4 * words0.size := hfix.2.1
  have hcanR : s.mem.canRead (addr (a.src + k)) 1 = true := by
    apply canRead1_of_perm_lazy (hperm _) (hlazy _)
    apply hadm.readPerm
    have hsum' : a.src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
    change Within a.src a.n (addr (a.src + k))
    unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum']; omega
  obtain ⟨s13, ev12, hw12, hs13_run, hs13_pc, hs13_sp, hs13_mem, hs13_x1_raw, hs13_x3_raw,
      hs13_other, hev12_acc, hev12_low, hev12_tgt⟩ :=
    step_tail_12 e hfix s (addr (a.src + k)) hrun hpc hx1 hload hcanR
  have hs13_sp' : s13.sp = e.state.sp := hs13_sp.trans hsp
  have hs13_x0 : s13.readReg64 (argReg 0) = addr (a.dst + k) :=
    (hs13_other (.gpr 0#5) (by decide) (by decide)).trans hx0
  have hs13_x1 : s13.readReg64 (argReg 1) = addr (a.src + (k + 1)) := by
    rw [hs13_x1_raw]; change BitVec.ofNat 64 (a.src + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.src + (k + 1))
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have hs13_x2 : s13.readReg64 (argReg 2) = BitVec.ofNat 64 rem :=
    (hs13_other (.gpr 2#5) (by decide) (by decide)).trans hx2
  have hs13_x3 : s13.readReg64 (argReg 3) = (m (addr (a.src + k))).zeroExtend 64 := by
    rw [hs13_x3_raw, hrest _ (fun j hj => addr_dst_ne_src_of_entry hfitD hfitS hord hj hk_lt)]
  have hs13_x30 : s13.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs13_other (.gpr 30#5) (by decide) (by decide)).trans hx30
  have hs13_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s13.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
    fun idx h1 h2 => (hs13_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))
      (argReg_ne_gpr (by omega) (by decide) (by omega))).trans (hsaved idx h1 h2)
  have hs13_x18 : s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs13_other (.gpr 18#5) (by decide) (by decide)).trans hx18
  have hcanW : s13.mem.canWrite (addr (a.dst + k)) 1 = true := by
    rw [hs13_mem]
    apply canWrite1_of_perm (hperm _)
    exact (hadm.writePerm _ (by
      have hsum' : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
      change Within a.dst a.n (addr (a.dst + k))
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum']; omega)).2
  obtain ⟨s14, ev13, hw13, hs14_run, hs14_pc, hs14_sp, hs14_mem_raw, hs14_x0_raw, hs14_other,
      hev13_acc, hev13_low, hev13_tgt⟩ :=
    step_tail_13 e hfix s13 (addr (a.dst + k)) (m (addr (a.src + k)))
      hs13_run hs13_pc hs13_x0 hs13_x3 (hs13_mem ▸ hload) hcanW
  have hs14_mem : s14.mem = s.mem.write8 (addr (a.dst + k)) (m (addr (a.src + k))) :=
    hs14_mem_raw.trans (by rw [hs13_mem])
  have hs14_sp' : s14.sp = e.state.sp := hs14_sp.trans hs13_sp'
  have hs14_load : e.prog.CodeLoaded s14.mem := by
    rw [hprog, hs14_mem]
    apply codeLoaded_write8 e s.mem (a.dst + k) htext _ _ (hprog ▸ hload)
    apply hadm.dataApart
    have hsum' : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
    change Within a.dst a.n (addr (a.dst + k))
    unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum']; omega
  have hs14_perm : ∀ p, s14.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs14_mem, perm_write8]; exact hperm p
  have hs14_lazy : ∀ p, e.state.mem.isLazyFree p = false → s14.mem.isLazyFree p = false := fun p hp => by
    rw [hs14_mem]; exact isLazyFree_write8_false _ _ _ _ (hlazy p hp)
  have hs14_x0 : s14.readReg64 (argReg 0) = addr (a.dst + (k + 1)) := by
    rw [hs14_x0_raw]; change BitVec.ofNat 64 (a.dst + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.dst + (k + 1))
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have hs14_x1 : s14.readReg64 (argReg 1) = addr (a.src + (k + 1)) :=
    (hs14_other (.gpr 1#5) (by decide)).trans hs13_x1
  have hs14_x2 : s14.readReg64 (argReg 2) = BitVec.ofNat 64 rem :=
    (hs14_other (.gpr 2#5) (by decide)).trans hs13_x2
  have hs14_x30 : s14.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs14_other (.gpr 30#5) (by decide)).trans hs13_x30
  have hs14_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s14.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
    fun idx h1 h2 => (hs14_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))).trans
      (hs13_saved idx h1 h2)
  have hs14_x18 : s14.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs14_other (.gpr 18#5) (by decide)).trans hs13_x18
  obtain ⟨s15, ev14, hw14, hs15_run, hs15_pc, hs15_sp, hs15_mem, hs15_x2, hs15_other, hs15_z,
      hev14_acc, hev14_low, hev14_tgt⟩ :=
    step_tail_14 e hfix s14 rem hrem hrem_lt hs14_run hs14_pc hs14_x2 hs14_load
  have hs15_sp' : s15.sp = e.state.sp := hs15_sp.trans hs14_sp'
  have hs15_x0 : s15.readReg64 (argReg 0) = addr (a.dst + (k + 1)) :=
    (hs15_other (.gpr 0#5) (by decide)).trans hs14_x0
  have hs15_x1 : s15.readReg64 (argReg 1) = addr (a.src + (k + 1)) :=
    (hs15_other (.gpr 1#5) (by decide)).trans hs14_x1
  have hs15_x30 : s15.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs15_other (.gpr 30#5) (by decide)).trans hs14_x30
  have hs15_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s15.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
    fun idx h1 h2 => (hs15_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))).trans
      (hs14_saved idx h1 h2)
  have hs15_x18 : s15.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs15_other (.gpr 18#5) (by decide)).trans hs14_x18
  obtain ⟨s16, ev15, hw15, hs16_run, hs16_pc, hs16_sp, hs16_mem, hs16_reg,
      hev15_acc, hev15_low, hev15_tgt⟩ :=
    step_tail_15 e hfix s15 rem hs15_run hs15_pc hs15_z (hs15_mem ▸ hs14_load)
  have hs16_mem' : s16.mem = s14.mem := hs16_mem.trans hs15_mem
  have hs16_copied : ∀ j < k + 1, s16.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j)) := by
    intro j hj
    rw [hs16_mem', hs14_mem]
    by_cases hjk : j = k
    · subst hjk; exact read8_write8_eq _ _ _
    · have hj' : j < k := by omega
      rw [read8_write8_ne _ _ (addr_dst_ne_self_of_lt hfitD hj' hk_lt).symm]
      exact hcopied j hj'
  have hs16_rest : ∀ p, (∀ j < k + 1, p ≠ addr (a.dst + j)) → s16.mem.read8 p = m p := by
    intro p hp
    rw [hs16_mem', hs14_mem, read8_write8_ne _ _ (hp k (by omega))]
    exact hrest p (fun j hj => hp j (by omega))
  refine ⟨s16, [ev12, ev13, ev14, ev15], ?_,
    hs16_run, hs16_pc, hs16_sp.trans hs15_sp',
    (hs16_reg (argReg 0)).trans hs15_x0,
    (hs16_reg (argReg 1)).trans hs15_x1,
    (hs16_reg (argReg 2)).trans hs15_x2,
    (hs16_reg (argReg 30)).trans hs15_x30,
    fun idx h1 h2 => (hs16_reg (argReg idx)).trans (hs15_saved idx h1 h2),
    (hs16_reg (argReg 18)).trans hs15_x18,
    hs16_mem' ▸ hs14_load,
    fun p => by rw [hs16_mem']; exact hs14_perm p,
    fun p hp => by rw [hs16_mem']; exact hs14_lazy p hp,
    hs16_copied, hs16_rest, by simp [hev12_acc, hev13_acc, hev14_acc, hev15_acc], ?_, rfl⟩
  · intro t evs' hwalk
    exact hw12 t _ (hw13 t _ (hw14 t _ (hw15 t _ hwalk)))
  · intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · exact ⟨hev12_low.trans hsp, hev12_tgt⟩
    · exact ⟨hev13_low.trans hs13_sp', hev13_tgt⟩
    · exact ⟨hev14_low.trans hs14_sp', hev14_tgt⟩
    · exact ⟨hev15_low.trans hs15_sp', hev15_tgt⟩

private theorem tail_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m) :
    ∀ (r' k : Nat), k + (r' + 1) = a.n → ∀ (s : Arm64.State),
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 12) →
      s.sp = e.state.sp →
      s.readReg64 (argReg 0) = addr (a.dst + k) →
      s.readReg64 (argReg 1) = addr (a.src + k) →
      s.readReg64 (argReg 2) = BitVec.ofNat 64 (r' + 1) →
      s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      e.prog.CodeLoaded s.mem →
      (∀ p, s.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      (∀ j < k, s.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read8 p = m p) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ idx, 19 ≤ idx → idx ≤ 29 → f.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        (∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        evs.map Event.accesses = evAccesses1 a.dst a.src k (r' + 1) ++ [[]] ∧
        evs.length = 4 * (r' + 1) + 1 := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  intro r'
  induction r' with
  | zero =>
    intro k hsum s hrun hpc hsp hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    obtain ⟨s', evsStep, hwalk, hs'_run, hs'_pc, hs'_sp, _, _, _, hs'_x30, hs'_saved, hs'_x18,
        hs'_load, _, _, hs'_copied, hs'_rest, hacc, hlow, hlen⟩ :=
      tail_step e m a hent hfix hadm k 1 hsum (by omega) s hrun hpc hsp hx0 hx1 hx2
        hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    have hs'_pc16 : s'.pc = e.base + BitVec.ofNat 64 (4 * 16) := by simpa using hs'_pc
    have hfitD : Fits a.dst a.n := hent.1
    have hf16 : e.prog.fetchMem s'.mem s'.pc = some i16 := by
      rw [hprog, hs'_pc16]
      exact (fetch_word_at e.base words0 s'.mem (hprog ▸ hs'_load) ⟨16, by decide⟩).trans (by simp [dec16])
    let f := e.prog.evalInst i16 s'
    have hf_run : f.status = .Running := hs'_run
    have hf_mem : f.mem = s'.mem := by
      dsimp [f, i16, Arm64.Program.evalInst, execInstWithSvc]; rfl
    have hf_pc : f.pc = ret e := by
      dsimp [f, i16, Arm64.Program.evalInst, execInstWithSvc]; exact hs'_x30
    refine ⟨f, evsStep ++ [e.mkEvent i16 s'], hwalk _ _ (DWalk.last hs'_run hf16 rfl hf_run),
      hf_run, hf_pc, hs'_sp, hs'_saved, hs'_x18,
      by simpa [hf_mem, show k + 1 = a.n by omega] using hs'_copied, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hf_mem]
      apply hs'_rest p
      intro j hj heq
      apply hp
      rw [heq]
      have hjlt : a.dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
      change a.dst ≤ (addr (a.dst + j)).toNat ∧ (addr (a.dst + j)).toNat < a.dst + a.n
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt]
      omega
    · intro ev hev
      simp only [List.mem_append, List.mem_singleton] at hev
      rcases hev with hev' | rfl
      · exact hlow ev hev'
      · rw [hmk]; exact ⟨hs'_sp, rfl⟩
    · have hev16 : (e.mkEvent i16 s').accesses = [] := by rw [hmk]; rfl
      simp only [List.map_append, List.map_singleton, hev16, hacc, evAccesses1, List.append_nil]
    · simp [hlen]
  | succ r' ih =>
    intro k hsum s hrun hpc hsp hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    obtain ⟨s', evsStep, hwalk, hs'_run, hs'_pc, hs'_sp, hs'_x0, hs'_x1, hs'_x2, hs'_x30,
        hs'_saved, hs'_x18, hs'_load, hs'_perm, hs'_lazy, hs'_copied, hs'_rest, hacc, hlow, hlen⟩ :=
      tail_step e m a hent hfix hadm k (r' + 2) hsum (by omega) s hrun hpc hsp hx0 hx1 hx2
        hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    have hs'_pc12 : s'.pc = e.base + BitVec.ofNat 64 (4 * 12) := by simpa using hs'_pc
    have hs'_x2' : s'.readReg64 (argReg 2) = BitVec.ofNat 64 (r' + 1) := by simpa using hs'_x2
    obtain ⟨f, evs', hwalk', hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_copied, hf_rest,
        hevs_low, hevs_acc, hevs_len⟩ :=
      ih (k + 1) (by omega) s' hs'_run hs'_pc12 hs'_sp hs'_x0 hs'_x1 hs'_x2' hs'_x30 hs'_saved
        hs'_x18 hs'_load hs'_perm hs'_lazy hs'_copied hs'_rest
    refine ⟨f, evsStep ++ evs', hwalk f evs' hwalk', hf_run, hf_pc, hf_sp, hf_saved, hf_x18,
      hf_copied, hf_rest, ?_, ?_, ?_⟩
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hlow ev h1
      · exact hevs_low ev h2
    · simp only [List.map_append, hacc, hevs_acc, evAccesses1, List.append_assoc]
    · simp [hlen, hevs_len]; omega

private theorem step_simd_2 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (psrc : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 2))
    (hx1 : s.readReg64 (argReg 1) = psrc)
    (hload : e.prog.CodeLoaded s.mem)
    (hr0 : s.mem.canRead psrc 16 = true)
    (hr16 : s.mem.canRead (psrc + 16#64) 16 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 3) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      s'.readVReg128 0#5 = s.mem.read128 psrc ∧
      s'.readVReg128 1#5 = s.mem.read128 (psrc + 16#64) ∧
      ev.accesses = [⟨false, psrc, 16⟩, ⟨false, psrc + 16#64, 16⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf2 : e.prog.fetchMem s.mem s.pc = some i2 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨2, by decide⟩).trans (by simp [dec2])
  have hsp2 : checkAddrSPAligned s (.Offset (.gpr 1#5) 0#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hrds128 : ∀ (mem : Arm64.Memory) p, mem.readSimdSized .Q128 p = mem.read128 p := fun _ _ => rfl
  have heval2 : e.prog.evalInst i2 s =
      ((s.writeVReg128 0#5 (s.mem.read128 psrc)).writeVReg128 1#5
        (s.mem.read128 (psrc + 16#64))).advancePC := by
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, evalAddrMode]
    simp only [hsp2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx1', BitVec.add_zero,
      hr0, hr16, Bool.and_self, hrds128, SimdMemSize.bytes]
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i2 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i2 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf2 rfl rfl hs'_eq.symm hw
  · show s'.status = .Running; rw [hs'_eq, heval2]; exact hrun
  · show s'.pc = _; rw [hs'_eq, heval2]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 2
  · show s'.sp = _; rw [hs'_eq, heval2]; rfl
  · show s'.mem = _; rw [hs'_eq, heval2]; rfl
  · intro r; show s'.readReg64 r = _; rw [hs'_eq, heval2]
    have adv_read : ∀ (st : Arm64.State) reg, st.advancePC.readReg64 reg = st.readReg64 reg := fun _ _ => rfl
    rw [adv_read, writeVReg128_readReg64, writeVReg128_readReg64]
  · show s'.readVReg128 0#5 = _; rw [hs'_eq, heval2]
    change ((s.writeVReg128 0#5 _).writeVReg128 1#5 _).readVReg128 0#5 = _
    rw [writeVReg128_readVReg128_diff _ 1#5 0#5 _ (by decide), writeVReg128_readVReg128_same]
  · show s'.readVReg128 1#5 = _; rw [hs'_eq, heval2]
    change ((s.writeVReg128 0#5 _).writeVReg128 1#5 _).readVReg128 1#5 = _
    rw [writeVReg128_readVReg128_same]
  · rw [hmk]
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    simp [mkEv, dataAccesses, evalAddrMode, hx1', Arm64.SimdMemSize.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_3 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (psrc : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 3))
    (hx1 : s.readReg64 (argReg 1) = psrc)
    (hload : e.prog.CodeLoaded s.mem)
    (hr32 : s.mem.canRead (psrc + 32#64) 16 = true)
    (hr48 : s.mem.canRead (psrc + 32#64 + 16#64) 16 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 4) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      s'.readVReg128 0#5 = s.readVReg128 0#5 ∧
      s'.readVReg128 1#5 = s.readVReg128 1#5 ∧
      s'.readVReg128 2#5 = s.mem.read128 (psrc + 32#64) ∧
      s'.readVReg128 3#5 = s.mem.read128 (psrc + 32#64 + 16#64) ∧
      ev.accesses = [⟨false, psrc + 32#64, 16⟩, ⟨false, psrc + 32#64 + 16#64, 16⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf3 : e.prog.fetchMem s.mem s.pc = some i3 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨3, by decide⟩).trans (by simp [dec3])
  have hsp3 : checkAddrSPAligned s (.Offset (.gpr 1#5) 0x20#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hrds128 : ∀ (mem : Arm64.Memory) p, mem.readSimdSized .Q128 p = mem.read128 p := fun _ _ => rfl
  have heval3 : e.prog.evalInst i3 s =
      ((s.writeVReg128 2#5 (s.mem.read128 (psrc + 32#64))).writeVReg128 3#5
        (s.mem.read128 (psrc + 32#64 + 16#64))).advancePC := by
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    have h32 : (0x20#64 : BitVec 64) = 32#64 := rfl
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, evalAddrMode]
    simp only [hsp3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx1',
      hr32, hr48, Bool.and_self, hrds128, SimdMemSize.bytes]
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i3 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i3 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf3 rfl rfl hs'_eq.symm hw
  · show s'.status = .Running; rw [hs'_eq, heval3]; exact hrun
  · show s'.pc = _; rw [hs'_eq, heval3]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 3
  · show s'.sp = _; rw [hs'_eq, heval3]; rfl
  · show s'.mem = _; rw [hs'_eq, heval3]; rfl
  · intro r; show s'.readReg64 r = _; rw [hs'_eq, heval3]
    have adv_read : ∀ (st : Arm64.State) reg, st.advancePC.readReg64 reg = st.readReg64 reg := fun _ _ => rfl
    rw [adv_read, writeVReg128_readReg64, writeVReg128_readReg64]
  · show s'.readVReg128 0#5 = _; rw [hs'_eq, heval3]
    change ((s.writeVReg128 2#5 _).writeVReg128 3#5 _).readVReg128 0#5 = _
    rw [writeVReg128_readVReg128_diff _ 3#5 0#5 _ (by decide), writeVReg128_readVReg128_diff _ 2#5 0#5 _ (by decide)]
  · show s'.readVReg128 1#5 = _; rw [hs'_eq, heval3]
    change ((s.writeVReg128 2#5 _).writeVReg128 3#5 _).readVReg128 1#5 = _
    rw [writeVReg128_readVReg128_diff _ 3#5 1#5 _ (by decide), writeVReg128_readVReg128_diff _ 2#5 1#5 _ (by decide)]
  · show s'.readVReg128 2#5 = _; rw [hs'_eq, heval3]
    change ((s.writeVReg128 2#5 _).writeVReg128 3#5 _).readVReg128 2#5 = _
    rw [writeVReg128_readVReg128_diff _ 3#5 2#5 _ (by decide), writeVReg128_readVReg128_same]
  · show s'.readVReg128 3#5 = _; rw [hs'_eq, heval3]
    change ((s.writeVReg128 2#5 _).writeVReg128 3#5 _).readVReg128 3#5 = _
    rw [writeVReg128_readVReg128_same]
  · rw [hmk]
    have hx1' : s.readReg64 (.gpr 1#5) = psrc := hx1
    have h32 : (0x20#64 : BitVec 64) = 32#64 := rfl
    simp [mkEv, dataAccesses, evalAddrMode, hx1', Arm64.SimdMemSize.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_4 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (psrc : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 4))
    (hx1 : s.readReg64 (argReg 1) = psrc)
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 5) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      s'.readReg64 (argReg 1) = psrc + 64#64 ∧
      (∀ r, r ≠ .gpr 1#5 → s'.readReg64 r = s.readReg64 r) ∧
      (∀ v, s'.readVReg128 v = s.readVReg128 v) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf4 : e.prog.fetchMem s.mem s.pc = some i4 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨4, by decide⟩).trans (by simp [dec4])
  have heval4 : e.prog.evalInst i4 s = (s.writeReg64 (.gpr 1#5) (psrc + 64#64)).advancePC := by
    have hx1' : s.readReg .W64 (.gpr 1#5) = psrc := hx1
    have h40 : (0x40#12 : BitVec 12).zeroExtend 64 = 64#64 := rfl
    simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, hx1', h40,
      evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i4 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i4 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf4 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval4]; exact hrun
  · rw [hs'_eq, heval4]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 4
  · rw [hs'_eq, heval4]; rfl
  · rw [hs'_eq, heval4]; rfl
  · rw [hs'_eq, heval4]
    change (s.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 1#5) = _
    exact writeReg64_readReg64_same _ 1#5 (by decide) _
  · intro r hr1; rw [hs'_eq, heval4]
    cases r with
    | gpr reg =>
      have hr1' : reg ≠ 1#5 := fun h => hr1 (congrArg Reg.gpr h)
      exact writeReg64_readReg64_diff _ 1#5 reg _ hr1'
    | sp => rfl
    | xzr => rfl
  · intro v; rw [hs'_eq, heval4]; rfl
  · rw [hmk]; rfl
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_5 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (pdst : BitVec 64) (v0 v1 : BitVec 128)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 5))
    (hx0 : s.readReg64 (argReg 0) = pdst)
    (hv0 : s.readVReg128 0#5 = v0)
    (hv1 : s.readVReg128 1#5 = v1)
    (hload : e.prog.CodeLoaded s.mem)
    (hw0 : s.mem.canWrite pdst 16 = true)
    (hw16 : s.mem.canWrite (pdst + 16#64) 16 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 6) ∧
      s'.sp = s.sp ∧
      s'.mem = (s.mem.write128 pdst v0).write128 (pdst + 16#64) v1 ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      (∀ v, s'.readVReg128 v = s.readVReg128 v) ∧
      ev.accesses = [⟨true, pdst, 16⟩, ⟨true, pdst + 16#64, 16⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf5 : e.prog.fetchMem s.mem s.pc = some i5 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨5, by decide⟩).trans (by simp [dec5])
  have hsp5 : checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hwrs128 : ∀ (mem : Arm64.Memory) p v, mem.writeSimdSized .Q128 p v = mem.write128 p v := fun _ _ _ => rfl
  have heval5 : e.prog.evalInst i5 s =
      (s.setMem ((s.mem.write128 pdst v0).write128 (pdst + 16#64) v1)).advancePC := by
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, evalAddrMode]
    simp only [hsp5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx0', BitVec.add_zero,
      hw0, hw16, Bool.and_self, hv0, hv1, hwrs128, SimdMemSize.bytes]
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i5 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i5 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf5 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval5]; exact hrun
  · rw [hs'_eq, heval5]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 5
  · rw [hs'_eq, heval5]; rfl
  · rw [hs'_eq, heval5]; rfl
  · intro r; rw [hs'_eq, heval5]; rfl
  · intro v; rw [hs'_eq, heval5]; rfl
  · rw [hmk]
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    simp [mkEv, dataAccesses, evalAddrMode, hx0', Arm64.SimdMemSize.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_6 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (pdst : BitVec 64) (v2 v3 : BitVec 128)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 6))
    (hx0 : s.readReg64 (argReg 0) = pdst)
    (hv2 : s.readVReg128 2#5 = v2)
    (hv3 : s.readVReg128 3#5 = v3)
    (hload : e.prog.CodeLoaded s.mem)
    (hw32 : s.mem.canWrite (pdst + 32#64) 16 = true)
    (hw48 : s.mem.canWrite (pdst + 32#64 + 16#64) 16 = true) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 7) ∧
      s'.sp = s.sp ∧
      s'.mem = (s.mem.write128 (pdst + 32#64) v2).write128 (pdst + 32#64 + 16#64) v3 ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [⟨true, pdst + 32#64, 16⟩, ⟨true, pdst + 32#64 + 16#64, 16⟩] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf6 : e.prog.fetchMem s.mem s.pc = some i6 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨6, by decide⟩).trans (by simp [dec6])
  have hsp6 : checkAddrSPAligned s (.Offset (.gpr 0#5) 0x20#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hwrs128 : ∀ (mem : Arm64.Memory) p v, mem.writeSimdSized .Q128 p v = mem.write128 p v := fun _ _ _ => rfl
  have heval6 : e.prog.evalInst i6 s =
      (s.setMem ((s.mem.write128 (pdst + 32#64) v2).write128 (pdst + 32#64 + 16#64) v3)).advancePC := by
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    have h32 : (0x20#64 : BitVec 64) = 32#64 := rfl
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6, evalAddrMode]
    simp only [hsp6, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx0',
      hw32, hw48, Bool.and_self, hv2, hv3, hwrs128, SimdMemSize.bytes]
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i6 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i6 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf6 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval6]; exact hrun
  · rw [hs'_eq, heval6]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 6
  · rw [hs'_eq, heval6]; rfl
  · rw [hs'_eq, heval6]; rfl
  · intro r; rw [hs'_eq, heval6]; rfl
  · rw [hmk]
    have hx0' : s.readReg64 (.gpr 0#5) = pdst := hx0
    have h32 : (0x20#64 : BitVec 64) = 32#64 := rfl
    simp [mkEv, dataAccesses, evalAddrMode, hx0', Arm64.SimdMemSize.bytes]
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_7 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (pdst : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 7))
    (hx0 : s.readReg64 (argReg 0) = pdst)
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 8) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      s'.readReg64 (argReg 0) = pdst + 64#64 ∧
      (∀ r, r ≠ .gpr 0#5 → s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf7 : e.prog.fetchMem s.mem s.pc = some i7 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨7, by decide⟩).trans (by simp [dec7])
  have heval7 : e.prog.evalInst i7 s = (s.writeReg64 (.gpr 0#5) (pdst + 64#64)).advancePC := by
    have hx0' : s.readReg .W64 (.gpr 0#5) = pdst := hx0
    have h40 : (0x40#12 : BitVec 12).zeroExtend 64 = 64#64 := rfl
    simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, hx0', h40,
      evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i7 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i7 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf7 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval7]; exact hrun
  · rw [hs'_eq, heval7]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 7
  · rw [hs'_eq, heval7]; rfl
  · rw [hs'_eq, heval7]; rfl
  · rw [hs'_eq, heval7]
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 0#5) = _
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  · intro r hr0; rw [hs'_eq, heval7]
    cases r with
    | gpr reg =>
      have hr0' : reg ≠ 0#5 := fun h => hr0 (congrArg Reg.gpr h)
      exact writeReg64_readReg64_diff _ 0#5 reg _ hr0'
    | sp => rfl
    | xzr => rfl
  · rw [hmk]; rfl
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_8 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (rem : Nat) (hrem : rem ≥ 64) (hrem_lt : rem < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 8))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 9) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      s'.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 64) ∧
      (∀ r, r ≠ .gpr 2#5 → s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf8 : e.prog.fetchMem s.mem s.pc = some i8 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨8, by decide⟩).trans (by simp [dec8])
  have heval8 : e.prog.evalInst i8 s = (s.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (rem - 64))).advancePC := by
    have hx2' : s.readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 rem := hx2
    have hres : BitVec.ofNat 64 rem - 64#64 = BitVec.ofNat 64 (rem - 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem - 64 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 64 < 2 ^ 64)]
      omega
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i8, execAddSubImm]
    simp only [Bool.false_eq_true, ite_false]
    rw [hx2', sub_imm64_eval, hres]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i8 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i8 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf8 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval8]; exact hrun
  · rw [hs'_eq, heval8]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 8
  · rw [hs'_eq, heval8]; rfl
  · rw [hs'_eq, heval8]; rfl
  · rw [hs'_eq, heval8]
    change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 2#5) = _
    exact writeReg64_readReg64_same _ 2#5 (by decide) _
  · intro r hr2; rw [hs'_eq, heval8]
    cases r with
    | gpr reg =>
      have hr2' : reg ≠ 2#5 := fun h => hr2 (congrArg Reg.gpr h)
      exact writeReg64_readReg64_diff _ 2#5 reg _ hr2'
    | sp => rfl
    | xzr => rfl
  · rw [hmk]; rfl
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_9 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (rem : Nat) (hrem_lt : rem - 64 < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 9))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 64))
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * 10) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      s'.pstate.c = decide (64 ≤ rem - 64) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf9 : e.prog.fetchMem s.mem s.pc = some i9 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨9, by decide⟩).trans (by simp [dec9])
  have heval9 : e.prog.evalInst i9 s =
      (s.setPState (AddWithCarry64 (BitVec.ofNat 64 (rem - 64)) (~~~64#64) true).2).advancePC := by
    have hx2' : s.readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 (rem - 64) := hx2
    have h40 : (0x40#12 : BitVec 12).zeroExtend 64 = 64#64 := rfl
    simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, hx2', h40,
      evalAddSub, Bool.false_eq_true, ite_false]
    rfl
  obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = e.prog.evalInst i9 s := ⟨_, rfl⟩
  refine ⟨s', e.mkEvent i9 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t evs' hw; exact dwalk_flat_step_eq hrun hf9 rfl rfl hs'_eq.symm hw
  · rw [hs'_eq, heval9]; exact hrun
  · rw [hs'_eq, heval9]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 9
  · rw [hs'_eq, heval9]; rfl
  · rw [hs'_eq, heval9]; rfl
  · intro r; rw [hs'_eq, heval9]; rfl
  · rw [hs'_eq, heval9]
    show (AddWithCarry64 (BitVec.ofNat 64 (rem - 64)) (~~~((0x40#12 : BitVec 12).zeroExtend 64)) true).2.c = _
    rw [cmp_imm_carry, show (0x40#12 : BitVec 12).toNat = 64 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
  · rw [hmk]; rfl
  · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem step_simd_10 (e : Env) (hfix : fixEnv e) (s : Arm64.State)
    (rem : Nat)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hc : s.pstate.c = decide (64 ≤ rem - 64))
    (hload : e.prog.CodeLoaded s.mem) :
    ∃ s' ev,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' → DWalk e.prog e.mkEvent 0 s t (ev :: evs')) ∧
      s'.status = .Running ∧
      s'.pc = (if 64 ≤ rem - 64 then e.base + BitVec.ofNat 64 (4 * 2)
               else e.base + BitVec.ofNat 64 (4 * 11)) ∧
      s'.sp = s.sp ∧
      s'.mem = s.mem ∧
      (∀ r, s'.readReg64 r = s.readReg64 r) ∧
      ev.accesses = [] ∧
      ev.low = s.sp ∧ ev.target = none := by
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hf10 : e.prog.fetchMem s.mem s.pc = some i10 := by
    rw [hprog, hpc]
    exact (fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨10, by decide⟩).trans (by simp [dec10])
  by_cases hle : 64 ≤ rem - 64
  · have heval : e.prog.evalInst i10 s = s.setPC (s.pc + 0xffffffffffffffe0#64) := by
      dsimp only [Arm64.Program.evalInst, execInstWithSvc, i10]
      rw [condHolds_cs, hc]
      simp only [hle, decide_true, ite_true]
    obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = s.setPC (s.pc + 0xffffffffffffffe0#64) := ⟨_, rfl⟩
    refine ⟨s', e.mkEvent i10 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t evs' hw; rw [← heval] at hs'_eq; rw [hs'_eq] at hw
      exact dwalk_flat_step hrun hf10 rfl rfl hw
    · rw [hs'_eq, setPC_status]; exact hrun
    · rw [hs'_eq]; simp only [hle, ite_true]; show s.pc + 0xffffffffffffffe0#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
    · rw [hs'_eq, setPC_sp]
    · rw [hs'_eq, setPC_mem]
    · intro r; rw [hs'_eq, setPC_readReg64]
    · rw [hmk]; rfl
    · rw [hmk]; exact ⟨rfl, rfl⟩
  · have heval : e.prog.evalInst i10 s = s.advancePC := by
      dsimp only [Arm64.Program.evalInst, execInstWithSvc, i10]
      rw [condHolds_cs, hc]
      simp only [hle, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨s', hs'_eq⟩ : ∃ s' : Arm64.State, s' = s.advancePC := ⟨_, rfl⟩
    refine ⟨s', e.mkEvent i10 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t evs' hw; rw [← heval] at hs'_eq; rw [hs'_eq] at hw
      exact dwalk_flat_step hrun hf10 rfl rfl hw
    · rw [hs'_eq]; exact hrun
    · rw [hs'_eq]; simp only [hle, ite_false]; show s.pc + 4#64 = _; rw [hpc]; exact pc_add_word e.base 10
    · rw [hs'_eq]; rfl
    · rw [hs'_eq]; rfl
    · intro _; rw [hs'_eq]; rfl
    · rw [hmk]; rfl
    · rw [hmk]; exact ⟨rfl, rfl⟩

private theorem simd_mem_copied_rest (m : Lantern.Reference.Memory) (a : Args)
    (hfitD : Fits a.dst a.n) (hfitS : Fits a.src a.n)
    (hord : Apart a.dst a.n a.src a.n ∨ a.dst ≤ a.src)
    (k : Nat) (hk64 : k + 64 ≤ a.n) (mem0 mem' : Arm64.Memory)
    (hmem' : mem' = (((mem0.write128 (addr (a.dst + k)) (mem0.read128 (addr (a.src + k)))).write128
      (addr (a.dst + k + 16)) (mem0.read128 (addr (a.src + k + 16)))).write128
      (addr (a.dst + k + 32)) (mem0.read128 (addr (a.src + k + 32)))).write128
      (addr (a.dst + k + 48)) (mem0.read128 (addr (a.src + k + 48))))
    (hcopied : ∀ j < k, mem0.read8 (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → mem0.read8 p = m p) :
    (∀ j < k + 64, mem'.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
    (∀ p, (∀ j < k + 64, p ≠ addr (a.dst + j)) → mem'.read8 p = m p) := by
  constructor
  · intro j hj
    rw [hmem']
    have hmem_src : ∀ q, q < 64 → mem0.read8 (addr (a.src + k + q)) = m (addr (a.src + k + q)) := fun q hq => by
      rw [show a.src + k + q = a.src + (k + q) by omega]
      exact hrest _ (fun i hi => addr_dst_ne_src_of_entry hfitD hfitS hord (by omega) (by omega))
    by_cases hjk : j < k
    · have hout48 : ¬Within (a.dst + k + 48) 16 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout32 : ¬Within (a.dst + k + 32) 16 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout16 : ¬Within (a.dst + k + 16) 16 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout0 : ¬Within (a.dst + k) 16 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      rw [read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout48,
        read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout32,
        read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout16,
        read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout0]
      exact hcopied j hjk
    · have hj_off : j - k < 64 := by omega
      have hsplit : j - k < 16 ∨ (16 ≤ j - k ∧ j - k < 32) ∨ (32 ≤ j - k ∧ j - k < 48) ∨ (48 ≤ j - k ∧ j - k < 64) := by omega
      rcases hsplit with h0 | ⟨_, h1b⟩ | ⟨_, h2b⟩ | ⟨_, h3b⟩
      · have hout48 : ¬Within (a.dst + k + 48) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout32 : ¬Within (a.dst + k + 32) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout16 : ¬Within (a.dst + k + 16) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout48,
          read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout32,
          read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout16]
        have hidxD : a.dst + j = (a.dst + k) + (j - k) := by omega
        have hidxS : a.src + j = (a.src + k) + (j - k) := by omega
        rw [hidxD, read8_write128_read128 _ _ _ _ (by unfold Fits at hfitD ⊢; omega)
          (by unfold Fits at hfitS ⊢; omega) (j - k) h0, ← hidxS]
        simpa [show a.src + k + (j - k) = a.src + j by omega] using hmem_src (j - k) hj_off
      · have hout48 : ¬Within (a.dst + k + 48) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout32 : ¬Within (a.dst + k + 32) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout48,
          read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout32]
        have hidxD : a.dst + j = (a.dst + k + 16) + (j - k - 16) := by omega
        have hidxS : a.src + j = (a.src + k + 16) + (j - k - 16) := by omega
        rw [hidxD, read8_write128_read128 _ _ _ _ (by unfold Fits at hfitD ⊢; omega)
          (by unfold Fits at hfitS ⊢; omega) (j - k - 16) (by omega), ← hidxS]
        simpa [show a.src + k + (j - k) = a.src + j by omega] using hmem_src (j - k) hj_off
      · have hout48 : ¬Within (a.dst + k + 48) 16 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ hout48]
        have hidxD : a.dst + j = (a.dst + k + 32) + (j - k - 32) := by omega
        have hidxS : a.src + j = (a.src + k + 32) + (j - k - 32) := by omega
        rw [hidxD, read8_write128_read128 _ _ _ _ (by unfold Fits at hfitD ⊢; omega)
          (by unfold Fits at hfitS ⊢; omega) (j - k - 32) (by omega), ← hidxS]
        simpa [show a.src + k + (j - k) = a.src + j by omega] using hmem_src (j - k) hj_off
      · have hidxD : a.dst + j = (a.dst + k + 48) + (j - k - 48) := by omega
        have hidxS : a.src + j = (a.src + k + 48) + (j - k - 48) := by omega
        rw [hidxD, read8_write128_read128 _ _ _ _ (by unfold Fits at hfitD ⊢; omega)
          (by unfold Fits at hfitS ⊢; omega) (j - k - 48) (by omega), ← hidxS]
        simpa [show a.src + k + (j - k) = a.src + j by omega] using hmem_src (j - k) hj_off
  · intro p hp
    rw [hmem']
    have hnot : ∀ off, off + 16 ≤ 64 → ¬Within (a.dst + k + off) 16 p := by
      intro off hoff hw
      unfold Within at hw
      have hfitp : p.toNat < 2 ^ 64 := p.isLt
      have jlt : p.toNat - a.dst < k + 64 := by omega
      apply hp (p.toNat - a.dst) jlt
      apply BitVec.eq_of_toNat_eq
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]
      omega
    rw [read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ (hnot 48 (by omega)),
      read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ (hnot 32 (by omega)),
      read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ (hnot 16 (by omega)),
      read8_write128_outside _ _ (by unfold Fits at hfitD ⊢; omega) _ _ (by simpa using hnot 0 (by omega))]
    exact hrest p (fun j hj => hp j (by omega))

set_option maxHeartbeats 400000 in
private theorem simd_step_234 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (k rem : Nat) (hk64 : k + 64 ≤ a.n) (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 2))
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (argReg 0) = addr (a.dst + k))
    (hx1 : s.readReg64 (argReg 1) = addr (a.src + k))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hsaved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s.readReg64 (argReg idx) = e.state.readReg64 (argReg idx))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hload : e.prog.CodeLoaded s.mem)
    (hperm : ∀ p, s.mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) :
    ∃ s5 evs234,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s5 t evs' → DWalk e.prog e.mkEvent 0 s t (evs234 ++ evs')) ∧
      s5.status = .Running ∧
      s5.pc = e.base + BitVec.ofNat 64 (4 * 5) ∧
      s5.sp = e.state.sp ∧
      s5.mem = s.mem ∧
      s5.readReg64 (argReg 0) = addr (a.dst + k) ∧
      s5.readReg64 (argReg 1) = addr (a.src + (k + 64)) ∧
      s5.readReg64 (argReg 2) = BitVec.ofNat 64 rem ∧
      s5.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s5.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
      s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s5.readVReg128 0#5 = s.mem.read128 (addr (a.src + k)) ∧
      s5.readVReg128 1#5 = s.mem.read128 (addr (a.src + k + 16)) ∧
      s5.readVReg128 2#5 = s.mem.read128 (addr (a.src + k + 32)) ∧
      s5.readVReg128 3#5 = s.mem.read128 (addr (a.src + k + 48)) ∧
      evs234.map Event.accesses =
        [ [⟨false, addr (a.src + k), 16⟩, ⟨false, addr (a.src + k + 16), 16⟩],
          [⟨false, addr (a.src + k + 32), 16⟩, ⟨false, addr (a.src + k + 48), 16⟩],
          [] ] ∧
      (∀ ev ∈ evs234, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs234.length = 3 := by
  rcases hent with ⟨hfitD, hfitS, hord⟩
  obtain ⟨hr0, hr16, hr32, hr48, _, _, _, _⟩ :=
    simd_accesses_perm e m a ⟨hfitD, hfitS, hord⟩ hadm s.mem hperm hlazy k hk64
  have hs16' : addr (a.src + k) + 16#64 = addr (a.src + k + 16) := addr_add_nat _ 16 (by unfold Fits at hfitS; omega)
  have hs32' : addr (a.src + k) + 32#64 = addr (a.src + k + 32) := addr_add_nat _ 32 (by unfold Fits at hfitS; omega)
  have hs48' : addr (a.src + k) + 32#64 + 16#64 = addr (a.src + k + 48) := by
    rw [hs32']; exact addr_add_nat _ 16 (by unfold Fits at hfitS; omega)
  obtain ⟨s3, ev2, hw2, hs3_run, hs3_pc, hs3_sp, hs3_mem, hs3_reg, hs3_v0, hs3_v1,
      hev2_acc, hev2_low, hev2_tgt⟩ :=
    step_simd_2 e hfix s (addr (a.src + k)) hrun hpc hx1 hload hr0 hr16
  have hs3_sp' : s3.sp = e.state.sp := hs3_sp.trans hsp
  have hs3_x1 : s3.readReg64 (argReg 1) = addr (a.src + k) := (hs3_reg (.gpr 1#5)).trans hx1
  obtain ⟨s4, ev3, hw3, hs4_run, hs4_pc, hs4_sp, hs4_mem, hs4_reg,
      hs4_v0, hs4_v1, hs4_v2, hs4_v3, hev3_acc, hev3_low, hev3_tgt⟩ :=
    step_simd_3 e hfix s3 (addr (a.src + k)) hs3_run hs3_pc hs3_x1 (hs3_mem ▸ hload)
      (hs3_mem ▸ hr32) (hs3_mem ▸ hr48)
  have hs4_sp' : s4.sp = e.state.sp := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s.mem := hs4_mem.trans hs3_mem
  have hs4_x1 : s4.readReg64 (argReg 1) = addr (a.src + k) := (hs4_reg (.gpr 1#5)).trans hs3_x1
  obtain ⟨s5, ev4, hw4, hs5_run, hs5_pc, hs5_sp, hs5_mem, hs5_x1_raw, hs5_other, hs5_v,
      hev4_acc, hev4_low, hev4_tgt⟩ :=
    step_simd_4 e hfix s4 (addr (a.src + k)) hs4_run hs4_pc hs4_x1 (hs4_mem' ▸ hload)
  refine ⟨s5, [ev2, ev3, ev4], ?_, hs5_run, hs5_pc, hs5_sp.trans hs4_sp', hs5_mem.trans hs4_mem',
    (hs5_other (.gpr 0#5) (by decide)).trans ((hs4_reg (.gpr 0#5)).trans ((hs3_reg (.gpr 0#5)).trans hx0)),
    ?_,
    (hs5_other (.gpr 2#5) (by decide)).trans ((hs4_reg (.gpr 2#5)).trans ((hs3_reg (.gpr 2#5)).trans hx2)),
    (hs5_other (.gpr 30#5) (by decide)).trans ((hs4_reg (.gpr 30#5)).trans ((hs3_reg (.gpr 30#5)).trans hx30)),
    fun idx h1 h2 => (hs5_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))).trans
      ((hs4_reg (argReg idx)).trans ((hs3_reg (argReg idx)).trans (hsaved idx h1 h2))),
    (hs5_other (.gpr 18#5) (by decide)).trans ((hs4_reg (.gpr 18#5)).trans ((hs3_reg (.gpr 18#5)).trans hx18)),
    by rw [hs5_v 0#5, hs4_v0, hs3_v0],
    by rw [hs5_v 1#5, hs4_v1, hs3_v1, hs16'],
    by rw [hs5_v 2#5, hs4_v2, hs3_mem, hs32'],
    by rw [hs5_v 3#5, hs4_v3, hs3_mem, hs48'],
    by
      simp only [List.map_cons, List.map_nil, hev2_acc, hev3_acc, hev4_acc]
      rw [hs16', hs48', hs32'], ?_, rfl⟩
  · intro t evs' hw; exact hw2 t _ (hw3 t _ (hw4 t _ hw))
  · rw [hs5_x1_raw]; change BitVec.ofNat 64 (a.src + k) + BitVec.ofNat 64 64 = BitVec.ofNat 64 (a.src + (k + 64))
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  · intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨hev2_low.trans hsp, hev2_tgt⟩
    · exact ⟨hev3_low.trans hs3_sp', hev3_tgt⟩
    · exact ⟨hev4_low.trans hs4_sp', hev4_tgt⟩

private theorem simd_step_56 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (k : Nat) (hk64 : k + 64 ≤ a.n) (mem0 : Arm64.Memory) (s5 : Arm64.State)
    (hrun : s5.status = .Running)
    (hpc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5))
    (hsp : s5.sp = e.state.sp)
    (hmem5 : s5.mem = mem0)
    (hx0 : s5.readReg64 (argReg 0) = addr (a.dst + k))
    (hv0 : s5.readVReg128 0#5 = mem0.read128 (addr (a.src + k)))
    (hv1 : s5.readVReg128 1#5 = mem0.read128 (addr (a.src + k + 16)))
    (hv2 : s5.readVReg128 2#5 = mem0.read128 (addr (a.src + k + 32)))
    (hv3 : s5.readVReg128 3#5 = mem0.read128 (addr (a.src + k + 48)))
    (hload : e.prog.CodeLoaded mem0)
    (hperm : ∀ p, mem0.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mem0.isLazyFree p = false)
    (hcopied : ∀ j < k, mem0.read8 (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → mem0.read8 p = m p) :
    ∃ s7 evs56,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s7 t evs' → DWalk e.prog e.mkEvent 0 s5 t (evs56 ++ evs')) ∧
      s7.status = .Running ∧
      s7.pc = e.base + BitVec.ofNat 64 (4 * 7) ∧
      s7.sp = e.state.sp ∧
      (∀ r, s7.readReg64 r = s5.readReg64 r) ∧
      e.prog.CodeLoaded s7.mem ∧
      (∀ p, s7.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false) ∧
      (∀ j < k + 64, s7.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
      (∀ p, (∀ j < k + 64, p ≠ addr (a.dst + j)) → s7.mem.read8 p = m p) ∧
      evs56.map Event.accesses =
        [ [⟨true, addr (a.dst + k), 16⟩, ⟨true, addr (a.dst + k + 16), 16⟩],
          [⟨true, addr (a.dst + k + 32), 16⟩, ⟨true, addr (a.dst + k + 48), 16⟩] ] ∧
      (∀ ev ∈ evs56, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs56.length = 2 := by
  rcases hent with ⟨hfitD, hfitS, hord⟩
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have htext : e.textBytes = 4 * words0.size := hfix.2.1
  obtain ⟨_, _, _, _, hw0, hw16, _, _⟩ :=
    simd_accesses_perm e m a ⟨hfitD, hfitS, hord⟩ hadm mem0 hperm hlazy k hk64
  have hd16' : addr (a.dst + k) + 16#64 = addr (a.dst + k + 16) := addr_add_nat _ 16 (by unfold Fits at hfitD; omega)
  have hd32' : addr (a.dst + k) + 32#64 = addr (a.dst + k + 32) := addr_add_nat _ 32 (by unfold Fits at hfitD; omega)
  have hd48' : addr (a.dst + k) + 32#64 + 16#64 = addr (a.dst + k + 48) := by
    rw [hd32']; exact addr_add_nat _ 16 (by unfold Fits at hfitD; omega)
  obtain ⟨s6, ev5, hw5, hs6_run, hs6_pc, hs6_sp, hs6_mem_raw, hs6_reg, hs6_v,
      hev5_acc, hev5_low, hev5_tgt⟩ :=
    step_simd_5 e hfix s5 (addr (a.dst + k))
      (mem0.read128 (addr (a.src + k))) (mem0.read128 (addr (a.src + k + 16)))
      hrun hpc hx0 hv0 hv1 (hmem5 ▸ hload) (hmem5 ▸ hw0) (hmem5 ▸ hw16)
  have hs6_sp' : s6.sp = e.state.sp := hs6_sp.trans hsp
  have hs6_mem : s6.mem = (mem0.write128 (addr (a.dst + k)) (mem0.read128 (addr (a.src + k)))).write128
      (addr (a.dst + k + 16)) (mem0.read128 (addr (a.src + k + 16))) := by
    rw [hs6_mem_raw, hmem5, hd16']
  have hs6_perm : ∀ p, s6.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs6_mem, perm_write128, perm_write128]; exact hperm p
  have hs6_lazy : ∀ p, e.state.mem.isLazyFree p = false → s6.mem.isLazyFree p = false := fun p hp => by
    rw [hs6_mem]; exact isLazyFree_write128_false _ _ _ _ (isLazyFree_write128_false _ _ _ _ (hlazy p hp))
  have hs6_load : e.prog.CodeLoaded s6.mem := by
    rw [hprog, hs6_mem]
    apply codeLoaded_write128 e _ (a.dst + k + 16) htext _ (by unfold Fits at hfitD ⊢; omega)
    · apply codeLoaded_write128 e _ (a.dst + k) htext _ (by unfold Fits at hfitD ⊢; omega) _ (hprog ▸ hload)
      intro p hp; apply hadm.dataApart; change Within a.dst a.n p; unfold Within at hp ⊢; omega
    · intro p hp; apply hadm.dataApart; change Within a.dst a.n p; unfold Within at hp ⊢; omega
  have hw32' : s6.mem.canWrite (addr (a.dst + k) + 32#64) 16 = true := by
    apply canWrite16_of_canWrite1; intro j hj
    apply canWrite1_of_perm (hs6_perm _)
    exact (hadm.writePerm _ (by
      have hsum : a.dst + k + 32 + j < 2 ^ 64 := by unfold Fits at hfitD; omega
      have hj' : addr (a.dst + k + 32) + BitVec.ofNat 64 j = addr (a.dst + k + 32 + j) :=
        addr_add_nat _ j hsum
      rw [hd32', hj']
      change Within a.dst a.n (addr (a.dst + k + 32 + j))
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega)).2
  have hw48' : s6.mem.canWrite (addr (a.dst + k) + 32#64 + 16#64) 16 = true := by
    apply canWrite16_of_canWrite1; intro j hj
    apply canWrite1_of_perm (hs6_perm _)
    exact (hadm.writePerm _ (by
      have hsum : a.dst + k + 48 + j < 2 ^ 64 := by unfold Fits at hfitD; omega
      have hj' : addr (a.dst + k + 48) + BitVec.ofNat 64 j = addr (a.dst + k + 48 + j) :=
        addr_add_nat _ j hsum
      rw [hd48', hj']
      change Within a.dst a.n (addr (a.dst + k + 48 + j))
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]; omega)).2
  have hs6_x0 : s6.readReg64 (argReg 0) = addr (a.dst + k) := (hs6_reg (.gpr 0#5)).trans hx0
  obtain ⟨s7, ev6, hw6, hs7_run, hs7_pc, hs7_sp, hs7_mem_raw, hs7_reg,
      hev6_acc, hev6_low, hev6_tgt⟩ :=
    step_simd_6 e hfix s6 (addr (a.dst + k))
      (mem0.read128 (addr (a.src + k + 32))) (mem0.read128 (addr (a.src + k + 48)))
      hs6_run hs6_pc hs6_x0 ((hs6_v 2#5).trans hv2) ((hs6_v 3#5).trans hv3) hs6_load hw32' hw48'
  have hs7_mem : s7.mem = (s6.mem.write128 (addr (a.dst + k + 32)) (mem0.read128 (addr (a.src + k + 32)))).write128
      (addr (a.dst + k + 48)) (mem0.read128 (addr (a.src + k + 48))) := by
    rw [hs7_mem_raw, hd48', hd32']
  have hs7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs7_mem, perm_write128, perm_write128]; exact hs6_perm p
  have hs7_lazy : ∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := fun p hp => by
    rw [hs7_mem]; exact isLazyFree_write128_false _ _ _ _ (isLazyFree_write128_false _ _ _ _ (hs6_lazy p hp))
  have hs7_load : e.prog.CodeLoaded s7.mem := by
    rw [hprog, hs7_mem]
    apply codeLoaded_write128 e _ (a.dst + k + 48) htext _ (by unfold Fits at hfitD ⊢; omega)
    · apply codeLoaded_write128 e _ (a.dst + k + 32) htext _ (by unfold Fits at hfitD ⊢; omega) _ (hprog ▸ hs6_load)
      intro p hp; apply hadm.dataApart; change Within a.dst a.n p; unfold Within at hp ⊢; omega
    · intro p hp; apply hadm.dataApart; change Within a.dst a.n p; unfold Within at hp ⊢; omega
  obtain ⟨hs7_copied, hs7_rest⟩ :=
    simd_mem_copied_rest m a hfitD hfitS hord k hk64 mem0 s7.mem
      (by rw [hs7_mem, hs6_mem]) hcopied hrest
  refine ⟨s7, [ev5, ev6], ?_, hs7_run, hs7_pc, hs7_sp.trans hs6_sp',
    fun r => (hs7_reg r).trans (hs6_reg r), hs7_load, hs7_perm, hs7_lazy, hs7_copied, hs7_rest,
    by
      simp only [List.map_cons, List.map_nil, hev5_acc, hev6_acc]
      rw [hd16', hd48', hd32'], ?_, rfl⟩
  · intro t evs' hw; exact hw5 t _ (hw6 t _ hw)
  · intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨hev5_low.trans hsp, hev5_tgt⟩
    · exact ⟨hev6_low.trans hs6_sp', hev6_tgt⟩

private theorem simd_step_78910 (e : Env) (a : Args)
    (hfix : fixEnv e) (k rem : Nat) (hrem : rem ≥ 64) (hrem_lt : rem < 2 ^ 64) (s7 : Arm64.State)
    (hrun : s7.status = .Running)
    (hpc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7))
    (hsp : s7.sp = e.state.sp)
    (hx0 : s7.readReg64 (argReg 0) = addr (a.dst + k))
    (hx1 : s7.readReg64 (argReg 1) = addr (a.src + (k + 64)))
    (hx2 : s7.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hx30 : s7.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hsaved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s7.readReg64 (argReg idx) = e.state.readReg64 (argReg idx))
    (hx18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hload : e.prog.CodeLoaded s7.mem) :
    ∃ s11 evs78910,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s11 t evs' → DWalk e.prog e.mkEvent 0 s7 t (evs78910 ++ evs')) ∧
      s11.status = .Running ∧
      s11.pc = (if 64 ≤ rem - 64 then e.base + BitVec.ofNat 64 (4 * 2)
                else e.base + BitVec.ofNat 64 (4 * 11)) ∧
      s11.sp = e.state.sp ∧
      s11.mem = s7.mem ∧
      s11.readReg64 (argReg 0) = addr (a.dst + (k + 64)) ∧
      s11.readReg64 (argReg 1) = addr (a.src + (k + 64)) ∧
      s11.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 64) ∧
      s11.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s11.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
      s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      evs78910.map Event.accesses = [ [], [], [], [] ] ∧
      (∀ ev ∈ evs78910, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs78910.length = 4 := by
  obtain ⟨s8, ev7, hw7, hs8_run, hs8_pc, hs8_sp, hs8_mem, hs8_x0_raw, hs8_other,
      hev7_acc, hev7_low, hev7_tgt⟩ :=
    step_simd_7 e hfix s7 (addr (a.dst + k)) hrun hpc hx0 hload
  have hs8_sp' : s8.sp = e.state.sp := hs8_sp.trans hsp
  have hs8_x0 : s8.readReg64 (argReg 0) = addr (a.dst + (k + 64)) := by
    rw [hs8_x0_raw]; change BitVec.ofNat 64 (a.dst + k) + BitVec.ofNat 64 64 = BitVec.ofNat 64 (a.dst + (k + 64))
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have hs8_x1 : s8.readReg64 (argReg 1) = addr (a.src + (k + 64)) :=
    (hs8_other (.gpr 1#5) (by decide)).trans hx1
  have hs8_x2 : s8.readReg64 (argReg 2) = BitVec.ofNat 64 rem :=
    (hs8_other (.gpr 2#5) (by decide)).trans hx2
  have hs8_x30 : s8.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs8_other (.gpr 30#5) (by decide)).trans hx30
  have hs8_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s8.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
    fun idx h1 h2 => (hs8_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))).trans
      (hsaved idx h1 h2)
  have hs8_x18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs8_other (.gpr 18#5) (by decide)).trans hx18
  obtain ⟨s9, ev8, hw8, hs9_run, hs9_pc, hs9_sp, hs9_mem, hs9_x2, hs9_other,
      hev8_acc, hev8_low, hev8_tgt⟩ :=
    step_simd_8 e hfix s8 rem hrem hrem_lt hs8_run hs8_pc hs8_x2 (hs8_mem ▸ hload)
  have hs9_sp' : s9.sp = e.state.sp := hs9_sp.trans hs8_sp'
  have hs9_mem' : s9.mem = s7.mem := hs9_mem.trans hs8_mem
  have hs9_x0 : s9.readReg64 (argReg 0) = addr (a.dst + (k + 64)) :=
    (hs9_other (.gpr 0#5) (by decide)).trans hs8_x0
  have hs9_x1 : s9.readReg64 (argReg 1) = addr (a.src + (k + 64)) :=
    (hs9_other (.gpr 1#5) (by decide)).trans hs8_x1
  have hs9_x30 : s9.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
    (hs9_other (.gpr 30#5) (by decide)).trans hs8_x30
  have hs9_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s9.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
    fun idx h1 h2 => (hs9_other (argReg idx) (argReg_ne_gpr (by omega) (by decide) (by omega))).trans
      (hs8_saved idx h1 h2)
  have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs9_other (.gpr 18#5) (by decide)).trans hs8_x18
  obtain ⟨s10, ev9, hw9, hs10_run, hs10_pc, hs10_sp, hs10_mem, hs10_reg, hs10_c,
      hev9_acc, hev9_low, hev9_tgt⟩ :=
    step_simd_9 e hfix s9 rem (by omega) hs9_run hs9_pc hs9_x2 (hs9_mem' ▸ hload)
  have hs10_sp' : s10.sp = e.state.sp := hs10_sp.trans hs9_sp'
  have hs10_mem' : s10.mem = s7.mem := hs10_mem.trans hs9_mem'
  obtain ⟨s11, ev10, hw10, hs11_run, hs11_pc, hs11_sp, hs11_mem, hs11_reg,
      hev10_acc, hev10_low, hev10_tgt⟩ :=
    step_simd_10 e hfix s10 rem hs10_run hs10_pc hs10_c (hs10_mem' ▸ hload)
  refine ⟨s11, [ev7, ev8, ev9, ev10], ?_, hs11_run, hs11_pc, hs11_sp.trans hs10_sp',
    hs11_mem.trans hs10_mem',
    (hs11_reg (argReg 0)).trans ((hs10_reg (argReg 0)).trans hs9_x0),
    (hs11_reg (argReg 1)).trans ((hs10_reg (argReg 1)).trans hs9_x1),
    (hs11_reg (argReg 2)).trans ((hs10_reg (argReg 2)).trans hs9_x2),
    (hs11_reg (argReg 30)).trans ((hs10_reg (argReg 30)).trans hs9_x30),
    fun idx h1 h2 => (hs11_reg (argReg idx)).trans ((hs10_reg (argReg idx)).trans (hs9_saved idx h1 h2)),
    (hs11_reg (argReg 18)).trans ((hs10_reg (argReg 18)).trans hs9_x18),
    by simp [hev7_acc, hev8_acc, hev9_acc, hev10_acc], ?_, rfl⟩
  · intro t evs' hw; exact hw7 t _ (hw8 t _ (hw9 t _ (hw10 t _ hw)))
  · intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · exact ⟨hev7_low.trans hsp, hev7_tgt⟩
    · exact ⟨hev8_low.trans hs8_sp', hev8_tgt⟩
    · exact ⟨hev9_low.trans hs9_sp', hev9_tgt⟩
    · exact ⟨hev10_low.trans hs10_sp', hev10_tgt⟩

private theorem simd_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (k rem : Nat) (hk : k + rem = a.n) (hrem : rem ≥ 64) (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 2))
    (hsp : s.sp = e.state.sp)
    (hx0 : s.readReg64 (argReg 0) = addr (a.dst + k))
    (hx1 : s.readReg64 (argReg 1) = addr (a.src + k))
    (hx2 : s.readReg64 (argReg 2) = BitVec.ofNat 64 rem)
    (hx30 : s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hsaved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s.readReg64 (argReg idx) = e.state.readReg64 (argReg idx))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hload : e.prog.CodeLoaded s.mem)
    (hperm : ∀ p, s.mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)
    (hcopied : ∀ j < k, s.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read8 p = m p) :
    ∃ s' evsStep,
      (∀ t evs', DWalk e.prog e.mkEvent 0 s' t evs' →
        DWalk e.prog e.mkEvent 0 s t (evsStep ++ evs')) ∧
      s'.status = .Running ∧
      s'.pc = (if 64 ≤ rem - 64 then e.base + BitVec.ofNat 64 (4 * 2)
               else e.base + BitVec.ofNat 64 (4 * 11)) ∧
      s'.sp = e.state.sp ∧
      s'.readReg64 (argReg 0) = addr (a.dst + (k + 64)) ∧
      s'.readReg64 (argReg 1) = addr (a.src + (k + 64)) ∧
      s'.readReg64 (argReg 2) = BitVec.ofNat 64 (rem - 64) ∧
      s'.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s'.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      e.prog.CodeLoaded s'.mem ∧
      (∀ p, s'.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s'.mem.isLazyFree p = false) ∧
      (∀ j < k + 64, s'.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
      (∀ p, (∀ j < k + 64, p ≠ addr (a.dst + j)) → s'.mem.read8 p = m p) ∧
      evsStep.map Event.accesses =
        [ [⟨false, addr (a.src + k), 16⟩, ⟨false, addr (a.src + k + 16), 16⟩],
          [⟨false, addr (a.src + k + 32), 16⟩, ⟨false, addr (a.src + k + 48), 16⟩],
          [],
          [⟨true, addr (a.dst + k), 16⟩, ⟨true, addr (a.dst + k + 16), 16⟩],
          [⟨true, addr (a.dst + k + 32), 16⟩, ⟨true, addr (a.dst + k + 48), 16⟩],
          [], [], [], [] ] ∧
      (∀ ev ∈ evsStep, ev.low = e.state.sp ∧ ev.target = none) ∧
      evsStep.length = 9 := by
  have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList])
  have hrem_lt : rem < 2 ^ 64 := by omega
  have hk64 : k + 64 ≤ a.n := by omega
  obtain ⟨s5, evs234, hw234, hs5_run, hs5_pc, hs5_sp, hs5_mem, hs5_x0, hs5_x1, hs5_x2,
      hs5_x30, hs5_saved, hs5_x18, hs5_v0, hs5_v1, hs5_v2, hs5_v3, hevs234_acc, hevs234_low, hevs234_len⟩ :=
    simd_step_234 e m a hent hfix hadm k rem hk64 s hrun hpc hsp hx0 hx1 hx2
      hx30 hsaved hx18 hload hperm hlazy
  obtain ⟨s7, evs56, hw56, hs7_run, hs7_pc, hs7_sp, hs7_reg, hs7_load, hs7_perm, hs7_lazy,
      hs7_copied, hs7_rest, hevs56_acc, hevs56_low, hevs56_len⟩ :=
    simd_step_56 e m a hent hfix hadm k hk64 s.mem s5 hs5_run hs5_pc hs5_sp hs5_mem hs5_x0
      hs5_v0 hs5_v1 hs5_v2 hs5_v3 hload hperm hlazy hcopied hrest
  obtain ⟨s11, evs78910, hw78910, hs11_run, hs11_pc, hs11_sp, hs11_mem, hs11_x0, hs11_x1, hs11_x2,
      hs11_x30, hs11_saved, hs11_x18, hevs78910_acc, hevs78910_low, hevs78910_len⟩ :=
    simd_step_78910 e a hfix k rem hrem hrem_lt s7 hs7_run hs7_pc hs7_sp
      ((hs7_reg (argReg 0)).trans hs5_x0)
      ((hs7_reg (argReg 1)).trans hs5_x1)
      ((hs7_reg (argReg 2)).trans hs5_x2)
      ((hs7_reg (argReg 30)).trans hs5_x30)
      (fun idx h1 h2 => (hs7_reg (argReg idx)).trans (hs5_saved idx h1 h2))
      ((hs7_reg (argReg 18)).trans hs5_x18)
      hs7_load
  refine ⟨s11, evs234 ++ evs56 ++ evs78910, ?_, hs11_run, hs11_pc, hs11_sp,
    hs11_x0, hs11_x1, hs11_x2, hs11_x30, hs11_saved, hs11_x18,
    hs11_mem ▸ hs7_load, fun p => by rw [hs11_mem]; exact hs7_perm p,
    fun p hp => by rw [hs11_mem]; exact hs7_lazy p hp,
    hs11_mem ▸ hs7_copied, hs11_mem ▸ hs7_rest, ?_, ?_, ?_⟩
  · intro t evs' hw
    simp only [List.append_assoc]
    exact hw234 t _ (hw56 t _ (hw78910 t _ hw))
  · simp [List.map_append, hevs234_acc, hevs56_acc, hevs78910_acc]
  · intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · exact hevs234_low ev h1
    · exact hevs56_low ev h2
    · exact hevs78910_low ev h3
  · simp [hevs234_len, hevs56_len, hevs78910_len]

private theorem simd_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m) :
    ∀ (q' rem k : Nat), k + (64 * (q' + 1) + rem) = a.n → rem < 64 → ∀ (s : Arm64.State),
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 2) →
      s.sp = e.state.sp →
      s.readReg64 (argReg 0) = addr (a.dst + k) →
      s.readReg64 (argReg 1) = addr (a.src + k) →
      s.readReg64 (argReg 2) = BitVec.ofNat 64 (64 * (q' + 1) + rem) →
      s.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      e.prog.CodeLoaded s.mem →
      (∀ p, s.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      (∀ j < k, s.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read8 p = m p) →
      ∃ s11 evs,
        (∀ f evs', DWalk e.prog e.mkEvent 0 s11 f evs' → DWalk e.prog e.mkEvent 0 s f (evs ++ evs')) ∧
        s11.status = .Running ∧
        s11.pc = e.base + BitVec.ofNat 64 (4 * 11) ∧
        s11.sp = e.state.sp ∧
        s11.readReg64 (argReg 0) = addr (a.dst + (k + 64 * (q' + 1))) ∧
        s11.readReg64 (argReg 1) = addr (a.src + (k + 64 * (q' + 1))) ∧
        s11.readReg64 (argReg 2) = BitVec.ofNat 64 rem ∧
        s11.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
        (∀ idx, 19 ≤ idx → idx ≤ 29 → s11.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) ∧
        s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        e.prog.CodeLoaded s11.mem ∧
        (∀ p, s11.mem.perm p = e.state.mem.perm p) ∧
        (∀ p, e.state.mem.isLazyFree p = false → s11.mem.isLazyFree p = false) ∧
        (∀ j < k + 64 * (q' + 1), s11.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, (∀ j < k + 64 * (q' + 1), p ≠ addr (a.dst + j)) → s11.mem.read8 p = m p) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        evs.map Event.accesses = evAccesses64 a.dst a.src k (q' + 1) ∧
        evs.length = 9 * (q' + 1) := by
  intro q'
  induction q' with
  | zero =>
    intro rem k hsum hrem_lt s hrun hpc hsp hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    obtain ⟨s', evsStep, hwalk, hs'_run, hs'_pc, hs'_sp, hs'_x0, hs'_x1, hs'_x2, hs'_x30,
        hs'_saved, hs'_x18, hs'_load, hs'_perm, hs'_lazy, hs'_copied, hs'_rest, hacc, hlow, hlen⟩ :=
      simd_step e m a hent hfix hadm k (64 * 1 + rem) hsum (by omega) s hrun hpc hsp
        hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    have hnot : ¬(64 ≤ rem) := by omega
    have hs'_pc11 : s'.pc = e.base + BitVec.ofNat 64 (4 * 11) := by simpa [hnot] using hs'_pc
    have hs'_x2' : s'.readReg64 (argReg 2) = BitVec.ofNat 64 rem := by
      simpa [show 64 * 1 + rem - 64 = rem by omega] using hs'_x2
    refine ⟨s', evsStep, hwalk, hs'_run, hs'_pc11, hs'_sp, hs'_x0, hs'_x1, hs'_x2', hs'_x30,
      hs'_saved, hs'_x18, hs'_load, hs'_perm, hs'_lazy, hs'_copied, hs'_rest, hlow, ?_, hlen⟩
    rw [hacc]; simp [evAccesses64]
  | succ q' ih =>
    intro rem k hsum hrem_lt s hrun hpc hsp hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    obtain ⟨s', evsStep, hwalk, hs'_run, hs'_pc, hs'_sp, hs'_x0, hs'_x1, hs'_x2, hs'_x30,
        hs'_saved, hs'_x18, hs'_load, hs'_perm, hs'_lazy, hs'_copied, hs'_rest, hacc, hlow, hlen⟩ :=
      simd_step e m a hent hfix hadm k (64 * (q' + 2) + rem) hsum (by omega) s hrun hpc hsp
        hx0 hx1 hx2 hx30 hsaved hx18 hload hperm hlazy hcopied hrest
    have hge : 64 ≤ 64 * (q' + 2) + rem - 64 := by omega
    have hs'_pc2 : s'.pc = e.base + BitVec.ofNat 64 (4 * 2) := by simpa [hge] using hs'_pc
    have hs'_x2' : s'.readReg64 (argReg 2) = BitVec.ofNat 64 (64 * (q' + 1) + rem) := by
      simpa [show 64 * (q' + 2) + rem - 64 = 64 * (q' + 1) + rem by omega] using hs'_x2
    obtain ⟨s11, evs', hwalk', hs11_run, hs11_pc, hs11_sp, hs11_x0, hs11_x1, hs11_x2, hs11_x30,
        hs11_saved, hs11_x18, hs11_load, hs11_perm, hs11_lazy, hs11_copied, hs11_rest,
        hevs_low, hevs_acc, hevs_len⟩ :=
      ih rem (k + 64) (by omega) hrem_lt s' hs'_run hs'_pc2 hs'_sp hs'_x0 hs'_x1 hs'_x2'
        hs'_x30 hs'_saved hs'_x18 hs'_load hs'_perm hs'_lazy hs'_copied hs'_rest
    refine ⟨s11, evsStep ++ evs', fun f evs'' hwf => ?_, hs11_run, hs11_pc, hs11_sp,
      by simpa [Nat.add_assoc, show 64 + 64 * (q' + 1) = 64 * (q' + 2) by omega] using hs11_x0,
      by simpa [Nat.add_assoc, show 64 + 64 * (q' + 1) = 64 * (q' + 2) by omega] using hs11_x1,
      hs11_x2, hs11_x30, hs11_saved, hs11_x18, hs11_load, hs11_perm, hs11_lazy,
      by simpa [Nat.add_assoc, show 64 + 64 * (q' + 1) = 64 * (q' + 2) by omega] using hs11_copied,
      by simpa [Nat.add_assoc, show 64 + 64 * (q' + 1) = 64 * (q' + 2) by omega] using hs11_rest,
      ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using hwalk f (evs' ++ evs'') (hwalk' f evs'' hwf)
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hlow ev h1
      · exact hevs_low ev h2
    · simp only [List.map_append, hacc, hevs_acc, evAccesses64]
    · simp [hlen, hevs_len]; omega

/-! ## Main Simulation Theorem -/

private def expectedAccesses (a : Args) : List (List DataAccess) :=
  [[], []] ++ evAccesses64 a.dst a.src 0 (a.n / 64) ++ [[]] ++
    evAccesses1 a.dst a.src (64 * (a.n / 64)) (a.n % 64) ++ [[]]

private theorem expectedAccesses_within (a : Args) (hfitD : Fits a.dst a.n) (hfitS : Fits a.src a.n) :
    ∀ l ∈ expectedAccesses a, ∀ acc ∈ l,
      (acc.write = false → ∀ p ∈ acc.addresses, Within a.src a.n p) ∧
      (acc.write = true → ∀ p ∈ acc.addresses, Within a.dst a.n p) := by
  intro l hl acc hacc
  simp only [expectedAccesses, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with ((((rfl | rfl) | h64) | rfl) | h1) | rfl
  · cases hacc
  · cases hacc
  · exact evAccesses64_within a.dst a.src a.n hfitD hfitS (a.n / 64) 0 (by omega) l h64 acc hacc
  · cases hacc
  · exact evAccesses1_within a.dst a.src a.n hfitD hfitS (a.n % 64) (64 * (a.n / 64)) (by omega) l h1 acc hacc
  · cases hacc

private theorem guarantees_of_done (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (f : Arm64.State) (evs : List Event)
    (hcopied : ∀ j < a.n, f.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest : ∀ p, ¬Within a.dst a.n p → f.mem.read8 p = m p)
    (hevs_low : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none)
    (hevs_acc : evs.map Event.accesses = expectedAccesses a)
    (hevs_len : evs.length = 9 * (a.n / 64) + 4 * (a.n % 64) + 4) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) := by
  rcases hent with ⟨hfitD, hfitS, _⟩
  have hwithin := expectedAccesses_within a hfitD hfitS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change HoldsBytes (fun p => f.mem.read8 p) a.dst (bytesAt m a.src a.n)
    rw [holdsBytes_bytesAt_iff]
    exact hcopied
  · intro p hp
    unfold project dataBytes at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_mem, hacc_w⟩, hp_addr⟩, _⟩
    rcases hacc_mem with ⟨ev, hev, hacc_ev⟩
    have hmem : ev.accesses ∈ expectedAccesses a := by
      rw [← hevs_acc]; exact List.mem_map_of_mem hev
    left
    exact (hwithin ev.accesses hmem acc hacc_ev).2 (by simpa using hacc_w) p hp_addr
  · intro p hp
    unfold project dataBytes at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_mem, hacc_r⟩, hp_addr⟩, _⟩
    rcases hacc_mem with ⟨ev, hev, hacc_ev⟩
    have hmem : ev.accesses ∈ expectedAccesses a := by
      rw [← hevs_acc]; exact List.mem_map_of_mem hev
    left
    exact (hwithin ev.accesses hmem acc hacc_ev).1 (by simpa using hacc_r) p hp_addr
  · intro p hnw _ _
    exact hrest p hnw
  · intro _ _ hf; exact False.elim hf
  · intro _; rfl
  · intro c hc
    have hnil : (project e f evs).calls = [] :=
      calls_eq_nil_of_all e evs (fun ev hev => (hevs_low ev hev).2)
    rw [hnil] at hc; cases hc
  · change Contract.stackUse e evs ≤ 0
    rw [stackUse_eq_zero_of_sp e evs (fun ev hev => (hevs_low ev hev).1)]
    exact Nat.le_refl 0
  · change evs.length ≤ stepBound m a
    rw [hevs_len]; unfold stepBound; exact Nat.le_refl _
  · rfl

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.map Event.accesses = expectedAccesses a ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      evs.length = 9 * (a.n / 64) + 4 * (a.n % 64) + 4 := by
  rcases hent with ⟨hfitD, hfitS, hord⟩
  have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList])
  have hprog : e.prog = Arm64.Program.ofWords e.base words0.toList := hfix.1
  have hmk : e.mkEvent = mkEv := hfix.2.2.1
  have hx0 : e.state.readReg64 (argReg 0) = addr a.dst := hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (argReg 1) = addr a.src := hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (argReg 2) = addr a.n := hadm.argRegs 2 (by simp [argsList])
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hfix.2.2.2]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hprog, hpc0]
    exact (fetch_word_at e.base words0 e.state.mem (hprog ▸ hadm.loaded) ⟨0, by decide⟩).trans
      (by simp [dec0])
  have heval0 : e.prog.evalInst i0 e.state =
      (e.state.setPState (AddWithCarry64 (BitVec.ofNat 64 a.n) (~~~64#64) true).2).advancePC := by
    have hx2' : e.state.readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 a.n := hx2
    have h40 : (0x40#12 : BitVec 12).zeroExtend 64 = 64#64 := rfl
    simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, hx2', h40,
      evalAddSub, Bool.false_eq_true, ite_false]
    rfl
  let s1 := e.prog.evalInst i0 e.state
  have hs1_run : s1.status = .Running := by dsimp [s1]; rw [heval0]; exact hadm.running
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    dsimp [s1]; rw [heval0]; show e.state.pc + 4#64 = _; rw [hpc0]; exact pc_add_word e.base 0
  have hs1_sp : s1.sp = e.state.sp := by dsimp [s1]; rw [heval0]; rfl
  have hs1_mem : s1.mem = e.state.mem := by dsimp [s1]; rw [heval0]; rfl
  have hs1_reg : ∀ r, s1.readReg64 r = e.state.readReg64 r := fun _ => by
    dsimp [s1]; rw [heval0]; rfl
  have hs1_c : s1.pstate.c = decide (64 ≤ a.n) := by
    dsimp [s1]; rw [heval0]
    show (AddWithCarry64 (BitVec.ofNat 64 a.n) (~~~((0x40#12 : BitVec 12).zeroExtend 64)) true).2.c = _
    rw [cmp_imm_carry, show (0x40#12 : BitVec 12).toNat = 64 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hs1_mem, hs1_pc]
    exact (fetch_word_at e.base words0 e.state.mem (hprog ▸ hadm.loaded) ⟨1, by decide⟩).trans
      (by simp [dec1])
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 =
      if (!s1.pstate.c) = true then s1.setPC (s1.pc + 0x28#64) else s1.advancePC := by
    dsimp [s2, i1, Arm64.Program.evalInst, execInstWithSvc, ConditionHolds]; rfl
  have hs2_run : s2.status = .Running := by
    rw [hs2_eq]; split <;> exact hs1_run
  have hs2_pc : s2.pc =
      if a.n < 64 then e.base + BitVec.ofNat 64 (4 * 11)
      else e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_eq, hs1_c]
    by_cases hlt : a.n < 64
    · have hnot : ¬(64 ≤ a.n) := by omega
      simp only [hnot, decide_false, Bool.not_false, ite_true, hlt]
      show s1.pc + 0x28#64 = _
      rw [hs1_pc, BitVec.add_assoc]; congr 1
    · have hle : 64 ≤ a.n := by omega
      simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hlt]
      show s1.pc + 4#64 = _
      rw [hs1_pc]; exact pc_add_word e.base 1
  have hs2_sp : s2.sp = e.state.sp := by
    rw [hs2_eq]; split <;> exact hs1_sp
  have hs2_mem : s2.mem = e.state.mem := by
    rw [hs2_eq]; split <;> exact hs1_mem
  have hs2_reg : ∀ r, s2.readReg64 r = e.state.readReg64 r := fun r => by
    rw [hs2_eq]; split <;> exact hs1_reg r
  have finish_from_s11 : ∀ (s11 : Arm64.State) (evsPre : List Event)
      (k : Nat) (hk : k + a.n % 64 = a.n) (hk64 : k = 64 * (a.n / 64)),
      (∀ f evs', DWalk e.prog e.mkEvent 0 s11 f evs' →
        DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evs')) →
      s11.status = .Running →
      s11.pc = e.base + BitVec.ofNat 64 (4 * 11) →
      s11.sp = e.state.sp →
      s11.readReg64 (argReg 0) = addr (a.dst + k) →
      s11.readReg64 (argReg 1) = addr (a.src + k) →
      s11.readReg64 (argReg 2) = BitVec.ofNat 64 (a.n % 64) →
      s11.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) →
      (∀ idx, 19 ≤ idx → idx ≤ 29 → s11.readReg64 (argReg idx) = e.state.readReg64 (argReg idx)) →
      s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      e.prog.CodeLoaded s11.mem →
      (∀ p, s11.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s11.mem.isLazyFree p = false) →
      (∀ j < k, s11.mem.read8 (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s11.mem.read8 p = m p) →
      (∀ ev ∈ evsPre, ev.low = e.state.sp ∧ ev.target = none) →
      evsPre.map Event.accesses = [[], []] ++ evAccesses64 a.dst a.src 0 (a.n / 64) →
      evsPre.length = 9 * (a.n / 64) + 2 →
      ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
        spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
        Returned e f ∧
        evs.map Event.accesses = expectedAccesses a ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        evs.length = 9 * (a.n / 64) + 4 * (a.n % 64) + 4 := by
    intro s11 evsPre k hk hk64 hwalkPre hs11_run hs11_pc hs11_sp hs11_x0 hs11_x1 hs11_x2
      hs11_x30 hs11_saved hs11_x18 hs11_load hs11_perm hs11_lazy hs11_copied hs11_rest
      hpreLow hpreAcc hpreLen
    have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
      rw [hprog, hs11_pc]
      exact (fetch_word_at e.base words0 s11.mem (hprog ▸ hs11_load) ⟨11, by decide⟩).trans
        (by simp [dec11])
    have hev11_acc : (e.mkEvent i11 s11).accesses = [] := by rw [hmk]; rfl
    have hev11_low : (e.mkEvent i11 s11).low = e.state.sp := by rw [hmk]; exact hs11_sp
    have hev11_tgt : (e.mkEvent i11 s11).target = none := by rw [hmk]; rfl
    have hr_lt : a.n % 64 < 64 := Nat.mod_lt _ (by decide)
    by_cases hr0 : a.n % 64 = 0
    · have hx2z : s11.readReg .W64 (.gpr 2#5) = 0#64 := by
        change s11.readReg64 (argReg 2) = 0#64
        rw [hs11_x2, hr0]
      let s16 := e.prog.evalInst i11 s11
      have hs12_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        dsimp [s16, i11, Arm64.Program.evalInst, execInstWithSvc]
        rw [hx2z]
        simp only [beq_self_eq_true, ↓reduceIte]
        show s11.pc + 0x14#64 = _
        rw [hs11_pc, BitVec.add_assoc]; congr 1
      have hs16_run : s16.status = .Running := by
        dsimp [s16, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hx2z]; exact hs11_run
      have hs16_mem : s16.mem = s11.mem := by
        dsimp [s16, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hx2z]; rfl
      have hs16_sp : s16.sp = e.state.sp := by
        dsimp [s16, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hx2z]; exact hs11_sp
      have hs16_reg : ∀ r, s16.readReg64 r = s11.readReg64 r := fun r => by
        dsimp [s16, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hx2z]; rfl
      have hs16_x30 : s16.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) :=
        (hs16_reg (argReg 30)).trans hs11_x30
      have hs16_saved : ∀ idx, 19 ≤ idx → idx ≤ 29 → s16.readReg64 (argReg idx) = e.state.readReg64 (argReg idx) :=
        fun idx h19 h29 => (hs16_reg (argReg idx)).trans (hs11_saved idx h19 h29)
      have hs16_x18 : s16.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        (hs16_reg (argReg 18)).trans hs11_x18
      have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
        rw [hprog, hs16_mem, hs12_pc]
        exact (fetch_word_at e.base words0 s11.mem (hprog ▸ hs11_load) ⟨16, by decide⟩).trans
          (by simp [dec16])
      let f := e.prog.evalInst i16 s16
      have hf_run : f.status = .Running := hs16_run
      have hf_mem : f.mem = s11.mem := hs16_mem
      have hf_pc : f.pc = ret e := by
        dsimp [f, i16, Arm64.Program.evalInst, execInstWithSvc]; exact hs16_x30
      let evs := evsPre ++ [e.mkEvent i11 s11, e.mkEvent i16 s16]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
        hwalkPre f [e.mkEvent i11 s11, e.mkEvent i16 s16]
          (dwalk_flat_step hs11_run hf11 rfl rfl (DWalk.last hs16_run hf16 rfl hf_run))
      have hev16_acc : (e.mkEvent i16 s16).accesses = [] := by rw [hmk]; rfl
      have hevs_acc : evs.map Event.accesses = expectedAccesses a := by
        simp [evs, hpreAcc, hev11_acc, hev16_acc, expectedAccesses, hr0, evAccesses1, List.append_assoc]
      have hevs_low : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none := by
        intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with h1 | rfl | rfl
        · exact hpreLow ev h1
        · exact ⟨hev11_low, hev11_tgt⟩
        · rw [hmk]; exact ⟨hs16_sp, rfl⟩
      have hevs_len : evs.length = 9 * (a.n / 64) + 4 * (a.n % 64) + 4 := by
        simp [evs, hpreLen, hr0]
      have hk_eq : k = a.n := by omega
      refine ⟨f, evs, hwalk, ?_, ⟨hf_pc, hs16_sp, hs16_saved, hs16_x18⟩, hevs_acc,
        fun ev hev => (hevs_low ev hev).2, hevs_len⟩
      apply guarantees_of_done e m a ⟨hfitD, hfitS, hord⟩ f evs
      · intro j hj; rw [hf_mem]
        exact hs11_copied j (hk_eq ▸ hj)
      · intro p hp; rw [hf_mem]
        apply hs11_rest p
        intro j hj heq; apply hp; rw [heq]
        have hjlt : a.dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
        change a.dst ≤ (addr (a.dst + j)).toNat ∧ (addr (a.dst + j)).toNat < a.dst + a.n
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt]; omega
      · exact hevs_low
      · exact hevs_acc
      · exact hevs_len
    · obtain ⟨r', hr'⟩ : ∃ r', a.n % 64 = r' + 1 := ⟨a.n % 64 - 1, by omega⟩
      have hne : (s11.readReg .W64 (.gpr 2#5) == 0#64) = false := by
        apply beq_false_of_ne
        change s11.readReg64 (argReg 2) ≠ 0#64
        rw [hs11_x2, hr']
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at ht
      let s12 := e.prog.evalInst i11 s11
      have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        dsimp [s12, i11, Arm64.Program.evalInst, execInstWithSvc]
        rw [hne]
        show s11.pc + 4#64 = _
        rw [hs11_pc]; exact pc_add_word e.base 11
      have hs12_run : s12.status = .Running := by
        dsimp [s12, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hne]; exact hs11_run
      have hs12_sp : s12.sp = e.state.sp := by
        dsimp [s12, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hne]; exact hs11_sp
      have hs12_reg : ∀ r, s12.readReg64 r = s11.readReg64 r := fun r => by
        dsimp [s12, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hne]; rfl
      have hs12_mem : s12.mem = s11.mem := by
        dsimp [s12, i11, Arm64.Program.evalInst, execInstWithSvc]; rw [hne]; rfl
      obtain ⟨f, evsTail, hwalkTail, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_copied, hf_rest,
          htail_low, htail_acc, htail_len⟩ :=
        tail_loop e m a ⟨hfitD, hfitS, hord⟩ hfix hadm r' k (by omega) s12 hs12_run hs12_pc hs12_sp
          ((hs12_reg (argReg 0)).trans hs11_x0)
          ((hs12_reg (argReg 1)).trans hs11_x1)
          (by simpa [hr'] using (hs12_reg (argReg 2)).trans hs11_x2)
          ((hs12_reg (argReg 30)).trans hs11_x30)
          (fun idx h19 h29 => (hs12_reg (argReg idx)).trans (hs11_saved idx h19 h29))
          ((hs12_reg (argReg 18)).trans hs11_x18)
          (hs12_mem ▸ hs11_load)
          (fun p => by rw [hs12_mem]; exact hs11_perm p)
          (fun p hp => by rw [hs12_mem]; exact hs11_lazy p hp)
          (by simpa [hs12_mem] using hs11_copied)
          (by simpa [hs12_mem] using hs11_rest)
      let evs := evsPre ++ (e.mkEvent i11 s11 :: evsTail)
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
        hwalkPre f (e.mkEvent i11 s11 :: evsTail) (dwalk_flat_step hs11_run hf11 rfl rfl hwalkTail)
      have hevs_acc : evs.map Event.accesses = expectedAccesses a := by
        simp [evs, hpreAcc, hev11_acc, htail_acc, expectedAccesses, hk64, hr', List.append_assoc]
      have hevs_low : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none := by
        intro ev hev
        simp only [evs, List.mem_append, List.mem_cons] at hev
        rcases hev with h1 | rfl | h2
        · exact hpreLow ev h1
        · exact ⟨hev11_low, hev11_tgt⟩
        · exact htail_low ev h2
      have hevs_len : evs.length = 9 * (a.n / 64) + 4 * (a.n % 64) + 4 := by
        simp [evs, hpreLen, htail_len, hr']; omega
      refine ⟨f, evs, hwalk, ?_, ⟨hf_pc, hf_sp, hf_saved, hf_x18⟩, hevs_acc,
        fun ev hev => (hevs_low ev hev).2, hevs_len⟩
      exact guarantees_of_done e m a ⟨hfitD, hfitS, hord⟩ f evs hf_copied hf_rest
        hevs_low hevs_acc hevs_len
  -- Dispatch on `a.n < 64` vs `64 ≤ a.n`
  have hpre01_walk : ∀ t evs', DWalk e.prog e.mkEvent 0 s2 t evs' →
      DWalk e.prog e.mkEvent 0 e.state t ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs') := by
    intro t evs' hw
    exact dwalk_flat_step hadm.running hf0 rfl rfl (dwalk_flat_step hs1_run hf1 rfl rfl hw)
  have hpre01_low : ∀ ev ∈ [e.mkEvent i0 e.state, e.mkEvent i1 s1],
      ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev
    rw [hmk] at hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨hs1_sp, rfl⟩
  have hpre01_acc : [e.mkEvent i0 e.state, e.mkEvent i1 s1].map Event.accesses = [[], []] := by
    rw [hmk]; rfl
  by_cases hlt : a.n < 64
  · have hq0 : a.n / 64 = 0 := Nat.div_eq_of_lt hlt
    have hr_eq : a.n % 64 = a.n := Nat.mod_eq_of_lt hlt
    have hs2_pc11 : s2.pc = e.base + BitVec.ofNat 64 (4 * 11) := by simpa [hlt] using hs2_pc
    exact finish_from_s11 s2 [e.mkEvent i0 e.state, e.mkEvent i1 s1] 0 (by omega) (by simp [hq0])
      hpre01_walk hs2_run hs2_pc11 hs2_sp
      (by simpa using (hs2_reg (argReg 0)).trans hx0)
      (by simpa using (hs2_reg (argReg 1)).trans hx1)
      (by simpa [hr_eq] using (hs2_reg (argReg 2)).trans hx2)
      ((hs2_reg (argReg 30)).trans rfl)
      (fun idx _ _ => hs2_reg (argReg idx))
      (hs2_reg (argReg 18))
      (hs2_mem ▸ hadm.loaded)
      (fun p => by rw [hs2_mem])
      (fun p hp => by rw [hs2_mem]; exact hp)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun p _ => by rw [hs2_mem]; exact hadm.memory p)
      hpre01_low (by simpa [hq0, evAccesses64] using hpre01_acc) (by simp [hq0])
  · have hge : 64 ≤ a.n := by omega
    obtain ⟨q', hq'⟩ : ∃ q', a.n / 64 = q' + 1 := ⟨a.n / 64 - 1, by
      have := Nat.div_pos hge (by decide : 0 < 64); omega⟩
    have hdiv_mod : 64 * (q' + 1) + a.n % 64 = a.n := by
      have := Nat.div_add_mod a.n 64
      rw [hq'] at this; exact this
    have hs2_pc2 : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by simpa [hlt] using hs2_pc
    obtain ⟨s11, evs64, hwalk64, hs11_run, hs11_pc, hs11_sp, hs11_x0, hs11_x1, hs11_x2,
        hs11_x30, hs11_saved, hs11_x18, hs11_load, hs11_perm, hs11_lazy, hs11_copied, hs11_rest,
        h64_low, h64_acc, h64_len⟩ :=
      simd_loop e m a ⟨hfitD, hfitS, hord⟩ hfix hadm q' (a.n % 64) 0 (by omega)
        (Nat.mod_lt _ (by decide)) s2 hs2_run hs2_pc2 hs2_sp
        (by simpa using (hs2_reg (argReg 0)).trans hx0)
        (by simpa using (hs2_reg (argReg 1)).trans hx1)
        (by simpa [hdiv_mod] using (hs2_reg (argReg 2)).trans hx2)
        ((hs2_reg (argReg 30)).trans rfl)
        (fun idx _ _ => hs2_reg (argReg idx))
        (hs2_reg (argReg 18))
        (hs2_mem ▸ hadm.loaded)
        (fun p => by rw [hs2_mem])
        (fun p hp => by rw [hs2_mem]; exact hp)
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
        (fun p _ => by rw [hs2_mem]; exact hadm.memory p)
    refine finish_from_s11 s11 ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs64)
      (64 * (q' + 1)) (by omega) (by rw [hq']) ?_ hs11_run hs11_pc hs11_sp
      (by simpa using hs11_x0) (by simpa using hs11_x1) hs11_x2 hs11_x30 hs11_saved hs11_x18
      hs11_load hs11_perm hs11_lazy
      (by simpa using hs11_copied) (by simpa using hs11_rest) ?_ ?_ ?_
    · intro f evs' hw
      simpa [List.append_assoc] using hpre01_walk f (evs64 ++ evs') (hwalk64 f evs' hw)
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hpre01_low ev h1
      · exact h64_low ev h2
    · simp only [List.map_append, hpre01_acc, h64_acc, hq']
    · simp [h64_len, hq']

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  change ∀ (e₁ e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂, spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    machine.exec e₁ f₁ r₁ → machine.exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _ ⟨evs₁, hw₁, hp₁⟩ ⟨evs₂, hw₂, hp₂⟩
  obtain ⟨f₁', evs₁', hwalk₁, _, _, hacc₁, htgt₁, hlen₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hwalk₂, _, _, hacc₂, htgt₂, hlen₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hwalk₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hwalk₂
  rw [hp₁, hp₂]
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p
    simp only [Contract.stack, hpub.2.2.2.1, hpub.2.2.2.2.2.1]
  have himg_eq : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := by
    intro p
    simp only [Contract.image, Within, hpub.1, hpub.2.1]
  have hfilt : ∀ p, (!decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (!decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    intro p
    have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
      by_cases h : Contract.stack e₁ p
      · have h2 := (hstk_eq p).mp h; simp [h, h2]
      · have h2 : ¬Contract.stack e₂ p := fun h' => h ((hstk_eq p).mpr h')
        simp [h, h2]
    have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
      by_cases h : Contract.image e₁ p
      · have h2 := (himg_eq p).mp h; simp [h, h2]
      · have h2 : ¬Contract.image e₂ p := fun h' => h ((himg_eq p).mpr h')
        simp [h, h2]
    rw [hs, hi]
  have hflat_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    have hf : ∀ (l : List Event), l.flatMap Event.accesses = (l.map Event.accesses).flatten := by
      intro l; induction l <;> simp [*]
    rw [hf, hf, hacc₁, hacc₂]
  have hcalls1 : Contract.calls e₁ evs₁ = [] := calls_eq_nil_of_all e₁ evs₁ htgt₁
  have hcalls2 : Contract.calls e₂ evs₂ = [] := calls_eq_nil_of_all e₂ evs₂ htgt₂
  refine ⟨?_, ?_, by simp [project, hcalls1, hcalls2], rfl, by simp [project, hlen₁, hlen₂]⟩
  · change Contract.dataBytes e₁ false evs₁ = Contract.dataBytes e₂ false evs₂
    unfold Contract.dataBytes
    rw [hflat_eq]
    exact List.filter_congr (fun p _ => hfilt p)
  · change Contract.dataBytes e₁ true evs₁ = Contract.dataBytes e₂ true evs₂
    unfold Contract.dataBytes
    rw [hflat_eq]
    exact List.filter_congr (fun p _ => hfilt p)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let a : Args := ⟨0x20000, 0x30000, 4⟩
  let mem : Arm64.Memory :=
    ⟨fun p =>
      if Within a.src a.n p then some (some Perm.ro, 0x55#8)
      else if Within a.dst a.n p then some (some Perm.rw, 0#8)
      else codeMem.cells p⟩
  let rf0 : RegFile :=
    ((RegFile.empty.write 0#5 (addr a.dst)).write 1#5 (addr a.src)).write 2#5 (addr a.n)
  let st : Arm64.State :=
    { (default : Arm64.State) with
      pc := base
      sp := 0x10000#64
      regs := rf0
      mem := mem
      status := .Running }
  let e : Env :=
    { state := st
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcodeLen : prog.code.length = 68 := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 68
    rw [ofWords_code_length, Array.length_toList, words0_size]
  have hloadCode : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hload : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hloadCode ⊢
    refine ⟨hloadCode.1, hloadCode.2.1, fun i hi => ?_⟩
    have hc := hloadCode.2.2 i hi
    have hi68 : i < 68 := hcodeLen ▸ hi
    have hns : ¬Within a.src a.n (prog.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [prog, Arm64.Program.ofWords, a]
      rw [BitVec.toNat_add, show base.toNat = 0x1000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
      omega
    have hnd : ¬Within a.dst a.n (prog.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [prog, Arm64.Program.ofWords, a]
      rw [BitVec.toNat_add, show base.toNat = 0x1000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
      omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp [hns, hnd]
    simpa [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, hcell] using hc
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨show 0x20000 + 4 ≤ 2 ^ 64 by decide, show 0x30000 + 4 ≤ 2 ^ 64 by decide,
      Or.inl (Or.inl (show 0x20000 + 4 ≤ 0x30000 by decide))⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := hload
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, e, st] at hp
        change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hp
        omega
      dataApart := fun p hp => by
        have h' : Within a.dst a.n p := hp
        unfold Within at h'; dsimp only [a] at h'
        change ¬Within e.base.toNat e.textBytes p
        unfold Within; dsimp only [e]; rw [show base.toNat = 0x1000 from rfl, words0_size]; omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, st] at hp
        change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hp
        omega
      readPerm := fun p hp => by
        have h' : Within a.src a.n p := hp
        have hcell : mem.cells p = some (some Perm.ro, 0x55#8) := by
          dsimp only [mem]; simp [h']
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, e, st]
        rw [hcell]; rfl
      writePerm := fun p hp => by
        have h' : Within a.dst a.n p := hp
        have hns : ¬Within a.src a.n p := by
          unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hns, h']
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
          Arm64.Memory.rawPerm, e, st]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_copy

namespace Lantern.ARM64.lantern_copy

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Copy.Args :=
  Lantern.Proofs.ARM64.lantern_copy.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Copy.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_copy.stepBound

theorem equal : Lantern.Reference.Copy.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_copy.equal

theorem publicTrace : Lantern.Reference.Copy.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_copy.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Copy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_copy.nonVacuity

end Lantern.ARM64.lantern_copy
