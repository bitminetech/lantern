import LanternReference.IsActiveValidator
import LanternModels.ARM64
import LanternModels.ARM64.lantern_is_active_validatorImage
import LanternProofs.ARM64.Contract

/-!
Full equivalence, public-trace non-interference, and non-vacuity proofs for
`lantern_is_active_validator` on ARM64 (`Armv8.0-A`, AAPCS64).

Covers all 7 `ARCHITECTURE.md` §8 guarantee groups against
`Lantern.Reference.IsActiveValidator.spec` (`EthLib.Consensus.isActiveValidator`).
-/
namespace Lantern.ARM64.lantern_is_active_validator

open Arm64
open Lantern.Reference
open Lantern.Reference.IsActiveValidator
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract

def imageWords : List (BitVec 32) :=
  Lantern.Models.ARM64.lantern_is_active_validator.words0.toList

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def fixEnv (e : Env) : Prop :=
  e.textBytes = 36 ∧
  e.entryOffset = 0 ∧
  e.prog = Arm64.Program.ofWords e.base imageWords ∧
  e.mkEvent = mkEvent

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem imageWords_len : imageWords.length = 9 := by decide
private theorem code_len_ofWords (b : BitVec 64) :
    (Arm64.Program.ofWords b imageWords).code.length = 36 := by
  rw [show (Arm64.Program.ofWords b imageWords).code =
      (Arm64.Program.ofWords 0#64 imageWords).code from rfl]
  decide

private def w0 : BitVec 32 := 0xf9400023#32
private def w1 : BitVec 32 := 0xf9403404#32
private def w2 : BitVec 32 := 0xf9403805#32
private def w3 : BitVec 32 := 0xeb03009f#32
private def w4 : BitVec 32 := 0xfa459062#32
private def w5 : BitVec 32 := 0x9a9f27e6#32
private def w6 : BitVec 32 := 0xf9000046#32
private def w7 : BitVec 32 := 0xd2800000#32
private def w8 : BitVec 32 := 0xd65f03c0#32

private def i0 : Arm64.Instr :=
  .ldr .W64 .X64 false (Reg.gpr 3#5) (.Offset (Reg.gpr 1#5) 0#64)
private def i1 : Arm64.Instr :=
  .ldr .W64 .X64 false (Reg.gpr 4#5) (.Offset (Reg.gpr 0#5) 104#64)
private def i2 : Arm64.Instr :=
  .ldr .W64 .X64 false (Reg.gpr 5#5) (.Offset (Reg.gpr 0#5) 112#64)
private def i3 : Arm64.Instr :=
  .addSubShift .W64 .SUBS .xzr (Reg.gpr 4#5) (Reg.gpr 3#5) .LSL 0
private def i4 : Arm64.Instr :=
  .condCompareReg .W64 true (Reg.gpr 3#5) (Reg.gpr 5#5) 0x2#4 .LS
private def i5 : Arm64.Instr :=
  .condSelect .W64 .CSINC (Reg.gpr 6#5) .xzr .xzr .CS
private def i6 : Arm64.Instr :=
  .str .X64 (Reg.gpr 6#5) (.Offset (Reg.gpr 2#5) 0#64)
private def i7 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (Reg.gpr 0#5) 0#16 0
private def i8 : Arm64.Instr :=
  .ret (Reg.gpr 30#5)

private theorem dec0 : decode w0 = some i0 := by decide
private theorem dec1 : decode w1 = some i1 := by decide
private theorem dec2 : decode w2 = some i2 := by decide
private theorem dec3 : decode w3 = some i3 := by decide
private theorem dec4 : decode w4 = some i4 := by decide
private theorem dec5 : decode w5 = some i5 := by decide
private theorem dec6 : decode w6 = some i6 := by decide
private theorem dec7 : decode w7 = some i7 := by decide
private theorem dec8 : decode w8 = some i8 := by decide

private theorem word_bytes_reconstruct (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · simp [h8]
  · by_cases h16 : k - 8 < 8
    · simp [h8, h16, show 8 + (k - 8) = k by omega]
    · by_cases h24 : k - 8 - 8 < 8
      · simp [h8, h16, h24, show 16 + (k - 8 - 8) = k by omega]
      · simp [h8, h16, h24, show k - 8 - 8 - 8 < 8 by omega,
          show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem code_word_byte0 (idx : Nat) (h : idx < 9) :
    (Arm64.Program.ofWords 0#64 imageWords).code[4 * idx]! = (imageWords[idx]!).extractLsb' 0 8 := by
  match idx with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | _ + 9 => omega

private theorem code_word_byte1 (idx : Nat) (h : idx < 9) :
    (Arm64.Program.ofWords 0#64 imageWords).code[4 * idx + 1]! = (imageWords[idx]!).extractLsb' 8 8 := by
  match idx with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | _ + 9 => omega

private theorem code_word_byte2 (idx : Nat) (h : idx < 9) :
    (Arm64.Program.ofWords 0#64 imageWords).code[4 * idx + 2]! = (imageWords[idx]!).extractLsb' 16 8 := by
  match idx with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | _ + 9 => omega

private theorem code_word_byte3 (idx : Nat) (h : idx < 9) :
    (Arm64.Program.ofWords 0#64 imageWords).code[4 * idx + 3]! = (imageWords[idx]!).extractLsb' 24 8 := by
  match idx with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | _ + 9 => omega

private theorem ofWords_code_eq (b : BitVec 64) :
    (Arm64.Program.ofWords b imageWords).code = (Arm64.Program.ofWords 0#64 imageWords).code := rfl

private theorem fetchAt (e : Env) (m : Arm64.Memory) (idx : Nat) (hIdx : idx < 9)
    (w : BitVec 32) (hw : imageWords[idx]! = w) (inst : Arm64.Instr) (hDec : decode w = some inst)
    (hFix : fixEnv e)
    (hAlign : e.base.toNat % 4 = 0)
    (hBound : e.base.toNat + 36 ≤ 2 ^ 64)
    (hBytes : ∀ i < 36,
      m.read8 (e.base + BitVec.ofNat 64 i) = (Arm64.Program.ofWords e.base imageWords).code[i]! ∧
      m.perm (e.base + BitVec.ofNat 64 i) = some Perm.rx) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = some inst := by
  rcases hFix with ⟨_, _, hProg, _⟩
  rw [hProg]
  have hExt : (Arm64.Program.ofWords e.base imageWords).externAt? (e.base + BitVec.ofNat 64 (4 * idx)) = none := by
    simp [Arm64.Program.externAt?, Arm64.Program.hookAtOff?, Arm64.Program.ofWords]
  have hMod : ¬((e.base + BitVec.ofNat 64 (4 * idx)).toNat % 4 ≠ 0) := by
    simp only [Decidable.not_not, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + 4 * idx < 2 ^ 64)]
    omega
  have hOffAdd : ∀ j < 4, (e.base + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 j =
      e.base + BitVec.ofNat 64 (4 * idx + j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp0 := hBytes (4 * idx + 0) (by omega)
  have hp1 := hBytes (4 * idx + 1) (by omega)
  have hp2 := hBytes (4 * idx + 2) (by omega)
  have hp3 := hBytes (4 * idx + 3) (by omega)
  have hExec : m.canExec (e.base + BitVec.ofNat 64 (4 * idx)) 4 = true := by
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true]
    have e0 : (e.base + BitVec.ofNat 64 (4 * idx)) = e.base + BitVec.ofNat 64 (4 * idx + 0) := rfl
    have e1 : (e.base + BitVec.ofNat 64 (4 * idx)) + 1#64 = e.base + BitVec.ofNat 64 (4 * idx + 1) :=
      (hOffAdd 1 (by omega))
    have e2 : (e.base + BitVec.ofNat 64 (4 * idx)) + 1#64 + 1#64 = e.base + BitVec.ofNat 64 (4 * idx + 2) := by
      rw [BitVec.add_assoc, show (1#64 + 1#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl]
      exact hOffAdd 2 (by omega)
    have e3 : (e.base + BitVec.ofNat 64 (4 * idx)) + 1#64 + 1#64 + 1#64 = e.base + BitVec.ofNat 64 (4 * idx + 3) := by
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (1#64 + (1#64 + 1#64) : BitVec 64) = BitVec.ofNat 64 3 from rfl]
      exact hOffAdd 3 (by omega)
    rw [e3, hp3.2, e2, hp2.2, e1, hp1.2, e0, hp0.2]
    decide
  have hR32 : m.read32 (e.base + BitVec.ofNat 64 (4 * idx)) = w := by
    simp only [Arm64.Memory.read32]
    rw [show (e.base + BitVec.ofNat 64 (4 * idx)) + 0#64 = e.base + BitVec.ofNat 64 (4 * idx + 0) by
        rw [BitVec.add_zero]; rfl,
      show (e.base + BitVec.ofNat 64 (4 * idx)) + 1#64 = e.base + BitVec.ofNat 64 (4 * idx + 1) by
        simpa using hOffAdd 1 (by omega),
      show (e.base + BitVec.ofNat 64 (4 * idx)) + 2#64 = e.base + BitVec.ofNat 64 (4 * idx + 2) by
        simpa using hOffAdd 2 (by omega),
      show (e.base + BitVec.ofNat 64 (4 * idx)) + 3#64 = e.base + BitVec.ofNat 64 (4 * idx + 3) by
        simpa using hOffAdd 3 (by omega)]
    rw [hp0.1, hp1.1, hp2.1, hp3.1, ofWords_code_eq]
    simp only [Nat.add_zero]
    rw [code_word_byte0 idx hIdx, code_word_byte1 idx hIdx,
      code_word_byte2 idx hIdx, code_word_byte3 idx hIdx, hw]
    exact word_bytes_reconstruct w
  rw [Arm64.Program.fetchMem, hExt]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  have hNoExec : ¬((!m.canExec (e.base + BitVec.ofNat 64 (4 * idx)) 4) = true) := by simp [hExec]
  simp only [eq_false hMod, eq_false hNoExec, ite_false, hR32, hDec]

private theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem allNoLazyFree_of_canRead1 {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, allNoLazyFree_of_canRead1 n fun j hj => ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
        Bool.and_true, BitVec.add_zero] at h0
      exact h0.2
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact h (j + 1) (by omega)

private theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_canRead1 8 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv8_append_toNat {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
  have hEq : hi ++ lo = (hi.setWidth (n + 8) <<< 8) ||| lo.setWidth (n + 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h8 : k < 8
    · simp [h8, hk]
    · simp [h8, show 8 ≤ k by omega, hk, show k - 8 < n + 8 by omega]
  have hAnd : (hi.setWidth (n + 8) <<< 8) &&& lo.setWidth (n + 8) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      show (0 : BitVec (n + 8)).getLsbD k = false by simp]
    by_cases h8 : k < 8
    · have hLt : ¬(8 ≤ k) := by omega
      simp [hLt]
    · have hLo : lo.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hLo]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero _ _ hAnd
  rw [hEq, ← hAdd, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hHi : hi.toNat < 2 ^ n := hi.isLt
  have hLo : lo.toNat < 256 := lo.isLt
  have hPowLe : 2 ^ n ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowLo : 256 ≤ 2 ^ (n + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hHiLt : hi.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hHi hPowLe
  have hLoLt : lo.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hLo hPowLo
  have hMulLt : hi.toNat * 256 < 2 ^ (n + 8) := by
    rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
    exact Nat.mul_lt_mul_of_pos_right hHi (by decide)
  have hPowSum : hi.toNat * 256 + lo.toNat < 2 ^ (n + 8) := by
    calc hi.toNat * 256 + lo.toNat < hi.toNat * 256 + 256 := Nat.add_lt_add_left hLo _
      _ = (hi.toNat + 1) * 256 := by omega
      _ ≤ 2 ^ n * 256 := Nat.mul_le_mul_right 256 hHi
      _ = 2 ^ (n + 8) := by rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
  rw [Nat.mod_eq_of_lt hHiLt, Nat.mod_eq_of_lt hLoLt,
    Nat.shiftLeft_eq, show 2 ^ 8 = 256 by decide,
    Nat.mod_eq_of_lt hMulLt, Nat.mod_eq_of_lt hPowSum]

private theorem read64_toNat_eq (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (hm : ∀ p, mem.read8 p = m p)
    (a : Nat) : (mem.read64 (addr a)).toNat = u64At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read64, u64At, readLE]
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat, bv8_append_toNat,
    bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  omega

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, h]

private theorem perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell =>
      rcases cell with ⟨op, _⟩
      cases op <;> rfl
  · simp [Arm64.Memory.perm, Arm64.Memory.write8, hpa]

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem read8_write64_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (p : BitVec 64) (hOut : ¬Within base 8 p) :
    (m.write64 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq]
    exact addr_within_sub hFits (off := 0) (by omega) hj
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hNe 7 (by omega)), read8_write8_ne _ _ (hNe 6 (by omega)),
    read8_write8_ne _ _ (hNe 5 (by omega)), read8_write8_ne _ _ (hNe 4 (by omega)),
    read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

private theorem read8_write64_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write64]
  have h01234567 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h01234567 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (hAddr 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (hAddr 2).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      show addr (base + 3) = addr base + 3#64 by exact (hAddr 3).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      show addr (base + 4) = addr base + 4#64 by exact (hAddr 4).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      show addr (base + 5) = addr base + 5#64 by exact (hAddr 5).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      show addr (base + 6) = addr base + 6#64 by exact (hAddr 6).symm, read8_write8_eq]
  · rw [show addr (base + 7) = addr base + 7#64 by exact (hAddr 7).symm, read8_write8_eq]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hSum]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hTr : ∀ v : BitVec 64, (v == 0#64) = decide (v.toNat = 0) := fun v => by
    cases hv : v == 0#64
    · simp only [beq_eq_false_iff_ne] at hv
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      intro h; exact hv (BitVec.eq_of_toNat_eq (by simpa using h))
    · simp only [beq_iff_eq] at hv; subst hv; decide
  simp only [BitVec.zeroExtend] at hSum
  rw [hTr]; simp only [BitVec.truncate, BitVec.toNat_setWidth, hSum]
  by_cases heq : x.toNat = y.toNat
  · have hy2 : y.toNat ≤ 2 ^ 64 := by omega
    simp [heq, hy2]
  · simp [heq]; omega

private theorem condHolds_ls_sub (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hle : x.toNat ≤ y.toNat
  · by_cases heq : x.toNat = y.toNat
    · simp [heq]
    · have hny : ¬(y.toNat ≤ x.toNat) := by omega
      simp [hle, heq, hny]
  · have hyx : y.toNat ≤ x.toNat := by omega
    have hne : x.toNat ≠ y.toNat := by omega
    simp [hle, hyx, hne]

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem dwalk_last_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (isret : isReturn i = true) (hs' : s' = prog.evalInst i s) (alive : s'.status = .Running) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'; exact .last running fetched isret alive

private theorem dwalk_step_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {d : Nat} {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (inner : ¬(isReturn i = true ∧ d = 0)) (hs1 : s1 = prog.evalInst i s)
    (rest : DWalk prog mkEv (depthAfter i d) s1 t evs) :
    DWalk prog mkEv d s t (mkEv i s :: evs) := by
  subst hs1; exact .step running fetched inner rest

private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = 9 ∧
      (f.readReg64 (argReg 0)).toNat = 0 ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (if activeBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (([addr a.epoch, addr (a.validator + 104), addr (a.validator + 112)].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls = [] := by
  rcases hEnt with ⟨_, hVFits, _, hEFits, _, hOFits, _, _⟩
  rcases hFix with ⟨hText, hOff, hProg, hMkEv⟩
  have hLoaded : e.state.mem.read8 = e.state.mem.read8 := rfl
  have hCode : e.base.toNat % 4 = 0 ∧ e.base.toNat + 36 ≤ 2 ^ 64 ∧
      ∀ i < 36, e.state.mem.read8 (e.base + BitVec.ofNat 64 i) =
          (Arm64.Program.ofWords e.base imageWords).code[i]! ∧
        e.state.mem.perm (e.base + BitVec.ofNat 64 i) = some Perm.rx := by
    have cl := hAdm.loaded
    unfold Arm64.Program.CodeLoaded at cl
    have hb : e.prog.base = e.base := by rw [hProg]; rfl
    have hl : e.prog.code.length = 36 := by rw [hProg]; exact code_len_ofWords e.base
    refine ⟨by rw [← hb]; exact cl.1, by rw [← hb, ← hl]; exact cl.2.1, fun i hi => ?_⟩
    have hc := cl.2.2 i (by rw [hl]; exact hi)
    refine ⟨?_, by rw [← hb]; exact hc.2.1⟩
    have hc1 := hc.1
    rw [hb, ← getElem!_pos _ _ (by rw [hl]; exact hi), hProg] at hc1
    exact hc1
  have hAlign := hCode.1
  have hBound36 := hCode.2.1
  have hBytes := hCode.2.2
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hAdm.pc, hOff]
  have hX0 : e.state.readReg64 (argReg 0) = addr a.validator :=
    hAdm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (argReg 1) = addr a.epoch :=
    hAdm.argRegs 1 (by simp [argsList])
  have hX2 : e.state.readReg64 (argReg 2) = addr a.out :=
    hAdm.argRegs 2 (by simp [argsList])
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hActRead : ∀ j < 8, spec.readable m a (addr (a.validator + 104) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 104) (by omega) hj)
  have hExRead : ∀ j < 8, spec.readable m a (addr (a.validator + 112) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 112) (by omega) hj)
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hCanR_ep : e.state.mem.canRead (addr a.epoch) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.epoch) fun j hj => hAdm.readPerm _ (hEpochRead j hj)
  have hCanR_act : e.state.mem.canRead (addr (a.validator + 104)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 104)) fun j hj => hAdm.readPerm _ (hActRead j hj)
  have hCanR_ex : e.state.mem.canRead (addr (a.validator + 112)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 112)) fun j hj => hAdm.readPerm _ (hExRead j hj)
  have hCanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).2
  have h104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have h112 : addr a.validator + 112#64 = addr (a.validator + 112) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  let epVal := e.state.mem.read64 (addr a.epoch)
  let actVal := e.state.mem.read64 (addr (a.validator + 104))
  let exVal := e.state.mem.read64 (addr (a.validator + 112))
  -- Step 0: ldr x3, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0]; exact fetchAt e e.state.mem 0 (by decide) w0 rfl i0 dec0 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have s1_eq : s1 = { e.state with regs := e.state.regs.write 3#5 epVal, pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hX1' : e.state.regs.read 1#5 = addr a.epoch := by
      simpa [argReg, Arm64.State.readReg64] using hX1
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Arm64.State.readReg64, beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false,
      hX1', BitVec.add_zero, MemWidth.bytes, hCanR_ep, Bool.not_true, Bool.false_eq_true,
      show (3#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 1: ldr x4, [x0, #104]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [s1_eq]; exact fetchAt e e.state.mem 1 (by decide) w1 rfl i1 dec1 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_x0 : s1.readReg64 (Reg.gpr 0#5) = addr a.validator := by
    rw [s1_eq]; simp [Arm64.State.readReg64, regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  have s2_eq : s2 = { s1 with regs := s1.regs.write 4#5 actVal, pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, s1_x0, h104,
      MemWidth.bytes, show s1.mem = e.state.mem by rw [s1_eq], hCanR_act, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 2: ldr x5, [x0, #112]
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [s2_eq, s1_eq]; exact fetchAt e e.state.mem 2 (by decide) w2 rfl i2 dec2 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s2_x0 : s2.readReg64 (Reg.gpr 0#5) = addr a.validator := by
    rw [s2_eq]; simp [Arm64.State.readReg64, regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]
    exact s1_x0
  have s3_eq : s3 = { s2 with regs := s2.regs.write 5#5 exVal, pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, s2_x0, h112,
      MemWidth.bytes, show s2.mem = e.state.mem by rw [s2_eq, s1_eq], hCanR_ex, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 3: cmp x4, x3
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 3 (by decide) w3 rfl i3 dec3 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s3_x3 : s3.readReg64 (Reg.gpr 3#5) = epVal := by
    rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5), s1_eq, regFile_read_write_same]
  have s3_x4 : s3.readReg64 (Reg.gpr 4#5) = actVal := by
    rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s2_eq, regFile_read_write_same]
  have s4_eq : s4 = { s3 with
      pstate := (AddWithCarry64 actVal (~~~epVal) true).2,
      pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i3, execAddSubShift, Arm64.State.readReg, s3_x4, s3_x3, shiftVal, shift64,
      Nat.mod_eq_of_lt (by decide : 0 < 64), BitVec.shiftLeft_zero, evalAddSub, ite_true,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 4: ccmp x3, x5, #2, ls
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 4 (by decide) w4 rfl i4 dec4 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s4_x3 : s4.readReg64 (Reg.gpr 3#5) = epVal := by rw [s4_eq]; exact s3_x3
  have s4_x5 : s4.readReg64 (Reg.gpr 5#5) = exVal := by
    rw [s4_eq, s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  let ps4 : PState :=
    if actVal.toNat ≤ epVal.toNat then (AddWithCarry64 epVal (~~~exVal) true).2
    else PState.ofBits4 0x2#4
  have s5_eq : s5 = { s4 with pstate := ps4, pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hCond : ConditionHolds .LS s4.pstate = decide (actVal.toNat ≤ epVal.toNat) := by
      rw [s4_eq]; exact condHolds_ls_sub actVal epVal
    simp only [i4, execCondCompare, hCond, Arm64.State.readReg, s4_x3, s4_x5, evalAddSub,
      Arm64.State.setPState, Arm64.State.advancePC,
      show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq]]
    by_cases hle : actVal.toNat ≤ epVal.toNat
    · simp only [ps4, hle, decide_true, ite_true]
      congr 1; rw [BitVec.add_assoc]; rfl
    · simp only [ps4, hle, decide_false, Bool.false_eq_true, ite_false]
      congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 5: cset x6, lo (CSINC x6, xzr, xzr, CS)
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 5 (by decide) w5 rfl i5 dec5 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  let resBit : BitVec 64 := if actVal.toNat ≤ epVal.toNat ∧ epVal.toNat < exVal.toNat then 1#64 else 0#64
  have hPs4c : ps4.c = !(decide (actVal.toNat ≤ epVal.toNat ∧ epVal.toNat < exVal.toNat)) := by
    simp only [ps4]
    by_cases hle : actVal.toNat ≤ epVal.toNat
    · simp only [hle, ite_true, addWithCarry64_sub_c]
      by_cases hlt : epVal.toNat < exVal.toNat
      · have hnle : ¬(exVal.toNat ≤ epVal.toNat) := by omega
        simp [hlt, hnle]
      · have hge : exVal.toNat ≤ epVal.toNat := by omega
        simp [hlt, hge]
    · simp [hle, PState.ofBits4]
  have s6_eq : s6 = { s5 with regs := s5.regs.write 6#5 resBit, pc := e.base + BitVec.ofNat 64 (4 * 6) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i5, execCondSelect, ConditionHolds, show s5.pstate = ps4 by rw [s5_eq], hPs4c,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq]]
    by_cases hAct : actVal.toNat ≤ epVal.toNat ∧ epVal.toNat < exVal.toNat
    · simp [resBit, hAct, BitVec.add_assoc]
    · simp [resBit, hAct, BitVec.add_assoc]
  -- Step 6: str x6, [x2]
  have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    exact fetchAt e e.state.mem 6 (by decide) w6 rfl i6 dec6 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hBytes
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have s6_x2 : s6.readReg64 (Reg.gpr 2#5) = addr a.out := by
    rw [s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5), s5_eq, s4_eq, s3_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  have s6_x6 : s6.readReg64 (Reg.gpr 6#5) = resBit := by
    rw [s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  have s7_eq : s7 = { s6 with
      mem := e.state.mem.write64 (addr a.out) resBit,
      pc := e.base + BitVec.ofNat 64 (4 * 7) } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i6, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, s6_x2, s6_x6,
      show addr a.out + 0#64 = addr a.out by simp, MemWidth.bytes,
      show s6.mem = e.state.mem by rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq],
      hCanW_out, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  have hCodeWriteOk : ∀ i < 36,
      s7.mem.read8 (e.base + BitVec.ofNat 64 i) = (Arm64.Program.ofWords e.base imageWords).code[i]! ∧
      s7.mem.perm (e.base + BitVec.ofNat 64 i) = some Perm.rx := by
    intro i hi
    rw [s7_eq]
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      exact hAdm.dataApart (e.base + BitVec.ofNat 64 i) hw (by
        show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [hText]
        simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        omega)
    exact ⟨by rw [read8_write64_outside _ _ hOFits _ _ hNotW]; exact (hBytes i hi).1,
      by rw [perm_write64]; exact (hBytes i hi).2⟩
  -- Step 7: mov x0, #0
  have f7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq]]
    exact fetchAt e s7.mem 7 (by decide) w7 rfl i7 dec7 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hCodeWriteOk
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have s8_eq : s8 = { s7 with regs := s7.regs.write 0#5 0#64, pc := e.base + BitVec.ofNat 64 (4 * 8) } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i7, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 8: ret
  have f8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq], show s8.mem = s7.mem by rw [s8_eq]]
    exact fetchAt e s7.mem 8 (by decide) w8 rfl i8 dec8 ⟨hText, hOff, hProg, hMkEv⟩ hAlign hBound36 hCodeWriteOk
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 31#5 →
      s8.readReg64 (Reg.gpr r) = e.state.readReg64 (Reg.gpr r) := by
    intro r h0 h3 h4 h5 h6 h31
    have h1 : s1.readReg64 (Reg.gpr r) = e.state.readReg64 (Reg.gpr r) := by
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h3
    have h2 : s2.readReg64 (Reg.gpr r) = s1.readReg64 (Reg.gpr r) := by
      rw [s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h3s : s3.readReg64 (Reg.gpr r) = s2.readReg64 (Reg.gpr r) := by
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h5
    have h4s : s4.readReg64 (Reg.gpr r) = s3.readReg64 (Reg.gpr r) := by rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h5s : s5.readReg64 (Reg.gpr r) = s4.readReg64 (Reg.gpr r) := by rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h6s : s6.readReg64 (Reg.gpr r) = s5.readReg64 (Reg.gpr r) := by
      rw [s6_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h6
    have h7s : s7.readReg64 (Reg.gpr r) = s6.readReg64 (Reg.gpr r) := by rw [s7_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h8s : s8.readReg64 (Reg.gpr r) = s7.readReg64 (Reg.gpr r) := by
      rw [s8_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h0
    exact h8s.trans (h7s.trans (h6s.trans (h5s.trans (h4s.trans (h3s.trans (h2.trans h1))))))
  have s8_lr : s8.readReg64 (Reg.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = Reg.gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s9_eq : s9 = { s8 with pc := ret e } := by
    rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i8, s8_lr, Arm64.State.setPC]
  have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
  have hSt3 : s3.status = .Running := by rw [s3_eq]; exact hSt2
  have hSt4 : s4.status = .Running := by rw [s4_eq]; exact hSt3
  have hSt5 : s5.status = .Running := by rw [s5_eq]; exact hSt4
  have hSt6 : s6.status = .Running := by rw [s6_eq]; exact hSt5
  have hSt7 : s7.status = .Running := by rw [s7_eq]; exact hSt6
  have hSt8 : s8.status = .Running := by rw [s8_eq]; exact hSt7
  have hStatus9 : s9.status = .Running := by rw [s9_eq]; exact hSt8
  have hSp1 : s1.sp = e.state.sp := by rw [s1_eq]
  have hSp2 : s2.sp = e.state.sp := by rw [s2_eq]; exact hSp1
  have hSp3 : s3.sp = e.state.sp := by rw [s3_eq]; exact hSp2
  have hSp4 : s4.sp = e.state.sp := by rw [s4_eq]; exact hSp3
  have hSp5 : s5.sp = e.state.sp := by rw [s5_eq]; exact hSp4
  have hSp6 : s6.sp = e.state.sp := by rw [s6_eq]; exact hSp5
  have hSp7 : s7.sp = e.state.sp := by rw [s7_eq]; exact hSp6
  have hSp8 : s8.sp = e.state.sp := by rw [s8_eq]; exact hSp7
  let evs : List Event :=
    [mkEvent i0 e.state, mkEvent i1 s1, mkEvent i2 s2, mkEvent i3 s3, mkEvent i4 s4,
     mkEvent i5 s5, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8]
  have hWalk : DWalk e.prog e.mkEvent 0 e.state s9 evs := by
    rw [hMkEv]
    exact dwalk_step_eq e.prog mkEvent hAdm.running f0 (by simp [isReturn, i0]) hs1
      (dwalk_step_eq e.prog mkEvent hSt1 f1 (by simp [isReturn, i1]) hs2
        (dwalk_step_eq e.prog mkEvent hSt2 f2 (by simp [isReturn, i2]) hs3
          (dwalk_step_eq e.prog mkEvent hSt3 f3 (by simp [isReturn, i3]) hs4
            (dwalk_step_eq e.prog mkEvent hSt4 f4 (by simp [isReturn, i4]) hs5
              (dwalk_step_eq e.prog mkEvent hSt5 f5 (by simp [isReturn, i5]) hs6
                (dwalk_step_eq e.prog mkEvent hSt6 f6 (by simp [isReturn, i6]) hs7
                  (dwalk_step_eq e.prog mkEvent hSt7 f7 (by simp [isReturn, i7]) hs8
                    (dwalk_last_eq e.prog mkEvent hSt8
                      f8 rfl hs9 hStatus9))))))))
  have hep_nat : epVal.toNat = u64At m a.epoch :=
    read64_toNat_eq e.state.mem m hAdm.memory a.epoch
  have hact_nat : actVal.toNat = u64At m (a.validator + 104) :=
    read64_toNat_eq e.state.mem m hAdm.memory (a.validator + 104)
  have hex_nat : exVal.toNat = u64At m (a.validator + 112) :=
    read64_toNat_eq e.state.mem m hAdm.memory (a.validator + 112)
  have hResBit : resBit = if activeBool m a then 1#64 else 0#64 := by
    rw [activeBool_eq, ← hep_nat, ← hact_nat, ← hex_nat]
    by_cases h : actVal.toNat ≤ epVal.toNat ∧ epVal.toNat < exVal.toNat
    · simp [resBit, h]
    · simp [resBit, h]
  have hm9 : s9.mem = e.state.mem.write64 (addr a.out) (if activeBool m a then 1#64 else 0#64) := by
    rw [s9_eq, s8_eq, s7_eq, hResBit]
  refine ⟨evs, s9, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s9_eq, s8_eq, show argReg 0 = Reg.gpr 0#5 from rfl, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]; rfl
  · refine ⟨by rw [s9_eq], by rw [s9_eq, hSp8], ?_, ?_⟩
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [show s9.readReg64 (argReg k) = s8.readReg64 (Reg.gpr (BitVec.ofNat 5 k)) by rw [s9_eq]; rfl]
      exact hRegStep _ hne0 hne3 hne4 hne5 hne6 hne31
    · rw [show s9.readReg64 (argReg 18) = s8.readReg64 (Reg.gpr 18#5) by rw [s9_eq]; rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro p hnw
    rw [hm9, read8_write64_outside _ _ hOFits _ _ hnw]
    exact hAdm.memory p
  · dsimp only [HoldsU64, u64At, readLE, Nat.add_zero, byteAt]
    rw [hm9]
    have hb0 : ∀ v : BitVec 64,
        (e.state.mem.write64 (addr a.out) v).read8 (addr a.out) = v.extractLsb' 0 8 :=
      fun v => by simpa using read8_write64_byte e.state.mem a.out hOFits v 0 (by omega)
    have h2 : a.out + 1 + 1 = a.out + 2 := by omega
    have h3 : a.out + 1 + 1 + 1 = a.out + 3 := by omega
    have h4 : a.out + 1 + 1 + 1 + 1 = a.out + 4 := by omega
    have h5 : a.out + 1 + 1 + 1 + 1 + 1 = a.out + 5 := by omega
    have h6 : a.out + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 6 := by omega
    have h7 : a.out + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 7 := by omega
    by_cases h : activeBool m a
    · simp only [h, ite_true]
      rw [h7, h6, h5, h4, h3, h2, hb0,
        read8_write64_byte _ _ hOFits _ 1 (by omega),
        read8_write64_byte _ _ hOFits _ 2 (by omega), read8_write64_byte _ _ hOFits _ 3 (by omega),
        read8_write64_byte _ _ hOFits _ 4 (by omega), read8_write64_byte _ _ hOFits _ 5 (by omega),
        read8_write64_byte _ _ hOFits _ 6 (by omega), read8_write64_byte _ _ hOFits _ 7 (by omega)]
      decide
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [h7, h6, h5, h4, h3, h2, hb0,
        read8_write64_byte _ _ hOFits _ 1 (by omega),
        read8_write64_byte _ _ hOFits _ 2 (by omega), read8_write64_byte _ _ hOFits _ 3 (by omega),
        read8_write64_byte _ _ hOFits _ 4 (by omega), read8_write64_byte _ _ hOFits _ 5 (by omega),
        read8_write64_byte _ _ hOFits _ 6 (by omega), read8_write64_byte _ _ hOFits _ 7 (by omega)]
      decide
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mkEvent, hSp1, hSp2, hSp3, hSp4, hSp5, hSp6, hSp7, hSp8,
        BitVec.sub_self, BitVec.toNat_zero]
  · intro ev hev acc hacc p hp
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mkEvent, dataAccesses, evalAddrMode, i0,
        show e.state.readReg64 (Reg.gpr 1#5) = addr a.epoch from hX1, BitVec.add_zero,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hEpochRead j hj)
    · simp only [mkEvent, dataAccesses, evalAddrMode, i1, s1_x0, h104,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hActRead j hj)
    · simp only [mkEvent, dataAccesses, evalAddrMode, i2, s2_x0, h112,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hExRead j hj)
    · simp [mkEvent, dataAccesses, i3] at hacc
    · simp [mkEvent, dataAccesses, i4] at hacc
    · simp [mkEvent, dataAccesses, i5] at hacc
    · simp only [mkEvent, dataAccesses, evalAddrMode, i6, s6_x2, BitVec.add_zero,
        MemWidth.bytes, List.mem_singleton] at hacc
      subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hOutWrite j hj)
    · simp [mkEvent, dataAccesses, i7] at hacc
    · simp [mkEvent, dataAccesses, i8] at hacc
  · simp [project, dataBytes, evs, mkEvent, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8,
      show e.state.readReg64 (Reg.gpr 1#5) = addr a.epoch from hX1,
      s1_x0, s2_x0, s6_x2, h104, h112, DataAccess.addresses, MemWidth.bytes]
  · simp [project, dataBytes, evs, mkEvent, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8,
      show e.state.readReg64 (Reg.gpr 1#5) = addr a.epoch from hX1,
      s1_x0, s2_x0, s6_x2, h104, h112, DataAccess.addresses, MemWidth.bytes]
  · simp [project, calls, evs, mkEvent, i0, i1, i2, i3, i4, i5, i6, i7, i8]

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 9

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨evs, f, hWalk, hLen, hX0, hRet, hUnch, hOut, hStk, hAcc, _, _, hCalls⟩ :=
    exec_summary e m a hEnt hFix hAdm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  subst hProj'
  refine ⟨⟨⟨hX0, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _
    exact hUnch p hnw
  · intro hnz
    exact absurd hX0 hnz
  · intro _; rfl
  · intro c hc
    change c ∈ (project e f evs).calls at hc
    rw [hCalls] at hc
    cases hc
  · show stackUse e evs ≤ 0
    unfold stackUse
    have hFold : ∀ (l : List Event) (acc : Nat),
        acc ≤ 0 → (∀ ev ∈ l, (e.state.sp - ev.low).toNat = 0) →
        (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ 0 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        apply ih
        · dsimp only; rw [hl hd (by simp)]; omega
        · intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
    exact hFold _ 0 (by decide) hStk
  · show evs.length ≤ 9
    omega

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁⟩ ⟨hFix₂, hAdm₂⟩
    hSame _hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, fn₁, hw₁, hl₁, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hAdm₁
  obtain ⟨evs₂, fn₂, hw₂, hl₂, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hAdm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hW₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hW₂
  subst hP₁; subst hP₂
  obtain ⟨hBase, hText, _, hStackB, _, hSp, _⟩ := hSame
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp [stack, hSp, hStackB]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      have hiff : image e₁ p ↔ image e₂ p := by simp [image, hBase, hText]
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hi]
  rw [hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂]
  refine ⟨hFilterEq _, hFilterEq _, rfl, rfl, ?_⟩
  show (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps
  simp [project, hl₁, hl₂]

section Witness

private def wBase : BitVec 64 := 0x400000#64
private def wSp : BitVec 64 := 0x500000#64
private def wLr : BitVec 64 := 0x600000#64
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase imageWords

private def wMem : Arm64.Memory :=
  ⟨fun p =>
    if (p - wBase).toNat < 36 then
      some (some Perm.rx, wProg.code[(p - wBase).toNat]!)
    else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
        (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
        (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
      some (some Perm.rw, 0#8)
    else none⟩

private def wState : Arm64.State :=
  { regs := ⟨fun i =>
      if i = 0#5 then 0x100000#64
      else if i = 1#5 then 0x200000#64
      else if i = 2#5 then 0x300000#64
      else if i = 30#5 then wLr
      else 0#64⟩
    sp := wSp
    pc := wBase
    mem := wMem
    status := .Running }

private def wEnv : Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 36
    calleeName := fun _ => ""
    mkEvent := mkEvent
    stackBytes := 0
    entryOffset := 0 }

private def wArgs : Args := ⟨0x100000, 0x200000, 0x300000⟩
private def wRefMem : Lantern.Reference.Memory := fun p => wMem.read8 p

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wRefMem, wArgs, ?_, ?_, ?_⟩
  · refine ⟨by decide, by simp [Fits, wArgs], by decide, by simp [Fits, wArgs],
      by decide, by simp [Fits, wArgs], ?_, ?_⟩
    · simp only [Apart, wArgs]; omega
    · simp only [Apart, wArgs]; omega
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 36 := code_len_ofWords wBase
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi36 : i < 36 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hSub, hMod,
        hi36, ite_true]
      exact ⟨by simp [hi], rfl, rfl⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp hw
      simp only [spec, writable, Within, wArgs] at hp
      simp only [image, Within, wEnv] at hw
      have hb : wBase.toNat = 0x400000 := by decide
      rw [hb] at hw
      omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp
      have hRange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
        simp only [spec, readable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 36) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
          (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      have hRange : 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 := by
        simp only [spec, writable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 36) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
          (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hMemRw.1, hMemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.ARM64.lantern_is_active_validator
