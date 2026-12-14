import X86.Theorems
import LanternModels.X86_64.lantern_compute_epoch_at_slotImage
import LanternReference.ComputeEpochAtSlot
import LanternProofs.X86_64.Contract

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`,
`publicTrace`, `nonVacuity`) for `lantern_compute_epoch_at_slot` across both
`mainnet` (`SLOTS_PER_EPOCH = 32`) and `minimal` (`SLOTS_PER_EPOCH = 8`), all
8 forks (`phase0`..`gloas`), and all 3 supported OSes (`linux`, `windows`, `macos`).
-/
namespace Lantern.X86_64.lantern_compute_epoch_at_slot

open X86
open Lantern.Reference
open Lantern.Reference.ComputeEpochAtSlot
open Lantern.Models
open Lantern.Models.X86_64.lantern_compute_epoch_at_slot
open Lantern.Proofs.X86_64.Contract

abbrev X64Run := Lantern.Models.X86_64.Run
abbrev X64DataAccess := Lantern.Models.X86_64.DataAccess
abbrev argRegs := Lantern.Models.X86_64.sysvArgRegs
abbrev calleeSaved := Lantern.Models.X86_64.sysvCalleeSaved

/-- Exact instruction bound: 5 instructions (`mov`, `shr`, `mov`, `xor`, `ret`). -/
def stepBound (_ : Memory) (_ : Args) : Nat := 5

def variantBytes (v : Variant) : ByteArray :=
  if v.imageIdx = 0 then bytes0 else bytes1

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem variantBytes_eq_presetBytes {v : Variant} (hv : v ∈ variants) :
    variantBytes v = presetBytes v.preset := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Decode one instruction at `off` from the extracted `CodeImage` bytes. -/
def decodeAt (bs : ByteArray) (off : Nat) : Option Instr :=
  if bs.size = 13 then
    if off = 0 ∧ bs[0]! = 0x48 ∧ bs[1]! = 0x8b ∧ bs[2]! = 0x07 then
      some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
    else if off = 3 ∧ bs[3]! = 0x48 ∧ bs[4]! = 0xc1 ∧ bs[5]! = 0xe8 then
      some ⟨.shift .shr .q (.reg .rax) (.imm8 bs[6]!.toBitVec), 4⟩
    else if off = 7 ∧ bs[7]! = 0x48 ∧ bs[8]! = 0x89 ∧ bs[9]! = 0x06 then
      some ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
    else if off = 10 ∧ bs[10]! = 0x31 ∧ bs[11]! = 0xc0 then
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    else if off = 12 ∧ bs[12]! = 0xc3 then
      some ⟨.ret, 1⟩
    else none
  else none

/-- Fetch and decode an instruction at `s.rip` when memory holds the image bytes. -/
def fetchImage (base : Val) (bs : ByteArray) (s : Cpu) : Option Instr := do
  let off := (s.rip - base).toNat
  let i ← decodeAt bs off
  guard (off + i.len ≤ bs.size)
  guard ((List.range i.len).all fun k =>
    s.mem.read (s.rip + BitVec.ofNat 64 k) == bs[off + k]!.toBitVec)
  return i

def ImageLoaded (base : Val) (bs : ByteArray) (mem : Mem) : Prop :=
  ∀ j, j < bs.size → mem.read (base + BitVec.ofNat 64 j) = bs[j]!.toBitVec

def ValidBase (base : Val) (sz : Nat) : Prop :=
  base.toNat + sz ≤ 2 ^ 64

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  (e.valid ↔ ValidBase e.base bs.size) ∧
  (∀ m, e.loaded m ↔ ImageLoaded e.base bs m) ∧
  e.fetch = fetchImage e.base bs

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

/-- Contract machine binding `Lantern.Proofs.X86_64.Contract.machine` to the built `CodeImage`. -/
def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ## Memory & bit-vector helpers -/

theorem testBit_eq_div_mod (n i : Nat) :
    n.testBit i = ((n / 2 ^ i) % 2 != 0) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]

theorem or_mul256_eq_add (x y : Nat) (hy : y < 256) :
    (x * 256) ||| y = y + 256 * x := by
  have hmul : x * 256 = x <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 8
  · have hleft : (x <<< 8).testBit i = false := by
      simp [Nat.testBit_shiftLeft, show ¬(8 ≤ i) by omega]
    have hpow : 2 ^ 8 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (y + 256 * x) / 2 ^ i = y / 2 ^ i + 2 ^ (8 - i) * x := by
      have h256 : 256 * x = 2 ^ i * (2 ^ (8 - i) * x) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, hpow, Nat.mul_assoc]
      rw [h256, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have hmod : 2 ^ (8 - i) * x % 2 = 0 := by
      have h1 : 8 - i = (7 - i) + 1 := by omega
      rw [h1, Nat.pow_succ, Nat.mul_comm (2 ^ (7 - i)) 2, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    rw [hleft, Bool.false_or, testBit_eq_div_mod, testBit_eq_div_mod, hdiv, Nat.add_mod, hmod]
    simp
  · have hy0 : y / 2 ^ i = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hright : y.testBit i = false := by
      rw [testBit_eq_div_mod, hy0]; rfl
    have hleft : (x <<< 8).testBit i = x.testBit (i - 8) := by
      simp [Nat.testBit_shiftLeft, show 8 ≤ i by omega]
    have hdiv : (y + 256 * x) / 2 ^ i = x / 2 ^ (i - 8) := by
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hy, Nat.zero_add]
    rw [hright, Bool.or_false, hleft, testBit_eq_div_mod, testBit_eq_div_mod, hdiv]

theorem addr_add_one (a : Nat) (h : a + 1 < 2 ^ 64) : addr a + 1 = addr (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem readN_eq_readLE (mem : Mem) :
    ∀ w a, w ≤ 8 → a + w ≤ 2 ^ 64 → (mem.readN (addr a) w).toNat = readLE (fun p => mem.read p) a w
  | 0, _, _, _ => rfl
  | w + 1, a, hw, hfit => by
    cases w with
    | zero =>
      have hlt8 : (mem.read (addr a)).toNat < 2 ^ 64 := Nat.lt_trans (mem.read (addr a)).isLt (by decide)
      simp [Mem.readN, readLE, byteAt, addr, Nat.mod_eq_of_lt (show (mem.read (BitVec.ofNat 64 a)).toNat < 2 ^ 64 from hlt8)]
    | succ w' =>
      have hlt := readLE_lt (fun p => mem.read p) (a + 1) (w' + 1)
      have hpow : 256 ^ (w' + 1) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt7 : readLE (fun p => mem.read p) (a + 1) (w' + 1) < 256 ^ 7 := Nat.lt_of_lt_of_le hlt hpow
      have hrn := readN_eq_readLE mem (w' + 1) (a + 1) (by omega) (by omega)
      have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
      rw [Mem.readN, hadd, BitVec.toNat_or, BitVec.toNat_shiftLeft, hrn]
      have hbyte : ((mem.read (addr a)).setWidth 64).toNat = (byteAt (fun p => mem.read p) a).toNat := by
        have hlt8 : (mem.read (addr a)).toNat < 2 ^ 64 := Nat.lt_trans (mem.read (addr a)).isLt (by decide)
        simp [byteAt, addr, Nat.mod_eq_of_lt hlt8]
      have hbyte_lt : (byteAt (fun p => mem.read p) a).toNat < 256 := by
        simp [byteAt, addr]; exact (mem.read (addr a)).isLt
      have hr_lt : readLE (fun p => mem.read p) (a + 1) (w' + 1) * 2 ^ 8 < 2 ^ 64 := by
        calc readLE (fun p => mem.read p) (a + 1) (w' + 1) * 2 ^ 8
            < 256 ^ 7 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hlt7 (by decide)
          _ = 2 ^ 64 := by decide
      have hshift : (readLE (fun p => mem.read p) (a + 1) (w' + 1) <<< 8) % 2 ^ 64 =
          readLE (fun p => mem.read p) (a + 1) (w' + 1) * 256 := by
        rw [Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simpa using hr_lt)
      rw [hshift, hbyte, or_mul256_eq_add _ _ hbyte_lt]
      rfl

theorem readSize_q_eq_u64At (mem : Mem) (a : Nat) (hf : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At (fun p => mem.read p) a :=
  readN_eq_readLE mem 8 a (Nat.le_refl 8) hf

theorem writeN_read_pres (mem : Mem) (a : Nat) :
    ∀ n a' v', a' + n ≤ 2 ^ 64 → (∀ k < n, addr a ≠ addr (a' + k)) →
      (Mem.writeN mem (addr a') v' n).read (addr a) = mem.read (addr a)
  | 0, _, _, _, _ => rfl
  | 1, a', v', _, hdisj => by
    simp only [Mem.writeN]
    exact Mem.read_write_ne _ _ _ _ (hdisj 0 (by omega))
  | n + 2, a', v', hn, hdisj => by
    have hadd : addr a' + 1 = addr (a' + 1) := addr_add_one a' (by omega)
    rw [Mem.writeN, hadd, writeN_read_pres _ a (n + 1) (a' + 1) _ (by omega)
      (fun k hk => by
        rw [show a' + 1 + k = a' + (k + 1) by omega]
        exact hdisj (k + 1) (by omega))]
    exact Mem.read_write_ne _ _ _ _ (hdisj 0 (by omega))

theorem writeN_read_add (mem : Mem) :
    ∀ w a v i, i < w → a + w ≤ 2 ^ 64 →
      ((mem.writeN (addr a) v w).read (addr (a + i))).toNat =
        (v.toNat / 256 ^ i) % 256
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | 1, a, v, 0, _, _ => by
    simp [Mem.writeN, Mem.read_write_same]
  | 1, _, _, i + 1, hi, _ => absurd hi (by omega)
  | w + 2, a, v, 0, _, hfit => by
    have hne : ∀ k, k < w + 1 → addr a ≠ addr (a + 1 + k) := by
      intro k hk heq
      have h1 : (addr a).toNat = (addr (a + 1 + k)).toNat := congrArg BitVec.toNat heq
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
    rw [Mem.writeN, hadd]
    rw [writeN_read_pres (mem.write (addr a) (v.setWidth 8)) a (w + 1) (a + 1) (v >>> 8)
      (by omega) (fun k hk => by simpa [Nat.add_assoc] using hne k hk)]
    simp [Mem.read_write_same]
  | w + 2, a, v, i + 1, hi, hfit => by
    have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    rw [Mem.writeN, hadd, show a + (i + 1) = (a + 1) + i by omega]
    rw [writeN_read_add _ (w + 1) (a + 1) (v >>> 8) i (by omega) (by omega)]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem writeN_read_outside (mem : Mem) (p : Lantern.Reference.Address) :
    ∀ w a v, a + w ≤ 2 ^ 64 → ¬Within a w p →
      (mem.writeN (addr a) v w).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | 1, a, v, hfit, hnot => by
    have hne : p ≠ addr a := by
      intro heq
      apply hnot
      rw [heq]
      simp [Within, addr, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    simpa [Mem.writeN] using Mem.read_write_ne _ _ _ _ hne
  | w + 2, a, v, hfit, hnot => by
    have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    have hne : p ≠ addr a := by
      intro heq
      apply hnot
      rw [heq]
      simp [Within, addr, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    have hnot' : ¬Within (a + 1) (w + 1) p := fun ⟨h1, h2⟩ => hnot ⟨by omega, by omega⟩
    rw [Mem.writeN, hadd, writeN_read_outside _ p (w + 1) (a + 1) (v >>> 8) (by omega) hnot']
    exact Mem.read_write_ne _ _ _ _ hne

theorem readLE_writeN_aux (mem : Mem) (base : Nat) (v0 : Val) (hfit : Fits base 8) :
    ∀ w k, k + w ≤ 8 →
      readLE (fun p => (mem.writeN (addr base) v0 8).read p) (base + k) w =
        (v0.toNat / 256 ^ k) % 256 ^ w
  | 0, k, _ => by simp [readLE, Nat.pow_zero, Nat.mod_one]
  | w + 1, k, hkw => by
    rw [readLE]
    have hb : (byteAt (fun p => (mem.writeN (addr base) v0 8).read p) (base + k)).toNat =
        (v0.toNat / 256 ^ k) % 256 := by
      simpa [byteAt] using writeN_read_add mem 8 base v0 k (by omega) hfit
    have hrec := readLE_writeN_aux mem base v0 hfit w (k + 1) (by omega)
    rw [show base + (k + 1) = base + k + 1 by omega] at hrec
    rw [hb, hrec]
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := by rw [Nat.pow_succ]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hm : ∀ x, x % 256 + 256 * ((x / 256) % 256 ^ w) = x % (256 ^ (w + 1)) := by
      intro x
      have h1 : x = 256 * (x / 256) + x % 256 := (Nat.div_add_mod x 256).symm
      have h2 : x / 256 = 256 ^ w * ((x / 256) / 256 ^ w) + (x / 256) % 256 ^ w :=
        (Nat.div_add_mod _ _).symm
      have hmul : 256 ^ (w + 1) = 256 * 256 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
      have hb1 : x % 256 < 256 := Nat.mod_lt _ (by decide)
      have hb2 : (x / 256) % 256 ^ w < 256 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hlt : x % 256 + 256 * ((x / 256) % 256 ^ w) < 256 ^ (w + 1) := by
        calc x % 256 + 256 * ((x / 256) % 256 ^ w)
            < 256 + 256 * ((x / 256) % 256 ^ w) := by omega
          _ = 256 * (((x / 256) % 256 ^ w) + 1) := by omega
          _ ≤ 256 * 256 ^ w := Nat.mul_le_mul_left 256 hb2
          _ = 256 ^ (w + 1) := hmul.symm
      have hx : x = 256 ^ (w + 1) * ((x / 256) / 256 ^ w) + (x % 256 + 256 * ((x / 256) % 256 ^ w)) := by
        calc x = 256 * (x / 256) + x % 256 := h1
          _ = 256 * (256 ^ w * ((x / 256) / 256 ^ w) + (x / 256) % 256 ^ w) + x % 256 := by rw [← h2]
          _ = (256 * 256 ^ w) * ((x / 256) / 256 ^ w) + (x % 256 + 256 * ((x / 256) % 256 ^ w)) := by
              rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (256 * _) (x % 256)]
          _ = 256 ^ (w + 1) * ((x / 256) / 256 ^ w) + (x % 256 + 256 * ((x / 256) % 256 ^ w)) := by rw [← hmul]
      have hmod : x % 256 ^ (w + 1) = x % 256 + 256 * ((x / 256) % 256 ^ w) := by
        have hxmod : x % 256 ^ (w + 1) =
            (256 ^ (w + 1) * ((x / 256) / 256 ^ w) + (x % 256 + 256 * ((x / 256) % 256 ^ w))) % 256 ^ (w + 1) :=
          congrArg (· % 256 ^ (w + 1)) hx
        rw [hxmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      exact hmod.symm
    exact hm (v0.toNat / 256 ^ k)

theorem readLE_writeN (mem : Mem) (base : Nat) (v0 : Val) (hfit : Fits base 8) :
    u64At (fun p => (mem.writeN (addr base) v0 8).read p) base = v0.toNat := by
  have h := readLE_writeN_aux mem base v0 hfit 8 0 (by omega)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [hpow, Nat.mod_eq_of_lt v0.isLt] at h
  exact h

theorem readSize_q_congr (m1 m2 : Mem) (p : Lantern.Reference.Address)
    (h : ∀ i < 8, m1.read (p + BitVec.ofNat 64 i) = m2.read (p + BitVec.ofNat 64 i)) :
    m1.readSize .q p = m2.readSize .q p := by
  have go : ∀ n k, n + k ≤ 8 →
      m1.readN (p + BitVec.ofNat 64 k) n = m2.readN (p + BitVec.ofNat 64 k) n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k hk
      rw [Mem.readN, Mem.readN]
      have hadd : p + BitVec.ofNat 64 k + 1 = p + BitVec.ofNat 64 (k + 1) := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, ih (k + 1) (by omega), h k (by omega)]
  simpa [Mem.readSize] using go 8 0 (by omega)

/-! ## Concrete instructions and execution -/

def inst0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
def inst1 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 5#8 else 3#8)), 4⟩
def inst2 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
def inst3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def inst4 : Instr := ⟨.ret, 1⟩

theorem fetchImage_at {base : Val} {p : Preset} {s : Cpu} {off : Nat} {i : Instr}
    (hl : ImageLoaded base (presetBytes p) s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (_hvalid : ValidBase base 13)
    (hdec : decodeAt (presetBytes p) off = some i)
    (hof : off + i.len ≤ 13) :
    fetchImage base (presetBytes p) s = some i := by
  have hsub : (s.rip - base).toNat = off := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hsz : (presetBytes p).size = 13 := by cases p <;> rfl
  have hbytes : ((List.range i.len).all fun k =>
      s.mem.read (s.rip + BitVec.ofNat 64 k) == (presetBytes p)[off + k]!.toBitVec) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hl (off + k) (by rw [hsz]; omega)]
    simp
  have hbytes' : ∀ k, k < i.len → s.mem.read (s.rip + BitVec.ofNat 64 k) = (presetBytes p)[off + k]!.toBitVec :=
    fun k hk => beq_iff_eq.mp (List.all_eq_true.mp hbytes k (List.mem_range.mpr hk))
  simp [fetchImage, hsub, hdec, hsz, hof, guard, Pure.pure, Bind.bind, Option.bind]
  rw [ite_eq_left hbytes']

theorem decodeAt_0 (p : Preset) : decodeAt (presetBytes p) 0 = some inst0 := by
  cases p <;> decide

theorem decodeAt_3 (p : Preset) : decodeAt (presetBytes p) 3 = some (inst1 p) := by
  cases p <;> decide

theorem decodeAt_7 (p : Preset) : decodeAt (presetBytes p) 7 = some inst2 := by
  cases p <;> decide

theorem decodeAt_10 (p : Preset) : decodeAt (presetBytes p) 10 = some inst3 := by
  cases p <;> decide

theorem decodeAt_12 (p : Preset) : decodeAt (presetBytes p) 12 = some inst4 := by
  cases p <;> decide

theorem shiftCount_nonzero (p : Preset) :
    Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) ≠ 0 := by
  cases p <;> decide

theorem shiftCount_eq_log2 (p : Preset) :
    Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) = log2SlotsPerEpoch p := by
  cases p <;> decide

theorem df_shiftFlags (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat) (b1 b2 b3 : Bool) (f : Flags) :
    (Flags.shiftFlags k sz a res n b1 b2 b3 f).df = f.df := by
  cases k <;> rfl

theorem df_logic (sz : Size) (res : Val) (b : Bool) (f : Flags) :
    (Flags.logic sz res b f).df = f.df := rfl

theorem writeView_q_eq (old v : Val) : Value.writeView .q old v = v := rfl

theorem writeView_d_zero (old : Val) : Value.writeView .d old 0 = 0 := by
  simp [Value.writeView, Value.trunc]

theorem trunc_q (v : Val) : Value.trunc .q v = v := by
  change v &&& Size.q.mask = v
  have hm : Size.q.mask = BitVec.allOnes 64 := by decide
  rw [hm, BitVec.and_allOnes]

theorem trunc_d_zero : Value.trunc .d (0 : Val) = 0 := by
  simp [Value.trunc]

theorem ea_reg_addr (s : Cpu) (nr : Val) (r : GPR) :
    Ea.addr { base := some r } s nr = s.regs.get r := by
  simp [Ea.addr, Ea.offset]

theorem size_presetBytes (p : Preset) : (presetBytes p).size = 13 := by
  cases p <;> rfl

theorem gpr_ne_saved {g : GPR} (hg : g ∈ calleeSaved) :
    GPR.rsp ≠ g ∧ GPR.rax ≠ g := by
  simp only [calleeSaved, Lantern.Models.X86_64.sysvCalleeSaved, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- Unique deterministic 5-step execution from an admissible entry state. -/
theorem exec_run {e : Env} {m : Memory} {a : Args}
    (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ (s1 s2 s3 s4 s5 : Cpu),
      let bs := presetBytes a.preset
      e.fetch = fetchImage e.base bs ∧
      X86.step inst0 e.cpu = s1 ∧
      X86.step (inst1 a.preset) s1 = s2 ∧
      X86.step inst2 s2 = s3 ∧
      X86.step inst3 s3 = s4 ∧
      X86.step inst4 s4 = s5 ∧
      X64Run e.fetch e.cpu
        [(e.cpu.rip, inst0), (s1.rip, inst1 a.preset), (s2.rip, inst2), (s3.rip, inst3), (s4.rip, inst4)] s5 ∧
      closes 0
        [(e.cpu.rip, inst0), (s1.rip, inst1 a.preset), (s2.rip, inst2), (s3.rip, inst3), (s4.rip, inst4)] = true ∧
      s1.mem = e.cpu.mem ∧
      s2.mem = e.cpu.mem ∧
      s3.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) ∧
      s4.mem = s3.mem ∧
      s5.mem = s3.mem ∧
      s5.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      s5.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      s5.regs.get .rax = 0 ∧
      (∀ g ∈ calleeSaved, s5.regs.get g = e.cpu.regs.get g) ∧
      s5.flags.df = false ∧
      s1.rip = e.base + 3#64 ∧
      s2.rip = e.base + 7#64 ∧
      s3.rip = e.base + 10#64 ∧
      s4.rip = e.base + 12#64 ∧
      s1.regs.get .rsi = addr a.out ∧
      s2.regs.get .rsi = addr a.out ∧
      s1.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp := by
  obtain ⟨⟨_, hadm, hbd⟩, ⟨v, hv, hvp, himg⟩⟩ := adm
  have hbs : variantBytes v = presetBytes a.preset := by
    rw [variantBytes_eq_presetBytes hv, hvp]
  rcases himg with ⟨hts, heo, hval, hld, hfetch⟩
  rw [hbs, size_presetBytes] at hts hval
  rw [hbs] at hld hfetch
  have hvalid : ValidBase e.base 13 := hval.mp hadm.valid
  have hloaded : ImageLoaded e.base (presetBytes a.preset) e.cpu.mem := (hld _).mp hadm.loaded
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [heo] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.slot := hadm.argValues 0 (by simp [argList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argList])
  have hfitSlot : Fits a.slot 8 := ent.2.2.1
  have hfitOut : Fits a.out 8 := ent.2.2.2.1
  have hbound8 : e.bound = 8 := hbd
  -- Step 0: mov (%rdi), %rax
  have hs0_eq : X86.step inst0 e.cpu = { e.cpu with
      regs := e.cpu.regs.set .rax (e.cpu.mem.readSize .q (addr a.slot)),
      rip := e.base + 3#64 } := by
    have hs := step_mov_reg_mem (len := 3) .q .rax { base := some .rdi } hadm.live rfl
    change X86.step ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩ e.cpu = _
    rw [hs, ea_reg_addr, hrdi, hrip0, BitVec.add_zero]
    rfl
  let s1 := X86.step inst0 e.cpu
  have hs1_def : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (e.cpu.mem.readSize .q (addr a.slot)),
      rip := e.base + 3#64 } := hs0_eq
  have hs1_live : s1.ms = none := by rw [hs1_def]; exact hadm.live
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_def]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by
    rw [hs1_def]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi)] using hrsi
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_def]; simp [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)]
  have hs1_rax : s1.regs.get .rax = e.cpu.mem.readSize .q (addr a.slot) := by
    rw [hs1_def]; simp
  have hs1_df : s1.flags.df = false := by
    rw [hs1_def]; exact hadm.direction
  have hs1_saved : ∀ g ∈ calleeSaved, s1.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs1_def]; simp [Regs.get_set_ne _ _ _ _ (gpr_ne_saved hg).2]
  -- Step 1: shr $log2, %rax
  have hslot_val : (e.cpu.mem.readSize .q (addr a.slot)).toNat = u64At m a.slot := by
    rw [readSize_q_eq_u64At e.cpu.mem a.slot hfitSlot]
    have hmem : (fun p => e.cpu.mem.read p) = m := funext hadm.memory
    rw [hmem]
  have hs1_eq : X86.step (inst1 a.preset) s1 =
      { s1 with
        regs := s1.regs.set .rax (s1.regs.get .rax >>> Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8)),
        flags := Flags.shiftFlags .shr .q (s1.getReg .q .rax)
          (s1.regs.get .rax >>> Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8))
          (Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := by
    have hs := step_shift_reg_nonzero (len := 4) .shr .q .rax
      (if a.preset = .mainnet then 5#8 else 3#8) hs1_live (shiftCount_nonzero a.preset)
    change X86.step ⟨.shift .shr .q (.reg .rax) (.imm8 (if a.preset = .mainnet then 5#8 else 3#8)), 4⟩ s1 = _
    rw [hs]
    have hgr : s1.getReg .q .rax = s1.regs.get .rax := by simp [Cpu.getReg]
    simp only [writeView_q_eq, trunc_q, hgr]
  let s2 := X86.step (inst1 a.preset) s1
  have hs2_def : s2 =
      { s1 with
        regs := s1.regs.set .rax (s1.regs.get .rax >>> Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8)),
        flags := Flags.shiftFlags .shr .q (s1.getReg .q .rax)
          (s1.regs.get .rax >>> Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8))
          (Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := hs1_eq
  have hs2_live : s2.ms = none := by rw [hs2_def]; exact hs1_live
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, hs1_mem]
  have hs2_rip : s2.rip = e.base + 7#64 := by
    rw [hs2_def]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    rw [hs2_def]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi)] using hs1_rsi
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_def]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hs1_rsp
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (ref a.preset (u64At m a.slot)) := by
    rw [hs2_def]; dsimp only
    rw [Regs.get_set_same, shiftCount_eq_log2, hs1_rax]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hslot_val,
      ← ref_eq_shift a.preset (u64At m a.slot) (u64At_lt m a.slot),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot))]
  have hs2_df : s2.flags.df = false := by
    rw [hs2_def]; dsimp only; rw [df_shiftFlags]; exact hs1_df
  have hs2_saved : ∀ g ∈ calleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs2_def]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (gpr_ne_saved hg).2]; exact hs1_saved g hg
  -- Step 2: mov %rax, (%rsi)
  have hs2_eq : X86.step inst2 s2 = { s2 with
      mem := s2.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))),
      rip := e.base + 10#64 } := by
    have hs := step_mov_mem_reg (len := 3) .q { base := some .rsi } .rax hs2_live rfl
    change X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ s2 = _
    rw [hs, ea_reg_addr, hs2_rsi]
    have hgr : s2.getReg .q .rax = BitVec.ofNat 64 (ref a.preset (u64At m a.slot)) := by
      simp [Cpu.getReg, hs2_rax]
    rw [hgr, hs2_rip, BitVec.add_assoc]
    rfl
  let s3 := X86.step inst2 s2
  have hs3_def : s3 = { s2 with
      mem := s2.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))),
      rip := e.base + 10#64 } := hs2_eq
  have hs3_live : s3.ms = none := by rw [hs3_def]; exact hs2_live
  have hs3_mem : s3.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) := by
    rw [hs3_def]; dsimp only; rw [hs2_mem]
  have hs3_rip : s3.rip = e.base + 10#64 := by rw [hs3_def]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_def]; exact hs2_rsp
  have hs3_df : s3.flags.df = false := by rw [hs3_def]; exact hs2_df
  have hs3_saved : ∀ g ∈ calleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs3_def]; exact hs2_saved g hg
  have hs3_loaded : ImageLoaded e.base (presetBytes a.preset) s3.mem := by
    intro j hj
    have hsz : (presetBytes a.preset).size = 13 := size_presetBytes a.preset
    have hj13 : j < 13 := by rw [← hsz]; exact hj
    have hcode : code e (e.base + BitVec.ofNat 64 j) := by
      unfold code
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold ValidBase at hvalid; omega)]
      rw [hts]; exact hj13
    have hnotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 j) := fun hw =>
      hadm.dataApart _ hw hcode
    rw [hs3_mem, Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ _ hfitOut hnotW]
    exact hloaded j hj
  -- Step 3: xor %eax, %eax
  have hs3_eq : X86.step inst3 s3 = { s3 with
      regs := s3.regs.set .rax 0,
      flags := Flags.logic .d 0 (s3.oracle.bits s3.oracle.cursor) s3.flags,
      oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 },
      rip := e.base + 12#64 } := by
    have hs := step_xor_reg_reg (len := 2) .d .rax .rax hs3_live
    change X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s3 = _
    rw [hs]
    have hxor : Value.trunc .d (s3.getReg .d .rax ^^^ s3.getReg .d .rax) = 0 := by
      have hx : s3.getReg .d .rax ^^^ s3.getReg .d .rax = 0 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
      rw [hx, trunc_d_zero]
    rw [hxor, writeView_d_zero, hs3_rip, BitVec.add_assoc]
    rfl
  let s4 := X86.step inst3 s3
  have hs4_def : s4 = { s3 with
      regs := s3.regs.set .rax 0,
      flags := Flags.logic .d 0 (s3.oracle.bits s3.oracle.cursor) s3.flags,
      oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 },
      rip := e.base + 12#64 } := hs3_eq
  have hs4_live : s4.ms = none := by rw [hs4_def]; exact hs3_live
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]
  have hs4_rip : s4.rip = e.base + 12#64 := by rw [hs4_def]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_def]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)]; exact hs3_rsp
  have hs4_rax : s4.regs.get .rax = 0 := by
    rw [hs4_def]; dsimp only; rw [Regs.get_set_same]
  have hs4_df : s4.flags.df = false := by
    rw [hs4_def]; dsimp only; rw [df_logic]; exact hs3_df
  have hs4_saved : ∀ g ∈ calleeSaved, s4.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs4_def]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (gpr_ne_saved hg).2]; exact hs3_saved g hg
  -- Return slot preserved across write to a.out
  have hs4_ret_read : s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs4_rsp, hs4_mem, hs3_mem]
    apply readSize_q_congr
    intro i hi
    have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
      unfold stack stackLow
      rw [hbound8, show (8#64 : Val) = 8 from rfl, BitVec.add_sub_cancel,
        BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    have hnotW : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) :=
      (hadm.stackApart _ hst).2.2
    exact writeN_read_outside _ _ _ _ _ hfitOut hnotW
  -- Step 4: ret
  have hcan : canonical (s4.readMem .q (s4.regs.get .rsp)) = true := by
    change canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true
    rw [hs4_ret_read]
    exact hadm.returnCanonical
  have hs4_eq : X86.step inst4 s4 = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
      rip := s4.readMem .q (s4.regs.get .rsp) } :=
    step_ret_taken (len := 1) hs4_live hcan
  let s5 := X86.step inst4 s4
  have hs5_def : s5 = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
      rip := s4.readMem .q (s4.regs.get .rsp) } := hs4_eq
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_def]; dsimp only [Cpu.setReg]; exact hs4_mem
  have hs5_rip : s5.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs5_def]; exact hs4_ret_read
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp + 8 := by
    rw [hs5_def, Cpu.setReg]; simp [hs4_rsp]
  have hs5_rax : s5.regs.get .rax = 0 := by
    rw [hs5_def, Cpu.setReg]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rax)]; exact hs4_rax
  have hs5_saved : ∀ g ∈ calleeSaved, s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    rw [hs5_def, Cpu.setReg]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (gpr_ne_saved hg).1]
    exact hs4_saved g hg
  have hs5_df : s5.flags.df = false := by
    rw [hs5_def, Cpu.setReg]; exact hs4_df
  -- Fetch proofs
  have hf0 : e.fetch e.cpu = some inst0 := by
    rw [hfetch]
    exact fetchImage_at hloaded hrip0 hvalid (decodeAt_0 a.preset) (by decide)
  have hf1 : e.fetch s1 = some (inst1 a.preset) := by
    rw [hfetch]
    exact fetchImage_at (hs1_mem ▸ hloaded) hs1_rip hvalid (decodeAt_3 a.preset) (by dsimp [inst1]; decide)
  have hf2 : e.fetch s2 = some inst2 := by
    rw [hfetch]
    exact fetchImage_at (hs2_mem ▸ hloaded) hs2_rip hvalid (decodeAt_7 a.preset) (by decide)
  have hf3 : e.fetch s3 = some inst3 := by
    rw [hfetch]
    exact fetchImage_at hs3_loaded hs3_rip hvalid (decodeAt_10 a.preset) (by decide)
  have hf4 : e.fetch s4 = some inst4 := by
    rw [hfetch]
    exact fetchImage_at (hs4_mem ▸ hs3_loaded) hs4_rip hvalid (decodeAt_12 a.preset) (by decide)
  have hrun : X64Run e.fetch e.cpu
      [(e.cpu.rip, inst0), (s1.rip, inst1 a.preset), (s2.rip, inst2), (s3.rip, inst3), (s4.rip, inst4)] s5 :=
    .step hadm.live hf0
      (.step hs1_live hf1
        (.step hs2_live hf2
          (.step hs3_live hf3
            (.step hs4_live hf4 (.nil s5)))))
  refine ⟨s1, s2, s3, s4, s5, hfetch, rfl, rfl, rfl, rfl, rfl, hrun, rfl,
    hs1_mem, hs2_mem, hs3_mem, hs4_mem, hs5_mem, hs5_rip, hs5_rsp, hs5_rax,
    hs5_saved, hs5_df, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs1_rsi, hs2_rsi,
    hs1_rsp, hs2_rsp, hs3_rsp, hs4_rsp⟩

theorem run_deterministic {fetch : Cpu → Option Instr} {d : Nat} {s f1 f2 : Cpu} {t1 t2 : List (Val × Instr)}
    (r1 : X64Run fetch s t1 f1) (c1 : closes d t1 = true)
    (r2 : X64Run fetch s t2 f2) (c2 : closes d t2 = true) : t1 = t2 ∧ f1 = f2 := by
  induction r1 generalizing d t2 f2 with
  | nil => simp [closes] at c1
  | step live fetched rest ih =>
    cases r2 with
    | nil => simp [closes] at c2
    | step _ fetched2 rest2 =>
      rw [fetched] at fetched2
      cases fetched2
      rename_i i _ _ _ _
      by_cases hr : Lantern.Models.X86_64.isReturn i = true
      · cases d with
        | zero =>
          simp only [closes, hr, ite_true] at c1 c2
          cases rest with
          | nil =>
            cases rest2 with
            | nil => exact ⟨rfl, rfl⟩
            | step _ _ _ => simp at c2
          | step _ _ _ => simp at c1
        | succ d =>
          simp only [closes, hr, ite_true] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 rest2 c2
          exact ⟨by rw [ht], hf⟩
      · have hnotR : Lantern.Models.X86_64.isReturn i = false := by
          cases h : Lantern.Models.X86_64.isReturn i <;> simp_all
        by_cases hc : Lantern.Models.X86_64.isCall i = true
        · simp only [closes, hnotR, Bool.false_eq_true, ite_false, hc, ite_true] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 rest2 c2
          exact ⟨by rw [ht], hf⟩
        · have hnotC : Lantern.Models.X86_64.isCall i = false := by
            cases h : Lantern.Models.X86_64.isCall i <;> simp_all
          simp only [closes, hnotR, Bool.false_eq_true, ite_false, hnotC] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 rest2 c2
          exact ⟨by rw [ht], hf⟩

/-! ## Main `equal`, `publicTrace`, and `nonVacuity` theorems -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro (e : Env) m a ent adm
  obtain ⟨s1, s2, s3, s4, s5, hfetch, hs1, hs2, hs3, hs4, hs5, hrun, hcl,
    hs1_mem, hs2_mem, hs3_mem, hs4_mem, hs5_mem, hs5_rip, hs5_rsp, hs5_rax,
    hs5_saved, hs5_df, _, _, _, _, hs1_rsi, hs2_rsi,
    hs1_rsp, hs2_rsp, hs3_rsp, hs4_rsp⟩ := exec_run ent adm
  obtain ⟨⟨_, hadm, hbd⟩, _⟩ := adm
  have hbound8 : e.bound = 8 := hbd
  have hfitSlot : Fits a.slot 8 := ent.2.2.1
  have hfitOut : Fits a.out 8 := ent.2.2.2.1
  have hrdi : e.cpu.regs.get .rdi = addr a.slot := hadm.argValues 0 (by simp [argList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argList])
  let tr := [(e.cpu.rip, inst0), (s1.rip, inst1 a.preset), (s2.rip, inst2), (s3.rip, inst3), (s4.rip, inst4)]
  refine ⟨⟨s5, project e s5 tr, ⟨tr, hrun, hcl, rfl⟩⟩, ?_⟩
  intro (f : Cpu) run hexec
  rcases hexec with ⟨tr', htr', htrc', rfl⟩
  obtain ⟨rfl, rfl⟩ := run_deterministic htr' htrc' hrun hcl
  have hobs : observe e.cpu [inst0, inst1 a.preset, inst2, inst3, inst4] =
      [(e.cpu, inst0), (s1, inst1 a.preset), (s2, inst2), (s3, inst3), (s4, inst4)] := by
    simp [observe, hs1, hs2, hs3, hs4]
  have hacc0 : accessOf inst0 e.cpu = [⟨false, addr a.slot, 8⟩] := by
    simp [accessOf, inst0, Lantern.Models.X86_64.dataAccesses,
      Lantern.Models.X86_64.operandAccess, Ea.offset, hrdi]
  have hacc1 : accessOf (inst1 a.preset) s1 = [] := by
    simp [accessOf, inst1, Lantern.Models.X86_64.dataAccesses,
      Lantern.Models.X86_64.operandAccess]
  have hacc2 : accessOf inst2 s2 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, inst2, Lantern.Models.X86_64.dataAccesses,
      Lantern.Models.X86_64.operandAccess, Ea.offset, hs2_rsi]
  have hacc3 : accessOf inst3 s3 = [] := by
    simp [accessOf, inst3, Lantern.Models.X86_64.dataAccesses,
      Lantern.Models.X86_64.operandAccess]
  have hacc4 : accessOf inst4 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, inst4, Lantern.Models.X86_64.dataAccesses, hs4_rsp]
  have hst_ret : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow
    rw [hbound8, show (8#64 : Val) = 8 from rfl, BitVec.add_sub_cancel,
      BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- 1. result
    simp only [project, hs5_rax]
    refine ⟨rfl, ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot), ?_⟩
    rw [hs5_mem, hs3_mem, Mem.writeSize, Size.bytes]
    have h := readLE_writeN e.cpu.mem a.out (BitVec.ofNat 64 (ref a.preset (u64At m a.slot))) hfitOut
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt a.preset (u64At m a.slot) (u64At_lt m a.slot))] using h
  · -- 2. writes
    intro p hp
    simp [project, dataBytes, accessList, hobs, hacc0, hacc1, hacc2, hacc3, hacc4,
      Lantern.Models.X86_64.DataAccess.addresses] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _, _⟩
    have haOut : a.out + 8 ≤ 2 ^ 64 := hfitOut
    left
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within addr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · -- 3. reads
    intro p hp
    have hreads_acc : (accessList (observe e.cpu [inst0, inst1 a.preset, inst2, inst3, inst4])).filter
        (fun x => x.write == false) =
        [⟨false, addr a.slot, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessList, hobs, hacc0, hacc1, hacc2, hacc3, hacc4]
    simp only [project, dataBytes, hreads_acc, List.map_cons, List.map_nil,
      List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨da, hda, hpda⟩, hns, _⟩
    rcases hda with rfl | rfl
    · simp only [Lantern.Models.X86_64.DataAccess.addresses, List.mem_map, List.mem_range] at hpda
      rcases hpda with ⟨j, hj, rfl⟩
      have haSlot : a.slot + 8 ≤ 2 ^ 64 := hfitSlot
      left
      show Within a.slot 8 (addr a.slot + BitVec.ofNat 64 j)
      unfold Within addr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Lantern.Models.X86_64.DataAccess.addresses, List.mem_map, List.mem_range] at hpda
      rcases hpda with ⟨j, hj, rfl⟩
      exact absurd (hst_ret j hj) hns
  · -- 4. unchanged
    intro p hnw _ _
    show f.mem.read p = m p
    rw [hs5_mem, hs3_mem, Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ _ hfitOut hnw]
    exact hadm.memory p
  · -- 5. rollback
    intro hne
    exfalso
    apply hne
    change (f.regs.get .rax).toNat = 0
    rw [hs5_rax]
    rfl
  · -- 6. noFailedEffects
    intro _
    rfl
  · -- 7. calls
    intro c hc
    simp only [project, List.map_cons, List.map_nil, calls,
      inst0, inst1, inst2, inst3, inst4] at hc
    cases hc
  · -- 8. stack
    show stackUse e (observe e.cpu [inst0, inst1 a.preset, inst2, inst3, inst4]) ≤ 8
    rw [hobs]
    simp only [stackUse, List.foldl_cons, List.foldl_nil,
      hs1_rsp, hs2_rsp, hs3_rsp, hs4_rsp]
    rw [BitVec.add_comm (e.cpu.regs.get .rsp) 8, BitVec.add_sub_cancel]
    decide
  · -- 9. steps
    show 5 ≤ 5
    omega
  · -- 10. effects
    rfl
  · -- 11. Returned
    exact ⟨hs5_rip, hs5_rsp, hs5_saved, hs5_df⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro (e1 : Env) (e2 : Env) m1 m2 a (f1 : Cpu) (f2 : Cpu) r1 r2 ent1 ent2 adm1 adm2 hpub _ hexec1 hexec2
  obtain ⟨s11, s12, s13, s14, s15, _, hs11, hs12, hs13, hs14, _, hrun1, hcl1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s12_rsi, s11_rsp, s12_rsp, s13_rsp, s14_rsp⟩ :=
    exec_run ent1 adm1
  obtain ⟨s21, s22, s23, s24, s25, _, hs21, hs22, hs23, hs24, _, hrun2, hcl2,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s22_rsi, s21_rsp, s22_rsp, s23_rsp, s24_rsp⟩ :=
    exec_run ent2 adm2
  rcases hexec1 with ⟨tr1, htr1, htrc1, rfl⟩
  rcases hexec2 with ⟨tr2, htr2, htrc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := run_deterministic htr1 htrc1 hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := run_deterministic htr2 htrc2 hrun2 hcl2
  obtain ⟨⟨_, hadm1, _⟩, _⟩ := adm1
  obtain ⟨⟨_, hadm2, _⟩, _⟩ := adm2
  rcases hpub with ⟨hbase, hts, heo, hbd, hrip, hrsp, hdf, hargs⟩
  have hrdi1 : e1.cpu.regs.get .rdi = addr a.slot := hadm1.argValues 0 (by simp [argList])
  have hrdi2 : e2.cpu.regs.get .rdi = addr a.slot := hadm2.argValues 0 (by simp [argList])
  have hobs1 : observe e1.cpu [inst0, inst1 a.preset, inst2, inst3, inst4] =
      [(e1.cpu, inst0), (s11, inst1 a.preset), (s12, inst2), (s13, inst3), (s14, inst4)] := by
    simp [observe, hs11, hs12, hs13, hs14]
  have hobs2 : observe e2.cpu [inst0, inst1 a.preset, inst2, inst3, inst4] =
      [(e2.cpu, inst0), (s21, inst1 a.preset), (s22, inst2), (s23, inst3), (s24, inst4)] := by
    simp [observe, hs21, hs22, hs23, hs24]
  have hpred_eq : (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    funext p
    simp [stack, stackLow, code, hrsp, hbd, hbase, hts]
  have hacc_eq : ∀ b,
      ((accessList (observe e1.cpu [inst0, inst1 a.preset, inst2, inst3, inst4])).filter
        fun x => x.write == b).flatMap Lantern.Models.X86_64.DataAccess.addresses =
      ((accessList (observe e2.cpu [inst0, inst1 a.preset, inst2, inst3, inst4])).filter
        fun x => x.write == b).flatMap Lantern.Models.X86_64.DataAccess.addresses := by
    intro b
    rw [hobs1, hobs2]
    simp [accessList, accessOf, inst0, inst1, inst2, inst3, inst4,
      Lantern.Models.X86_64.dataAccesses, Lantern.Models.X86_64.operandAccess,
      Ea.offset, hrdi1, hrdi2, s12_rsi, s22_rsi, s14_rsp, s24_rsp, hrsp]
  have hcalls_nil : ∀ (e' : Env) (s1' s2' s3' s4' : Cpu),
      X86.step inst0 e'.cpu = s1' →
      X86.step (inst1 a.preset) s1' = s2' →
      X86.step inst2 s2' = s3' →
      X86.step inst3 s3' = s4' →
      calls e' (observe e'.cpu [inst0, inst1 a.preset, inst2, inst3, inst4]) = [] := by
    intro e' s1' s2' s3' s4' h1 h2 h3 h4
    simp [observe, calls, callName, inst0, inst1, inst2, inst3, inst4]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp only [project, List.map_cons, List.map_nil, dataBytes, hacc_eq false, hpred_eq]
  · simp only [project, List.map_cons, List.map_nil, dataBytes, hacc_eq true, hpred_eq]
  · simp only [project, List.map_cons, List.map_nil,
      hcalls_nil e1 s11 s12 s13 s14 hs11 hs12 hs13 hs14,
      hcalls_nil e2 s21 s22 s23 s24 hs21 hs22 hs23 hs24]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a0 : Args := ⟨.mainnet, 0x20000, 0x30000⟩
  let base0 : Val := addr 0x10000
  let rsp0 : Val := addr 0x40008
  let retAddr0 : Val := addr 0x50000
  let memWithCode := (List.range bytes0.size).foldl
    (fun acc i => acc.write (base0 + BitVec.ofNat 64 i) bytes0[i]!.toBitVec) Mem.empty
  let mem0 := memWithCode.writeSize .q rsp0 retAddr0
  let cpu0 : Cpu :=
    { regs := ((({} : Regs).set .rdi (addr 0x20000)).set .rsi (addr 0x30000)).set .rsp rsp0
      rip := base0
      flags := { df := false }
      mem := mem0
      ms := none }
  let e0 : Env :=
    { base := base0
      textSize := bytes0.size
      fetch := fetchImage base0 bytes0
      loaded := ImageLoaded base0 bytes0
      valid := ValidBase base0 bytes0.size
      calleeName := fun _ => "?"
      cpu := cpu0
      authority :=
        { readable := fun _ => True
          writable := fun _ => True
          executable := fun _ => True }
      bound := 8
      entryOffset := 0 }
  let m0 : Memory := fun p => mem0.read p
  refine ⟨e0, m0, a0, ?_, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, ?_⟩
    left; decide
  · have hloaded : ImageLoaded base0 bytes0 mem0 := by
      intro j hj
      have hj13 : j < 13 := hj
      have hnotW : ¬Within 0x40008 8 (base0 + BitVec.ofNat 64 j) := by
        dsimp only [Within, base0, addr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x10000 + j < 2 ^ 64)]
        omega
      change (memWithCode.writeN (addr 0x40008) retAddr0 8).read (base0 + BitVec.ofNat 64 j) = bytes0[j]!.toBitVec
      rw [writeN_read_outside memWithCode (base0 + BitVec.ofNat 64 j) 8 0x40008 retAddr0 (by decide) hnotW]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
                         j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hret : canonical (mem0.readSize .q rsp0) = true := by
      have hread : mem0.readSize .q rsp0 = retAddr0 := by
        have h : (mem0.readSize .q (addr 0x40008)).toNat = retAddr0.toNat := by
          rw [readSize_q_eq_u64At mem0 0x40008 (by unfold Fits; decide)]
          exact readLE_writeN memWithCode 0x40008 retAddr0 (by unfold Fits; decide)
        exact BitVec.eq_of_toNat_eq h
      rw [hread]
      decide
    have hstk : ∀ p, stack e0 p →
        ¬code e0 p ∧ ¬spec.readable m0 a0 p ∧ ¬spec.writable m0 a0 p := by
      intro p hp
      dsimp only [stack, stackLow, e0, cpu0] at hp
      have hp' : (p - rsp0).toNat < 8 := by
        simpa [rsp0] using hp
      have hp_range : 0x40008 ≤ p.toNat ∧ p.toNat < 0x40010 := by
        have hp_lt := p.isLt
        by_cases hle : 0x40008 ≤ p.toNat
        · have hsub' : (p - rsp0).toNat = p.toNat - 0x40008 := by
            have := BitVec.toNat_sub_of_le (show rsp0 ≤ p by simpa [BitVec.le_def, rsp0] using hle)
            simpa [rsp0] using this
          omega
        · exfalso
          have : (p - rsp0).toNat = 2 ^ 64 - 0x40008 + p.toNat := by
            rw [BitVec.toNat_sub]; change (2 ^ 64 - 0x40008 + p.toNat) % 2 ^ 64 = _
            rw [Nat.mod_eq_of_lt (by omega)]
          omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        dsimp only [code, e0] at hc
        have hbp : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
        have hsub := BitVec.toNat_sub_of_le hbp
        have hb : base0.toNat = 0x10000 := rfl
        have hsz : bytes0.size = 13 := rfl
        omega
      · intro hr
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hr
        omega
      · intro hw
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
        omega
    have hda : ∀ p, spec.writable m0 a0 p → ¬code e0 p := by
      intro p hw hc
      change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
      dsimp only [code, e0] at hc
      have hbp : base0 ≤ p := by simpa [BitVec.le_def, base0] using (by omega : 0x10000 ≤ p.toNat)
      have hsub := BitVec.toNat_sub_of_le hbp
      have hb : base0.toNat = 0x10000 := rfl
      have hsz : bytes0.size = 13 := rfl
      omega
    have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
    have himg0 : HasImage e0 ⟨none, .mainnet, some .phase0, 0⟩ :=
      ⟨rfl, rfl, Iff.rfl, fun _ => Iff.rfl, rfl⟩
    refine ⟨⟨⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, himg0⟩, ?_, rfl⟩,
      ⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, rfl, himg0⟩⟩
    exact
      { valid := by dsimp only [e0]; unfold ValidBase base0; decide
        loaded := hloaded
        live := rfl
        pc := by simp [e0, cpu0]
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argList, a0] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e0, cpu0, argList, a0, X86_64.sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by change 8 ≤ (0x40008 : Nat) + 8 ∧ (0x40008 : Nat) + 8 ≤ 2 ^ 64; decide
        returnCanonical := hret
        stackApart := hstk
        dataApart := hda
        codePerm := fun _ _ => ⟨trivial, trivial⟩
        stackPerm := fun _ _ => ⟨trivial, trivial⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ _ => ⟨trivial, trivial⟩ }

end Lantern.X86_64.lantern_compute_epoch_at_slot
