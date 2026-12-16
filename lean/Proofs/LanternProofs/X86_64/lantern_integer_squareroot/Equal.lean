import X86.Theorems
import LanternReference.IntegerSquareroot
import LanternModels.X86_64.lantern_integer_squarerootImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_integer_squareroot` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_integer_squareroot

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_integer_squareroot
open Lantern.Reference
open Lantern.Reference.IntegerSquareroot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.IntegerSquareroot.Args

/-- Worst-case instruction count: 12 entry/exit + 10 * 64 loop iterations = 652. -/
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 652

private def i0  : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 0xffffffffffffffff#64), 4⟩
private def i7  : Instr := ⟨.jcc .ne 16#64, 2⟩
private def i9  : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffff#64), 10⟩
private def i19 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i22 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i24 : Instr := ⟨.ret, 1⟩
private def i25 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
private def i28 : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
private def i31 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1#64), 4⟩
private def i35 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 1#8), 3⟩
private def i38 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩
private def i41 : Instr := ⟨.jcc .ae 22#64, 2⟩
private def i43 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩
private def i46 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩
private def i49 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i51 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i54 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def i57 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 1#8), 3⟩
private def i60 : Instr := ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
private def i63 : Instr := ⟨.jmp (.rel 0xffffffffffffffe5#64), 2⟩
private def i65 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩
private def i68 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i70 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 7  => some i7
  | 9  => some i9
  | 19 => some i19
  | 22 => some i22
  | 24 => some i24
  | 25 => some i25
  | 28 => some i28
  | 31 => some i31
  | 35 => some i35
  | 38 => some i38
  | 41 => some i41
  | 43 => some i43
  | 46 => some i46
  | 49 => some i49
  | 51 => some i51
  | 54 => some i54
  | 57 => some i57
  | 60 => some i60
  | 63 => some i63
  | 65 => some i65
  | 68 => some i68
  | 70 => some i70
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Contract.machine spec argList fixEnv

/-! ### Memory & BitVec Helpers -/

private theorem testBit_eq_div_mod (n i : Nat) :
    n.testBit i = ((n / 2 ^ i) % 2 != 0) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]

private theorem or_mul256_eq_add (x y : Nat) (hy : y < 256) :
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
    have hright : y.testBit i = false := by rw [testBit_eq_div_mod, hy0]; rfl
    have hleft : (x <<< 8).testBit i = x.testBit (i - 8) := by
      simp [Nat.testBit_shiftLeft, show 8 ≤ i by omega]
    have hdiv : (y + 256 * x) / 2 ^ i = x / 2 ^ (i - 8) := by
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hy, Nat.zero_add]
    rw [hright, Bool.or_false, hleft, testBit_eq_div_mod, testBit_eq_div_mod, hdiv]

private theorem addr_add_one (a : Nat) (h : a + 1 < 2 ^ 64) : addr a + 1 = addr (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem readN_eq_readLE (mem : Mem) :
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

private theorem readSize_q_eq_u64At (mem : Mem) (a : Nat) (hf : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At (fun p => mem.read p) a :=
  readN_eq_readLE mem 8 a (Nat.le_refl 8) hf

private theorem writeN_read_pres (mem : Mem) (a : Nat) :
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

private theorem writeN_read_add (mem : Mem) :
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

private theorem writeN_read_outside (mem : Mem) (p : Lantern.Reference.Address) :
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

private theorem readLE_writeN_aux (mem : Mem) (base : Nat) (v0 : Val) (hfit : Fits base 8) :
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
      have hxmod : x % 256 ^ (w + 1) =
          (256 ^ (w + 1) * ((x / 256) / 256 ^ w) + (x % 256 + 256 * ((x / 256) % 256 ^ w))) % 256 ^ (w + 1) :=
        congrArg (· % 256 ^ (w + 1)) hx
      rw [hxmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hm (v0.toNat / 256 ^ k)

private theorem u64At_writeN_same (mem : Mem) (base : Nat) (v0 : Val) (hfit : Fits base 8) :
    u64At (fun p => (mem.writeN (addr base) v0 8).read p) base = v0.toNat := by
  have h := readLE_writeN_aux mem base v0 hfit 8 0 (by omega)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [e] at h
  unfold u64At
  rw [h]
  exact Nat.mod_eq_of_lt v0.isLt

private theorem bytesLoaded_writeN {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a : Nat) (v : Val) (hfit : Fits a 8)
    (hdisj : ∀ p, Within a 8 p → ¬Within base.toNat bytes.size p) :
    bytesLoaded bytes base (mem.writeN (addr a) v 8) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnot : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj (base + BitVec.ofNat 64 k.val) hw
    have hlt_add : base.toNat + k.val < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hload.1
    have hk64 : k.val < 2 ^ 64 := by omega
    have hadd : (base + BitVec.ofNat 64 k.val).toNat = base.toNat + k.val := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hlt_add]
    exact ⟨by rw [hadd]; omega, by rw [hadd]; exact Nat.add_lt_add_left k.isLt _⟩
  rw [writeN_read_outside mem _ 8 a v hfit hnot]
  exact (hload.2 k).2

private theorem readN_writeN_outside (mem : Mem) (base : Nat) (v : Val) (hfit : Fits base 8) :
    ∀ w p, p.toNat + w ≤ 2 ^ 64 → (∀ i < w, ¬Within base 8 (p + BitVec.ofNat 64 i)) →
      (mem.writeN (addr base) v 8).readN p w = mem.readN p w
  | 0, _, _, _ => rfl
  | w + 1, p, hp, hnot => by
    rw [Mem.readN, Mem.readN]
    have hb : (mem.writeN (addr base) v 8).read p = mem.read p := by
      apply writeN_read_outside mem p 8 base v hfit
      have h0 := hnot 0 (by omega)
      simpa using h0
    cases w with
    | zero => simp [Mem.readN, hb]
    | succ w' =>
      have hplt : p.toNat < 2 ^ 64 := p.isLt
      have hp1 : (p + 1).toNat = p.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : Val).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hrec := readN_writeN_outside mem base v hfit (w' + 1) (p + 1) (by omega) (fun i hi => by
        have hadd : (p + 1) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
          change p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]
        rw [hadd]
        exact hnot (i + 1) (by omega))
      rw [hb, hrec]

private theorem stack_rsp_slot (e : Contract.Env) (hbound : e.bound = 8)
    (_hfits : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) (i : Nat) (hi : i < 8) :
    Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
  unfold Contract.stack Contract.stackLow
  rw [hbound]
  have hsub0 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
    apply BitVec.eq_of_toNat_eq
    rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
  rw [hsub0, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  exact hi

/-! ### Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q .r8 { base := some .rdi } (len := 3) hlive rfl
  change X86.step i0 s = _ at h
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get .r8 = 0xffffffffffffffff#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_reg_imm .q .r8 0xffffffffffffffff#64 (len := 4) hlive
  change X86.step i3 s = _ at h
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
  by_cases heq : s.regs.get .r8 = 0xffffffffffffffff#64
  · rw [heq]; decide
  · have hnz : s.regs.get .r8 - 0xffffffffffffffff#64 ≠ 0#64 := by
      intro hsub
      apply heq
      bv_omega
    simp [hnz, heq]

private theorem step_i7_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false)
    (hcan : canonical (s.rip + 2#64 + 16#64) = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 16#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ne.eval s.flags = true := by simp [Cc.eval, hzf]
  have h := step_jcc .ne 16#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i7 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i7_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ne.eval s.flags = false := by simp [Cc.eval, hzf]
  have h := step_jcc .ne 16#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i7 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i9 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i9 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 10#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0xffffffff#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .q .rax 0xffffffff#64 (len := 10) hlive
  change X86.step i9 s = _ at h
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rsi (len : Nat) (r : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get r) ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_mov_mem_reg .q { base := some .rsi } r (len := len) hlive rfl
  rw [h]
  exact ⟨hlive, by simp [Ea.addr, Ea.offset, getReg_q], rfl, rfl, fun _ => rfl⟩

private theorem step_xor_zero_d (len : Nat) (r : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (len := len) hlive
  rw [h]
  have hxor : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    have hx : s.getReg .d r ^^^ s.getReg .d r = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
    rw [hx]; simp [Value.trunc]
  have hwv : ∀ old : Val, Value.writeView .d old 0#64 = 0#64 := fun old => by
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hxor, hwv]; exact Regs.get_set_same _ _ _
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_ret_inst (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, len⟩ s
    s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := len) hlive (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_q (len : Nat) (dst src : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q dst src (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, getReg_q]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i31 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i31 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = s.regs.get .r9 + 1#64 ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i31 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .r9) (Value.trunc .q 1#64) s.flags)).setReg .q .r9
        (Flags.addResult .q (s.getReg .q .r9) (Value.trunc .q 1#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i31, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]; simp [Flags.addResult, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_shr_1 (len : Nat) (r : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.shift .shr .q (.reg r) (.imm8 1#8), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r >>> 1 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_shift_reg_nonzero .shr .q r 1#8 (len := len) hlive (by decide)
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.shiftCount, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i38 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .r9).toNat < (s.regs.get .rcx).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_reg_reg .q .r9 .rcx (len := 3) hlive
  change X86.step i38 s = _ at h
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Flags.sub, Flags.subCF, uval_q, getReg_q]

private theorem step_i41_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false)
    (hcan : canonical (s.rip + 2#64 + 22#64) = true) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 22#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = true := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 22#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i41 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i41_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = false := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 22#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i41 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i51 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hpos : 1 ≤ (s.regs.get .rcx).toNat) :
    let s' := X86.step i51 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hdiv_lt : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
    have hle : (s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≤ (s.regs.get .rax).toNat :=
      Nat.div_le_self _ _
    have hlt := (s.regs.get .rax).isLt
    omega
  have hpair : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax) (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
            BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi]
    dsimp only [Value.divPairU]
    have hd_eq : Value.uval .q (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) = (s.regs.get .rcx).toNat := by
      simp [Cpu.readOperand, uval_q, getReg_q]
    have hne : ((s.regs.get .rcx).toNat == 0) = false := beq_false_of_ne (by omega)
    have hdv_eq : Value.dividendU .q 0#64 (s.getReg .q .rax) = (s.regs.get .rax).toNat := by
      simp [Value.dividendU, uval_q, getReg_q]
    rw [hd_eq, hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hdv_eq]
    rw [ite_eq_right (by simpa [Size.bits] using hdiv_lt)]
  have hlock : (Op.muldiv .div .q (.reg .rcx)).lockIllegal = false := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.undefBit_ms]; exact hlive
  · simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.undefBit_mem]
  · simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags]
  · simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Flags.divFlags, Flags.allSixUndef, Cpu.undefBit_flags]
  · simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Value.writeView]
    rw [Regs.get_set_ne _ .rdx .rax _ (by decide), Regs.get_set_same]
  · intro g hga hgd
    simp only [X86.step, hstop, i51, hlock, Bool.false_eq_true, ↓reduceIte, hpair,
      Cpu.setRip, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.undefBit_regs]
    rw [Regs.get_set_ne _ .rdx g _ hgd.symm, Regs.get_set_ne _ .rax g _ hga.symm]

private theorem step_i54 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i54 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax + s.regs.get .rcx ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q .rax .rcx (len := 3) hlive
  change X86.step i54 s = _ at h
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i63 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 2#64 + 0xffffffffffffffe5#64) = true) :
    let s' := X86.step i63 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0xffffffffffffffe5#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel 0xffffffffffffffe5#64 (len := 2) hlive hcan
  change X86.step i63 s = _ at h
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

/-! ### Common Epilogue & Newton Loop -/

def loopPCs (base : Val) : Nat → List Val
  | 0 => [base+38,base+41,base+65,base+68,base+70]
  | i+1 => [base+38,base+41,base+43,base+46,base+49,base+51,base+54,base+57,base+60,base+63] ++ loopPCs base i

def pcs (base : Val) (n : Nat) :=
  if n = 2^64-1 then [base,base+3,base+7,base+9,base+19,base+22,base+24]
  else [base,base+3,base+7,base+25,base+28,base+31,base+35] ++ loopPCs base (newtonCount n n ((n+1)/2))

private theorem eval_write_ret (e : Contract.Env) (viewer : Contract.Env)
    (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (s : Cpu) (a : Args) (resVal : Val)
    (offStore offXor offRet : Nat) (iStore iXor iRet : Instr) (r : GPR)
    (hfix : fixEnv e) (hload : bytesLoaded bytes0 e.base s.mem)
    (hlive : s.ms = none) (hrip : s.rip = e.base + BitVec.ofNat 64 offStore)
    (hdf : s.flags.df = false) (hrsi : s.regs.get .rsi = addr a.out) (hrval : s.regs.get r = resVal)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hmem_s : s.mem = e.cpu.mem)
    (hfit : Fits a.out 8) (hdisj : ∀ p, Within a.out 8 p → ¬Within e.base.toNat bytes0.size p)
    (hbound : e.bound = 8) (hfits_rsp : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretcan : canonical (s.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hstackApart_out : ∀ p, Within a.out 8 p → ¬Contract.stack e p)
    (hoff1 : offStore + 3 = offXor) (hoff2 : offXor + 2 = offRet)
    (hoff_lt1 : offStore < 2 ^ 64) (hoff_lt2 : offXor < 2 ^ 64) (hoff_lt3 : offRet < 2 ^ 64)
    (hins1 : instrAt offStore = some iStore) (hins2 : instrAt offXor = some iXor) (hins3 : instrAt offRet = some iRet)
    (hfit1 : offStore + iStore.len ≤ bytes0.size) (hfit2 : offXor + iXor.len ≤ bytes0.size)
    (hfit3 : offRet + iRet.len ≤ bytes0.size)
    (hi1 : iStore = ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩)
    (hi2 : iXor = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
    (hi3 : iRet = ⟨.ret, 1⟩) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      f.ms = none ∧ tr.map Prod.fst = [e.base + BitVec.ofNat 64 offStore,e.base + BitVec.ofNat 64 offXor,e.base + BitVec.ofNat 64 offRet] ∧
      tr.length = 3 ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes viewer false (observe s (tr.map Prod.snd)) = [] ∧
      dataBytes viewer true (observe s (tr.map Prod.snd)) =
        (DataAccess.mk true (addr a.out) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = s.mem.writeSize .q (addr a.out) resVal ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f := by
  rcases hfix with ⟨htext, _, hfetch, _, _⟩
  subst hi1 hi2 hi3
  have hf1 : e.fetch s = some ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩ := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s offStore _ hload hrip hins1 hfit1 hoff_lt1
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩ s := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem0, hs1_rip0, hs1_df, hs1_keep⟩ := step_mov_rsi 3 r s hlive
  rw [← hs1_eq] at hs1_live hs1_mem0 hs1_rip0 hs1_df hs1_keep
  have hs1_mem : s1.mem = s.mem.writeSize .q (addr a.out) resVal := by
    rw [hs1_mem0, hrsi, hrval]
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 offXor := by
    rw [hs1_rip0, hrip, BitVec.add_assoc, show (BitVec.ofNat 64 3 : Val) = BitVec.ofNat 64 3 from rfl,
      ← BitVec.ofNat_add, hoff1]
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by
    rw [hs1_mem]; exact bytesLoaded_writeN hload a.out resVal hfit hdisj
  have hf2 : e.fetch s1 = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 offXor _ hload1 hs1_rip hins2 hfit2 hoff_lt2
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rax, hs2_keep⟩ := step_xor_zero_d 2 .rax s1 hs1_live
  rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_rax hs2_keep
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 offRet := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc, show (BitVec.ofNat 64 2 : Val) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add, hoff2]
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem]; exact hload1
  have hf3 : e.fetch s2 = some ⟨.ret, 1⟩ := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 offRet _ hload2 hs2_rip hins3 hfit3 hoff_lt3
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step ⟨.ret, 1⟩ s2 := ⟨_, rfl⟩
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_keep .rsp (by decide), hs1_keep .rsp, hrsp]
  have hread_rsp : s2.mem.readSize .q (s2.regs.get .rsp) = s.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs2_mem, hs1_mem, hs2_rsp]
    exact readN_writeN_outside s.mem a.out resVal hfit 8 (e.cpu.regs.get .rsp) hfits_rsp
      (fun i hi => fun hw => hstackApart_out _ hw (stack_rsp_slot e hbound hfits_rsp i hi))
  have hs2_retcan : canonical (s2.mem.readSize .q (s2.regs.get .rsp)) = true := by
    rw [hread_rsp]; exact hretcan
  obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_keep⟩ := step_ret_inst 1 s2 hs2_live hs2_retcan
  rw [← hf_eq] at hf_mem hf_rip hf_rsp hf_df hf_keep
  let tr : List (Val × Instr) := [
    (s.rip, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
    (s1.rip, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
    (s2.rip, ⟨.ret, 1⟩)
  ]
  have hrun : Run e.fetch s tr f :=
    .step hlive hf1 (by rw [← hs1_eq]; exact .step hs1_live hf2 (by rw [← hs2_eq]; exact .step hs2_live hf3 (by rw [← hf_eq]; exact .nil _)))
  have hobs : observe s (tr.map Prod.snd) =
      [(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
       (s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
       (s2, ⟨.ret, 1⟩)] := by
    dsimp only [tr]
    simp only [List.map_cons, List.map_nil, observe]
    rw [← hs1_eq, ← hs2_eq]
  refine ⟨f, tr, hrun, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tr, closes, isReturn, isCall]
  · rw [hf_eq, step_ret_taken (len := 1) hs2_live (by simpa [Cpu.readMem] using hs2_retcan)]
    exact hs2_live
  · simp only [tr,List.map_cons,List.map_nil,hrip,hs1_rip,hs2_rip]
  · intro p hp
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  · rw [hobs]
    have h1 : Contract.dataBytes viewer false
        ([(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
          (s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)] : List (Cpu × Instr)) = [] := by
      simp [Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : Contract.dataBytes viewer false [(s2, ⟨.ret, 1⟩)] = [] := by
      simp only [Contract.dataBytes,accessList,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [show accessOf ⟨.ret,1⟩ s2 = [⟨false,s2.regs.get .rsp,8⟩] from rfl]
      simp only [List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,DataAccess.addresses,List.filter_eq_nil_iff,List.mem_map,List.mem_range]
      rintro p ⟨j,hj,rfl⟩
      have stk : Contract.stack e (s2.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Contract.stack Contract.stackLow
        rw [hs2_rsp,hbound]
        have eq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
            (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by bv_omega
        rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact hj
      simp [incl _ stk]
    have hsp :
        ([(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
          (s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
          (s2, ⟨.ret, 1⟩)] : List (Cpu × Instr)) =
        [(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
         (s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)] ++ [(s2, ⟨.ret, 1⟩)] := rfl
    rw [hsp, dataBytes_append, h1, h2]; rfl
  · rw [hobs]
    have hsp :
        ([(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩),
          (s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
          (s2, ⟨.ret, 1⟩)] : List (Cpu × Instr)) =
        [(s, ⟨.mov .q (.mem { base := some .rsi }) (.reg r), 3⟩)] ++
        [(s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)] ++ [(s2, ⟨.ret, 1⟩)] := rfl
    rw [hsp, dataBytes_append, dataBytes_append]
    have h1 : Contract.dataBytes viewer true [(s1, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)] = [] := by
      simp [Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : Contract.dataBytes viewer true [(s2, ⟨.ret, 1⟩)] = [] := by
      simp [Contract.dataBytes, accessList,accessOf,dataAccesses]
    rw [h1, h2, List.append_nil, List.append_nil]
    simp [Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsi]
  · intro x hx
    simp only [tr, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrsp
    · rw [hs1_keep .rsp, hrsp]
    · exact hs2_rsp
  · rw [hf_mem, hs2_mem, hs1_mem]
  · rw [hf_keep .rax (by decide), hs2_rax]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hread_rsp, hmem_s]
    · rw [hf_rsp, hs2_rsp]; rfl
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_keep g hgrsp, hs2_keep g hgrax, hs1_keep g, hsaved g hg]
    · rw [hf_df, hs2_df, hs1_df, hdf]

private theorem eval_loop (e : Contract.Env) (viewer : Contract.Env)
    (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (a : Args) (n : Val)
    (hfix : fixEnv e) (hload_init : bytesLoaded bytes0 e.base e.cpu.mem)
    (hn_lt : n.toNat < 2 ^ 64 - 1)
    (hfit : Fits a.out 8) (hdisj : ∀ p, Within a.out 8 p → ¬Within e.base.toNat bytes0.size p)
    (hbound : e.bound = 8) (hfits_rsp : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hstackApart_out : ∀ p, Within a.out 8 p → ¬Contract.stack e p)
    (xNat : Nat) (s : Cpu) (x y : Val)
    (hx_eq : x.toNat = xNat)
    (hlive : s.ms = none) (hmem : s.mem = e.cpu.mem) (hrip : s.rip = e.base + 38#64) (hdf : s.flags.df = false)
    (hrsi : s.regs.get .rsi = addr a.out) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hr8 : s.regs.get .r8 = n) (hrcx : s.regs.get .rcx = x) (hr9 : s.regs.get .r9 = y)
    (_hx_lo : n.toNat.sqrt ≤ x.toNat) (hy_lo : n.toNat.sqrt ≤ y.toNat) (hy_hi : y.toNat ≤ 2 ^ 63 - 1)
    (hn0_zero : n.toNat = 0 → y.toNat = 0 ∧ x.toNat = 0)
    (hy_pos : y.toNat < x.toNat → 1 ≤ y.toNat)
    (_hstep : x.toNat ≤ y.toNat → y.toNat = newtonStep n.toNat x.toNat ∨ x = n ∧ y.toNat = (n.toNat + 1) / 2) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      f.ms = none ∧ tr.map Prod.fst = loopPCs e.base (newtonCount n.toNat x.toNat y.toNat) ∧
      tr.length = 5 + 10 * newtonCount n.toNat x.toNat y.toNat ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes viewer false (observe s (tr.map Prod.snd)) = [] ∧
      dataBytes viewer true (observe s (tr.map Prod.snd)) =
        (DataAccess.mk true (addr a.out) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) ∧
      (∀ z ∈ observe s (tr.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (newtonRun n.toNat x.toNat y.toNat)) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f := by
    rcases hfix with ⟨htext, hentry, hfetch, hloaded, hval⟩
    have hfix' : fixEnv e := ⟨htext, hentry, hfetch, hloaded, hval⟩
    have hload : bytesLoaded bytes0 e.base s.mem := by rw [hmem]; exact hload_init
    have hf38 : e.fetch s = some i38 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 38 i38 hload hrip rfl (by decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i38 s := ⟨_, rfl⟩
    obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_cf, hs1_keep⟩ := step_i38 s hlive
    rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_cf hs1_keep
    have hs1_rip : s1.rip = e.base + 41#64 := by rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
    have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload
    have hf41 : e.fetch s1 = some i41 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 41 i41 hload1 hs1_rip rfl (by decide)
    by_cases hlt : y.toNat < x.toNat
    · have hcf_t : s1.flags.cf = true := by rw [hs1_cf, hrcx, hr9, decide_eq_true hlt]
      obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i41 s1 := ⟨_, rfl⟩
      obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ := step_i41_fall s1 hs1_live hcf_t
      rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
      have hs2_rip : s2.rip = e.base + 43#64 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
      have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem]; exact hload1
      have hf43 : e.fetch s2 = some i43 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 43 i43 hload2 hs2_rip rfl (by decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i43 s2 := ⟨_, rfl⟩
      obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rcx, hs3_keep⟩ := step_mov_q 3 .rcx .r9 s2 hs2_live
      have hs3_u : s3 = X86.step ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩ s2 := hs3_eq
      rw [← hs3_u] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_rcx hs3_keep
      have hs3_rip : s3.rip = e.base + 46#64 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
      have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
      have hf46 : e.fetch s3 = some i46 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 46 i46 hload3 hs3_rip rfl (by decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i46 s3 := ⟨_, rfl⟩
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax, hs4_keep⟩ := step_mov_q 3 .rax .r8 s3 hs3_live
      have hs4_u : s4 = X86.step ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ s3 := hs4_eq
      rw [← hs4_u] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_rax hs4_keep
      have hs4_rip : s4.rip = e.base + 49#64 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
      have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
      have hf49 : e.fetch s4 = some i49 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 49 i49 hload4 hs4_rip rfl (by decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i49 s4 := ⟨_, rfl⟩
      obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rdx, hs5_keep⟩ := step_xor_zero_d 2 .rdx s4 hs4_live
      have hs5_u : s5 = X86.step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s4 := hs5_eq
      rw [← hs5_u] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_rdx hs5_keep
      have hs5_rip : s5.rip = e.base + 51#64 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
      have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5_mem]; exact hload4
      have hf51 : e.fetch s5 = some i51 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 51 i51 hload5 hs5_rip rfl (by decide)
      have hs5_rcx : s5.regs.get .rcx = y := by
        rw [hs5_keep .rcx (by decide), hs4_keep .rcx (by decide), hs3_rcx, hs2_keep .r9, hs1_keep .r9, hr9]
      have hs5_rax : s5.regs.get .rax = n := by
        rw [hs5_keep .rax (by decide), hs4_rax, hs3_keep .r8 (by decide), hs2_keep .r8, hs1_keep .r8, hr8]
      have hy1 : 1 ≤ y.toNat := hy_pos hlt
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i51 s5 := ⟨_, rfl⟩
      obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_rax, hs6_keep⟩ :=
        step_i51 s5 hs5_live hs5_rdx (by rw [hs5_rcx]; exact hy1)
      rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_rax hs6_keep
      have hs6_rip : s6.rip = e.base + 54#64 := by rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; rfl
      have hload6 : bytesLoaded bytes0 e.base s6.mem := by rw [hs6_mem]; exact hload5
      have hf54 : e.fetch s6 = some i54 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 54 i54 hload6 hs6_rip rfl (by decide)
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i54 s6 := ⟨_, rfl⟩
      obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_rax, hs7_keep⟩ := step_i54 s6 hs6_live
      rw [← hs7_eq] at hs7_live hs7_mem hs7_rip0 hs7_df hs7_rax hs7_keep
      have hs7_rip : s7.rip = e.base + 57#64 := by rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; rfl
      have hload7 : bytesLoaded bytes0 e.base s7.mem := by rw [hs7_mem]; exact hload6
      have hf57 : e.fetch s7 = some i57 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 57 i57 hload7 hs7_rip rfl (by decide)
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i57 s7 := ⟨_, rfl⟩
      obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df, hs8_rax, hs8_keep⟩ := step_shr_1 3 .rax s7 hs7_live
      have hs8_u : s8 = X86.step ⟨.shift .shr .q (.reg .rax) (.imm8 1#8), 3⟩ s7 := hs8_eq
      rw [← hs8_u] at hs8_live hs8_mem hs8_rip0 hs8_df hs8_rax hs8_keep
      have hs8_rip : s8.rip = e.base + 60#64 := by rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; rfl
      have hload8 : bytesLoaded bytes0 e.base s8.mem := by rw [hs8_mem]; exact hload7
      have hf60 : e.fetch s8 = some i60 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s8 60 i60 hload8 hs8_rip rfl (by decide)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i60 s8 := ⟨_, rfl⟩
      obtain ⟨hs9_live, hs9_mem, hs9_rip0, hs9_df, hs9_r9, hs9_keep⟩ := step_mov_q 3 .r9 .rax s8 hs8_live
      have hs9_u : s9 = X86.step ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ s8 := hs9_eq
      rw [← hs9_u] at hs9_live hs9_mem hs9_rip0 hs9_df hs9_r9 hs9_keep
      have hs9_rip : s9.rip = e.base + 63#64 := by rw [hs9_rip0, hs8_rip, BitVec.add_assoc]; rfl
      have hload9 : bytesLoaded bytes0 e.base s9.mem := by rw [hs9_mem]; exact hload8
      have hf63 : e.fetch s9 = some i63 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s9 63 i63 hload9 hs9_rip rfl (by decide)
      have hcan38 : canonical (s9.rip + 2#64 + 0xffffffffffffffe5#64) = true := by
        have hsum : s9.rip + 2#64 + 0xffffffffffffffe5#64 = e.base + BitVec.ofNat 64 38 := by
          rw [hs9_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hsum]
        exact bytesLoaded_canonical_at hload9 38 (by decide)
      obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step i63 s9 := ⟨_, rfl⟩
      obtain ⟨hs10_live, hs10_mem, hs10_rip0, hs10_df, hs10_keep⟩ := step_i63 s9 hs9_live hcan38
      rw [← hs10_eq] at hs10_live hs10_mem hs10_rip0 hs10_df hs10_keep
      have hs10_rip : s10.rip = e.base + 38#64 := by
        rw [hs10_rip0, hs9_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hs10_mem_eq : s10.mem = e.cpu.mem := by
        rw [hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem]
      have hs10_df_eq : s10.flags.df = false := by
        rw [hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
      have hs10_rsi : s10.regs.get .rsi = addr a.out := by
        rw [hs10_keep .rsi, hs9_keep .rsi (by decide), hs8_keep .rsi (by decide),
          hs7_keep .rsi (by decide), hs6_keep .rsi (by decide) (by decide),
          hs5_keep .rsi (by decide), hs4_keep .rsi (by decide), hs3_keep .rsi (by decide),
          hs2_keep .rsi, hs1_keep .rsi, hrsi]
      have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs10_keep .rsp, hs9_keep .rsp (by decide), hs8_keep .rsp (by decide),
          hs7_keep .rsp (by decide), hs6_keep .rsp (by decide) (by decide),
          hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide),
          hs2_keep .rsp, hs1_keep .rsp, hrsp]
      have hs10_saved : ∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg_rcx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hg_rax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hg_rdx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hg_r9  : g ≠ .r9  := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hs10_keep g, hs9_keep g hg_r9, hs8_keep g hg_rax, hs7_keep g hg_rax,
          hs6_keep g hg_rax hg_rdx, hs5_keep g hg_rdx, hs4_keep g hg_rax,
          hs3_keep g hg_rcx, hs2_keep g, hs1_keep g, hsaved g hg]
      have hs10_r8 : s10.regs.get .r8 = n := by
        rw [hs10_keep .r8, hs9_keep .r8 (by decide), hs8_keep .r8 (by decide),
          hs7_keep .r8 (by decide), hs6_keep .r8 (by decide) (by decide),
          hs5_keep .r8 (by decide), hs4_keep .r8 (by decide), hs3_keep .r8 (by decide),
          hs2_keep .r8, hs1_keep .r8, hr8]
      have hs10_rcx : s10.regs.get .rcx = y := by
        rw [hs10_keep .rcx, hs9_keep .rcx (by decide), hs8_keep .rcx (by decide),
          hs7_keep .rcx (by decide), hs6_keep .rcx (by decide) (by decide), hs5_rcx]
      have hadd_lt : y.toNat + n.toNat / y.toNat < 2 ^ 64 :=
        newtonStep_add_lt n.toNat y.toNat hn_lt hy_lo hy_hi hy1
      let y' : Val := BitVec.ofNat 64 (newtonStep n.toNat y.toNat)
      have hs10_r9 : s10.regs.get .r9 = y' := by
        rw [hs10_keep .r9, hs9_r9, hs8_rax, hs7_rax, hs6_rax, hs5_rax]
        rw [hs6_keep .rcx (by decide) (by decide), hs5_rcx]
        apply BitVec.eq_of_toNat_eq
        have hdiv_lt : n.toNat / y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) n.isLt
        have hsum_nat : (BitVec.ofNat 64 (n.toNat / y.toNat) + y).toNat = n.toNat / y.toNat + y.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsum_nat]
        simp only [y', newtonStep, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        congr 1; omega
      have hy'_nat : y'.toNat = newtonStep n.toNat y.toNat := by
        simp only [y', BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by unfold newtonStep; omega)
      have hy'_lo : n.toNat.sqrt ≤ y'.toNat := by
        rw [hy'_nat]; exact newtonStep_ge_sqrt n.toNat y.toNat hy1
      have hy'_hi : y'.toNat ≤ 2 ^ 63 - 1 := by
        rw [hy'_nat]; unfold newtonStep; omega
      have hy'_pos : y'.toNat < y.toNat → 1 ≤ y'.toNat := by
        intro hlt'
        have hn_nz : n.toNat ≠ 0 := fun h => by have := hn0_zero h; omega
        exact Nat.le_trans (sqrt_pos_of_pos (Nat.pos_of_ne_zero hn_nz)) hy'_lo
      obtain ⟨f, tr_rest, hrun_rest, hclos_rest, live_rest, pcs_rest, hlen_rest, hcall_rest, hdr_rest, hdw_rest, hrsp_rest,
        hmem_rest, hrax_rest, hret_rest⟩ :=
        eval_loop e viewer incl a n hfix' hload_init hn_lt hfit hdisj hbound hfits_rsp hretcan hstackApart_out
          y.toNat s10 y y' rfl hs10_live hs10_mem_eq hs10_rip hs10_df_eq hs10_rsi hs10_rsp
          hs10_saved hs10_r8 hs10_rcx hs10_r9 hy_lo hy'_lo hy'_hi (fun h => by have := hn0_zero h; omega) hy'_pos (fun _ => Or.inl hy'_nat)
      let tr10 : List (Val × Instr) := [
        (s.rip, i38), (s1.rip, i41), (s2.rip, i43), (s3.rip, i46), (s4.rip, i49),
        (s5.rip, i51), (s6.rip, i54), (s7.rip, i57), (s8.rip, i60), (s9.rip, i63)
      ]
      have hrun10 : Run e.fetch s tr10 s10 := by
        dsimp only [tr10]
        refine .step hlive hf38 ?_
        rw [← hs1_eq]; refine .step hs1_live hf41 ?_
        rw [← hs2_eq]; refine .step hs2_live hf43 ?_
        rw [← hs3_eq]; refine .step hs3_live hf46 ?_
        rw [← hs4_eq]; refine .step hs4_live hf49 ?_
        rw [← hs5_eq]; refine .step hs5_live hf51 ?_
        rw [← hs6_eq]; refine .step hs6_live hf54 ?_
        rw [← hs7_eq]; refine .step hs7_live hf57 ?_
        rw [← hs8_eq]; refine .step hs8_live hf60 ?_
        rw [← hs9_eq]; refine .step hs9_live hf63 ?_
        rw [← hs10_eq]; exact .nil _
      have htr_full := hrun10.append hrun_rest
      have hclos_full : closes 0 (tr10 ++ tr_rest) = true := by
        simpa [tr10, closes, isReturn, isCall, i38, i41, i43, i46, i49, i51, i54, i57, i60, i63] using hclos_rest
      have hcount_eq : newtonCount n.toNat x.toNat y.toNat = 1 + newtonCount n.toNat y.toNat y'.toNat := by
        conv => lhs; unfold newtonCount
        simp only [hlt, ↓reduceDIte, hy'_nat]
      have hrun_eq : newtonRun n.toNat x.toNat y.toNat = newtonRun n.toNat y.toNat y'.toNat := by
        conv => lhs; unfold newtonRun
        simp only [hlt, ↓reduceDIte, hy'_nat]
      have hobs_split : observe s ((tr10 ++ tr_rest).map Prod.snd) =
          observe s (tr10.map Prod.snd) ++ observe s10 (tr_rest.map Prod.snd) := by
        rw [List.map_append, observe_append, run_foldl_eq hrun10]
      have hnoacc10 : ∀ z ∈ accessList (observe s (tr10.map Prod.snd)), z.addresses = [] := by
        intro z hz
        simp only [tr10, observe, List.map_cons, List.map_nil, accessList, accessOf,
          dataAccesses, operandAccess, i38, i41, i43, i46, i49, i51, i54, i57, i60, i63,
          List.flatMap_cons, List.flatMap_nil, Option.getD_some, List.append_nil,
          List.not_mem_nil] at hz
      have hrsp10 : ∀ z ∈ observe s (tr10.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        simp only [tr10, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq,
          ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq, ← hs8_eq, ← hs9_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrsp
        · rw [hs1_keep .rsp, hrsp]
        · rw [hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs6_keep .rsp (by decide) (by decide), hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs7_keep .rsp (by decide), hs6_keep .rsp (by decide) (by decide), hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs8_keep .rsp (by decide), hs7_keep .rsp (by decide), hs6_keep .rsp (by decide) (by decide), hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
        · rw [hs9_keep .rsp (by decide), hs8_keep .rsp (by decide), hs7_keep .rsp (by decide), hs6_keep .rsp (by decide) (by decide), hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep .rsp, hs1_keep .rsp, hrsp]
      refine ⟨f, tr10 ++ tr_rest, htr_full, hclos_full, live_rest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrax_rest, hret_rest⟩
      · simp only [List.map_append,pcs_rest,tr10,List.map_cons,List.map_nil,hrip,hs1_rip,hs2_rip,hs3_rip,hs4_rip,hs5_rip,hs6_rip,hs7_rip,hs8_rip,hs9_rip,hcount_eq,Nat.add_comm 1,loopPCs] <;> rfl
      · simp only [List.length_append, hlen_rest, hcount_eq]; change 10 + (5 + 10 * _) = _; omega
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · simp only [tr10, List.mem_cons, List.not_mem_nil, or_false] at hp1
          rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hcall_rest p hp2
      · rw [hobs_split, dataBytes_append, dataBytes_eq_nil_of_no_access _ _ _ hnoacc10, hdr_rest]; rfl
      · rw [hobs_split, dataBytes_append, dataBytes_eq_nil_of_no_access _ _ _ hnoacc10, hdw_rest]; rfl
      · intro z hz
        rw [hobs_split, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact hrsp10 z h1
        · exact hrsp_rest z h2
      · rw [hmem_rest, hrun_eq]
    · have hge : x.toNat ≤ y.toNat := by omega
      have hcf_f : s1.flags.cf = false := by rw [hs1_cf, hrcx, hr9, decide_eq_false hlt]
      have hcan65 : canonical (s1.rip + 2#64 + 22#64) = true := by
        have hsum : s1.rip + 2#64 + 22#64 = e.base + BitVec.ofNat 64 65 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hsum]
        exact bytesLoaded_canonical_at hload1 65 (by decide)
      obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i41 s1 := ⟨_, rfl⟩
      obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ := step_i41_taken s1 hs1_live hcf_f hcan65
      rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
      have hs2_rip : s2.rip = e.base + 65#64 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem]; exact hload1
      have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_keep .rsi, hs1_keep .rsi, hrsi]
      have hs2_rcx : s2.regs.get .rcx = x := by rw [hs2_keep .rcx, hs1_keep .rcx, hrcx]
      have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_keep .rsp, hs1_keep .rsp, hrsp]
      have hs2_saved : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs2_keep g, hs1_keep g, hsaved g hg]
      have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem, hmem]
      have hs2_df_eq : s2.flags.df = false := by rw [hs2_df, hs1_df, hdf]
      have hs2_retcan : canonical (s2.mem.readSize .q (e.cpu.regs.get .rsp)) = true := by
        rw [hs2_mem_eq]; exact hretcan
      obtain ⟨f, tr_ep, hrun_ep, hclos_ep, live_ep, pcs_ep, hlen_ep, hcall_ep, hdr_ep, hdw_ep, hrsp_ep,
        hmem_ep, hrax_ep, hret_ep⟩ :=
        eval_write_ret e viewer incl s2 a x 65 68 70 i65 i68 i70 .rcx hfix' hload2 hs2_live hs2_rip hs2_df_eq
          hs2_rsi hs2_rcx hs2_rsp hs2_saved hs2_mem_eq hfit hdisj hbound hfits_rsp hs2_retcan hstackApart_out
          rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
          rfl rfl rfl
      let tr2 : List (Val × Instr) := [(s.rip, i38), (s1.rip, i41)]
      have hrun2 : Run e.fetch s tr2 s2 :=
        .step hlive hf38 (by rw [← hs1_eq]; exact .step hs1_live hf41 (by rw [← hs2_eq]; exact .nil _))
      have htr_full := hrun2.append hrun_ep
      have hclos_full : closes 0 (tr2 ++ tr_ep) = true := by
        simpa [tr2, closes, isReturn, isCall, i38, i41] using hclos_ep
      have hcount0 : newtonCount n.toNat x.toNat y.toNat = 0 := by
        unfold newtonCount; rw [dite_eq_right (fun h => absurd h hlt)]
      have hrun0 : newtonRun n.toNat x.toNat y.toNat = x.toNat := by
        unfold newtonRun; rw [dite_eq_right (fun h => absurd h hlt)]
      have hbv_x : BitVec.ofNat 64 (newtonRun n.toNat x.toNat y.toNat) = x := by
        rw [hrun0]; simp
      have hobs_split : observe s ((tr2 ++ tr_ep).map Prod.snd) =
          observe s (tr2.map Prod.snd) ++ observe s2 (tr_ep.map Prod.snd) := by
        rw [List.map_append, observe_append, run_foldl_eq hrun2]
      have hdr2 : Contract.dataBytes viewer false (observe s (tr2.map Prod.snd)) = [] := by
        simp [tr2, observe, Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, i38, i41]
      have hdw2 : Contract.dataBytes viewer true (observe s (tr2.map Prod.snd)) = [] := by
        simp [tr2, observe, Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, i38, i41]
      have hrsp2 : ∀ z ∈ observe s (tr2.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        simp only [tr2, observe, List.map_cons, List.map_nil, ← hs1_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hrsp
        · rw [hs1_keep .rsp, hrsp]
      refine ⟨f, tr2 ++ tr_ep, htr_full, hclos_full, live_ep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrax_ep, hret_ep⟩
      · simp only [List.map_append,pcs_ep,tr2,List.map_cons,List.map_nil,hrip,hs1_rip,hcount0,loopPCs] <;> rfl
      · simp only [List.length_append, hlen_ep, hcount0]; rfl
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · simp only [tr2, List.mem_cons, List.not_mem_nil, or_false] at hp1
          rcases hp1 with rfl | rfl <;> rfl
        · exact hcall_ep p hp2
      · rw [hobs_split, dataBytes_append, hdr2, hdr_ep]; rfl
      · rw [hobs_split, dataBytes_append, hdw2, hdw_ep]; rfl
      · intro z hz
        rw [hobs_split, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact hrsp2 z h1
        · exact hrsp_ep z h2
      · rw [hmem_ep, hs2_mem_eq, hbv_x]
termination_by xNat
decreasing_by exact Nat.lt_of_lt_of_eq hlt hx_eq

theorem evalIn (e : Contract.Env) (viewer : Contract.Env)
    (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f tr,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      f.ms = none ∧ tr.map Prod.fst = pcs e.base (u64At m a.n) ∧
      tr.length = (if u64At m a.n = 2 ^ 64 - 1 then 7 else 12 + 10 * newtonCount (u64At m a.n) (u64At m a.n) ((u64At m a.n + 1) / 2)) ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes viewer false (observe e.cpu (tr.map Prod.snd)) =
        (DataAccess.mk false (addr a.n) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) ∧
      dataBytes viewer true (observe e.cpu (tr.map Prod.snd)) =
        (DataAccess.mk true (addr a.out) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) ∧
      (∀ z ∈ observe e.cpu (tr.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref (u64At m a.n))) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f := by
  rcases hent with ⟨_, _, hfit_n, hfit_out, hapart⟩
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, hval⟩
  have hfix' : fixEnv e := ⟨htext, hentry, hfetch, hloaded, hval⟩
  have hload := hadm.loaded
  rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have hmem := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.n := by
    have h0 := hadm.argValues 0 (by simp [argList])
    simpa [argList, sysvArgRegs] using h0
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    have h1 := hadm.argValues 1 (by simp [argList])
    simpa [argList, sysvArgRegs] using h1
  have hbound8 : e.bound = 8 := by simpa [spec, stackBytes] using hbound
  have hfits_rsp : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hadm.stackFits.2
  have hdisj_out : ∀ p, Within a.out 8 p → ¬Within e.base.toNat bytes0.size p := by
    intro p hp hw
    apply hadm.dataApart p hp
    unfold Contract.code
    rw [htext]
    have hlo : e.base.toNat ≤ p.toNat := hw.1
    have hhi : p.toNat < e.base.toNat + bytes0.size := hw.2
    have hsub : (p - e.base).toNat = p.toNat - e.base.toNat :=
      BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hlo)
    rw [hsub]; omega
  have hstackApart_out : ∀ p, Within a.out 8 p → ¬Contract.stack e p :=
    fun p hp hst => (hadm.stackApart p hst).2.2 hp
  have hn_read : (e.cpu.mem.readSize .q (addr a.n)).toNat = u64At m a.n := by
    rw [readSize_q_eq_u64At e.cpu.mem a.n hfit_n]
    congr 1; funext p; exact hmem p
  have hn_lt64 : u64At m a.n < 2 ^ 64 := u64At_lt m a.n
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hrip0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r8, hs1_keep⟩ := step_i0 e.cpu hlive
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_r8 hs1_keep
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0, BitVec.add_assoc]; rfl
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload
  have hs1_r8_val : s1.regs.get .r8 = e.cpu.mem.readSize .q (addr a.n) := by rw [hs1_r8, hrdi]
  have hs1_r8_nat : (s1.regs.get .r8).toNat = u64At m a.n := by rw [hs1_r8_val, hn_read]
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 hload1 hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_zf, hs2_keep⟩ := step_i3 s1 hs1_live
  rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_zf hs2_keep
  have hs2_rip : s2.rip = e.base + 7#64 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem]; exact hload1
  have hf7 : e.fetch s2 = some i7 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 7 i7 hload2 hs2_rip rfl (by decide)
  by_cases hmax : u64At m a.n = 2 ^ 64 - 1
  · have hn_eq_max : s1.regs.get .r8 = 0xffffffffffffffff#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hs1_r8_nat, hmax]; rfl
    have hzf_t : s2.flags.zf = true := by rw [hs2_zf, hn_eq_max]; decide
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_keep⟩ := step_i7_fall s2 hs2_live hzf_t
    rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_keep
    have hs3_rip : s3.rip = e.base + 9#64 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
    have hf9 : e.fetch s3 = some i9 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 9 i9 hload3 hs3_rip rfl (by decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax, hs4_keep⟩ := step_i9 s3 hs3_live
    rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_rax hs4_keep
    have hs4_rip : s4.rip = e.base + 19#64 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by
      rw [hs4_keep .rsi (by decide), hs3_keep .rsi, hs2_keep .rsi, hs1_keep .rsi (by decide), hrsi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_keep .rsp (by decide), hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
    have hs4_saved : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgr8 : g ≠ .r8 := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hs4_keep g hgrax, hs3_keep g, hs2_keep g, hs1_keep g hgr8]
    have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    have hs4_df_eq : s4.flags.df = false := by rw [hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    have hs4_retcan : canonical (s4.mem.readSize .q (e.cpu.regs.get .rsp)) = true := by
      rw [hs4_mem_eq]; exact hretcan
    obtain ⟨f, tr_ep, hrun_ep, hclos_ep, live_ep, pcs_ep, hlen_ep, hcall_ep, hdr_ep, hdw_ep, hrsp_ep,
      hmem_ep, hrax_ep, hret_ep⟩ :=
      eval_write_ret e viewer incl s4 a 0xffffffff#64 19 22 24 i19 i22 i24 .rax hfix' hload4 hs4_live hs4_rip hs4_df_eq
        hs4_rsi hs4_rax hs4_rsp hs4_saved hs4_mem_eq hfit_out hdisj_out hbound8 hfits_rsp hs4_retcan hstackApart_out
        rfl rfl (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
        rfl rfl rfl
    let tr4 : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i9)]
    have hrun4 : Run e.fetch e.cpu tr4 s4 := by
      dsimp only [tr4]
      refine .step hlive hf0 ?_
      rw [← hs1_eq]; refine .step hs1_live hf3 ?_
      rw [← hs2_eq]; refine .step hs2_live hf7 ?_
      rw [← hs3_eq]; refine .step hs3_live hf9 ?_
      rw [← hs4_eq]; exact .nil _
    have htr_full := hrun4.append hrun_ep
    have hclos_full : closes 0 (tr4 ++ tr_ep) = true := by
      simpa [tr4, closes, isReturn, isCall, i0, i3, i7, i9] using hclos_ep
    have hobs_split : observe e.cpu ((tr4 ++ tr_ep).map Prod.snd) =
        observe e.cpu (tr4.map Prod.snd) ++ observe s4 (tr_ep.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrun4]
    have hacc4_r : Contract.dataBytes viewer false (observe e.cpu (tr4.map Prod.snd)) =
        (DataAccess.mk false (addr a.n) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) := by
      simp [tr4, observe, Contract.dataBytes, accessList, accessOf,
        dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi, i0, i3, i7, i9]
    have hacc4_w : Contract.dataBytes viewer true (observe e.cpu (tr4.map Prod.snd)) = [] := by
      simp [tr4, observe, Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3, i7, i9]
    have hrsp4 : ∀ z ∈ observe e.cpu (tr4.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      simp only [tr4, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_keep .rsp (by decide)
      · rw [hs2_keep .rsp, hs1_keep .rsp (by decide)]
      · rw [hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
    have hmax_bv : BitVec.ofNat 64 (ref (u64At m a.n)) = 0xffffffff#64 := by
      rw [hmax, ref_max]
    refine ⟨f, tr4 ++ tr_ep, htr_full, hclos_full, live_ep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrax_ep, hret_ep⟩
    · simp only [List.map_append,pcs_ep,tr4,List.map_cons,List.map_nil,hrip0,BitVec.add_zero,hs1_rip,hs2_rip,hs3_rip,pcs,ite_eq_left hmax] <;> rfl
    · simp [tr4, hlen_ep, hmax]
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · simp only [tr4, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> rfl
      · exact hcall_ep p h2
    · rw [hobs_split, dataBytes_append, hacc4_r, hdr_ep, List.append_nil]
    · rw [hobs_split, dataBytes_append, hacc4_w, hdw_ep]; rfl
    · intro z hz
      rw [hobs_split, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact hrsp4 z h1
      · exact hrsp_ep z h2
    · rw [hmem_ep, hs4_mem_eq, hmax_bv]
  · let nVal := s1.regs.get .r8
    have hnVal_nat : nVal.toNat = u64At m a.n := hs1_r8_nat
    have hn_lt : nVal.toNat < 2 ^ 64 - 1 := by rw [hnVal_nat]; omega
    have hne : nVal ≠ 0xffffffffffffffff#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [hnVal_nat] at this
      exact hmax this
    have hzf_f : s2.flags.zf = false := by rw [hs2_zf, decide_eq_false hne]
    have hcan25 : canonical (s2.rip + 2#64 + 16#64) = true := by
      have hsum : s2.rip + 2#64 + 16#64 = e.base + 25#64 := by
        rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hsum]
      exact bytesLoaded_canonical_at hload2 25 (by decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_keep⟩ := step_i7_taken s2 hs2_live hzf_f hcan25
    rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_keep
    have hs3_rip : s3.rip = e.base + 25#64 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
    have hf25 : e.fetch s3 = some i25 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 25 i25 hload3 hs3_rip rfl (by decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i25 s3 := ⟨_, rfl⟩
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rcx, hs4_keep⟩ := step_mov_q 3 .rcx .r8 s3 hs3_live
    have hs4_u : s4 = X86.step ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ s3 := hs4_eq
    rw [← hs4_u] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_rcx hs4_keep
    have hs4_rip : s4.rip = e.base + 28#64 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
    have hf28 : e.fetch s4 = some i28 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 28 i28 hload4 hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i28 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_r9, hs5_keep⟩ := step_mov_q 3 .r9 .r8 s4 hs4_live
    have hs5_u : s5 = X86.step ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ s4 := hs5_eq
    rw [← hs5_u] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_r9 hs5_keep
    have hs5_rip : s5.rip = e.base + 31#64 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
    have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5_mem]; exact hload4
    have hf31 : e.fetch s5 = some i31 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 31 i31 hload5 hs5_rip rfl (by decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i31 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_r9, hs6_keep⟩ := step_i31 s5 hs5_live
    rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_r9 hs6_keep
    have hs6_rip : s6.rip = e.base + 35#64 := by rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; rfl
    have hload6 : bytesLoaded bytes0 e.base s6.mem := by rw [hs6_mem]; exact hload5
    have hf35 : e.fetch s6 = some i35 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 35 i35 hload6 hs6_rip rfl (by decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i35 s6 := ⟨_, rfl⟩
    obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_r9, hs7_keep⟩ := step_shr_1 3 .r9 s6 hs6_live
    have hs7_u : s7 = X86.step ⟨.shift .shr .q (.reg .r9) (.imm8 1#8), 3⟩ s6 := hs7_eq
    rw [← hs7_u] at hs7_live hs7_mem hs7_rip0 hs7_df hs7_r9 hs7_keep
    have hs7_rip : s7.rip = e.base + 38#64 := by rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; rfl
    have hs7_mem_eq : s7.mem = e.cpu.mem := by
      rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    have hs7_df_eq : s7.flags.df = false := by
      rw [hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    have hs7_rsi : s7.regs.get .rsi = addr a.out := by
      rw [hs7_keep .rsi (by decide), hs6_keep .rsi (by decide), hs5_keep .rsi (by decide),
        hs4_keep .rsi (by decide), hs3_keep .rsi, hs2_keep .rsi, hs1_keep .rsi (by decide), hrsi]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_keep .rsp (by decide), hs6_keep .rsp (by decide), hs5_keep .rsp (by decide),
        hs4_keep .rsp (by decide), hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
    have hs7_saved : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hg_r8 : g ≠ .r8 := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hg_rcx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hg_r9 : g ≠ .r9 := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hs7_keep g hg_r9, hs6_keep g hg_r9, hs5_keep g hg_r9, hs4_keep g hg_rcx,
        hs3_keep g, hs2_keep g, hs1_keep g hg_r8]
    have hs7_r8 : s7.regs.get .r8 = nVal := by
      rw [hs7_keep .r8 (by decide), hs6_keep .r8 (by decide), hs5_keep .r8 (by decide),
        hs4_keep .r8 (by decide), hs3_keep .r8, hs2_keep .r8]
    have hs7_rcx : s7.regs.get .rcx = nVal := by
      rw [hs7_keep .rcx (by decide), hs6_keep .rcx (by decide), hs5_keep .rcx (by decide),
        hs4_rcx, hs3_keep .r8, hs2_keep .r8]
    let y0 : Val := BitVec.ofNat 64 ((nVal.toNat + 1) / 2)
    have hs7_r9 : s7.regs.get .r9 = y0 := by
      rw [hs7_r9, hs6_r9, hs5_r9, hs4_keep .r8 (by decide), hs3_keep .r8, hs2_keep .r8]
      apply BitVec.eq_of_toNat_eq
      have h1 : (nVal + 1#64).toNat = nVal.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : Val).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1]
      simp only [y0, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hy0_nat : y0.toNat = (nVal.toNat + 1) / 2 := by
      simp only [y0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hy0_lo : nVal.toNat.sqrt ≤ y0.toNat := by
      rw [hy0_nat]; exact sqrt_le_succ_div_two nVal.toNat
    have hy0_hi : y0.toNat ≤ 2 ^ 63 - 1 := by rw [hy0_nat]; omega
    have hy0_pos : y0.toNat < nVal.toNat → 1 ≤ y0.toNat := by
      intro hlt0
      rw [hy0_nat] at hlt0 ⊢
      omega
    obtain ⟨f, tr_loop, hrun_loop, hclos_loop, live_loop, pcs_loop, hlen_loop, hcall_loop, hdr_loop, hdw_loop, hrsp_loop,
      hmem_loop, hrax_loop, hret_loop⟩ :=
      eval_loop e viewer incl a nVal hfix' hload hn_lt hfit_out hdisj_out hbound8 hfits_rsp hretcan hstackApart_out
        nVal.toNat s7 nVal y0 rfl hs7_live hs7_mem_eq hs7_rip hs7_df_eq hs7_rsi hs7_rsp
        hs7_saved hs7_r8 hs7_rcx hs7_r9 (sqrt_le_self nVal.toNat) hy0_lo hy0_hi (fun h => ⟨by rw [hy0_nat, h], h⟩) hy0_pos
        (fun _ => Or.inr ⟨rfl, hy0_nat⟩)
    let tr7 : List (Val × Instr) := [
      (e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7),
      (s3.rip, i25), (s4.rip, i28), (s5.rip, i31), (s6.rip, i35)
    ]
    have hrun7 : Run e.fetch e.cpu tr7 s7 := by
      dsimp only [tr7]
      refine .step hlive hf0 ?_
      rw [← hs1_eq]; refine .step hs1_live hf3 ?_
      rw [← hs2_eq]; refine .step hs2_live hf7 ?_
      rw [← hs3_eq]; refine .step hs3_live hf25 ?_
      rw [← hs4_eq]; refine .step hs4_live hf28 ?_
      rw [← hs5_eq]; refine .step hs5_live hf31 ?_
      rw [← hs6_eq]; refine .step hs6_live hf35 ?_
      rw [← hs7_eq]; exact .nil _
    have htr_full := hrun7.append hrun_loop
    have hclos_full : closes 0 (tr7 ++ tr_loop) = true := by
      simpa [tr7, closes, isReturn, isCall, i0, i3, i7, i25, i28, i31, i35] using hclos_loop
    have hobs_split : observe e.cpu ((tr7 ++ tr_loop).map Prod.snd) =
        observe e.cpu (tr7.map Prod.snd) ++ observe s7 (tr_loop.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrun7]
    have hacc7_r : Contract.dataBytes viewer false (observe e.cpu (tr7.map Prod.snd)) =
        (DataAccess.mk false (addr a.n) 8).addresses.filter
          (fun p => !(decide (Contract.stack viewer p)) && !(decide (Contract.code viewer p))) := by
      simp [tr7, observe,
        Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi, i0, i3, i7, i25, i28, i31, i35]
    have hacc7_w : Contract.dataBytes viewer true (observe e.cpu (tr7.map Prod.snd)) = [] := by
      simp [tr7, observe,
        Contract.dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3, i7, i25, i28, i31, i35]
    have hrsp7 : ∀ z ∈ observe e.cpu (tr7.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      simp only [tr7, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq,
        ← hs4_eq, ← hs5_eq, ← hs6_eq, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_keep .rsp (by decide)
      · rw [hs2_keep .rsp, hs1_keep .rsp (by decide)]
      · rw [hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
      · rw [hs4_keep .rsp (by decide), hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
      · rw [hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
      · rw [hs6_keep .rsp (by decide), hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp, hs2_keep .rsp, hs1_keep .rsp (by decide)]
    have href_eq : BitVec.ofNat 64 (newtonRun nVal.toNat nVal.toNat y0.toNat) =
        BitVec.ofNat 64 (ref (u64At m a.n)) := by
      rw [hy0_nat, newtonRun_eq_sqrt, hnVal_nat, ref_eq_sqrt _ (by rw [← hnVal_nat]; exact nVal.isLt)]
    refine ⟨f, tr7 ++ tr_loop, htr_full, hclos_full, live_loop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrax_loop, hret_loop⟩
    · simp only [List.map_append,pcs_loop,tr7,List.map_cons,List.map_nil,hrip0,BitVec.add_zero,hs1_rip,hs2_rip,hs3_rip,hs4_rip,hs5_rip,hs6_rip,pcs,ite_eq_right hmax,hy0_nat,hnVal_nat] <;> rfl
    · simp only [List.length_append, hlen_loop, hy0_nat, hnVal_nat, hmax, ↓reduceIte]
      change 7 + (5 + 10 * _) = _; omega
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · simp only [tr7, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact hcall_loop p h2
    · rw [hobs_split, dataBytes_append, hacc7_r, hdr_loop, List.append_nil]
    · rw [hobs_split, dataBytes_append, hacc7_w, hdw_loop]; rfl
    · intro z hz
      rw [hobs_split, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact hrsp7 z h1
      · exact hrsp_loop z h2
    · rw [hmem_loop, href_eq]

private theorem addresses_within {wr : Bool} {base : Nat} (hfit : Fits base 8) :
    ∀ p ∈ (DataAccess.mk wr (addr base) 8).addresses, Within base 8 p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  unfold Within addr
  have hb64 : base < 2 ^ 64 := by unfold Fits at hfit; omega
  have hlt : base + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  omega

theorem eval_squareroot (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f tr,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      f.ms = none ∧ tr.map Prod.fst = pcs e.base (u64At m a.n) ∧
      tr.length = (if u64At m a.n = 2 ^ 64 - 1 then 7 else 12 + 10 * newtonCount (u64At m a.n) (u64At m a.n) ((u64At m a.n + 1) / 2)) ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (DataAccess.mk false (addr a.n) 8).addresses.filter
          (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        (DataAccess.mk true (addr a.out) 8).addresses.filter
          (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
      (∀ z ∈ observe e.cpu (tr.map Prod.snd), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref (u64At m a.n))) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f := by
  exact evalIn e e (fun _ h => h) m a hent hfix hadm hbound

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, tr, hrun, hclos, _, _, hlen, hnocall, hdr, hdw, hrsp, hfmem, hfrax, hfret⟩ :=
    eval_squareroot e m a hent hfix hadm hbound
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclos, rfl⟩⟩, ?_⟩
  intro f' r hex'
  rcases hex' with ⟨tr', hrun', hclos', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclos hrun' hclos'
  rcases hent with ⟨hn8, hout8, hfit_n, hfit_out, hapart⟩
  have hlt64 := u64At_lt m a.n
  have hres_u64 : HoldsU64 f.mem.read a.out (ref (u64At m a.n)) := by
    refine ⟨ref_lt _ hlt64, ?_⟩
    rw [hfmem]
    change u64At (fun p => (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (ref (u64At m a.n))) 8).read p) a.out = _
    rw [u64At_writeN_same e.cpu.mem a.out _ hfit_out, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ref_lt _ hlt64)]
  have hsteps : tr.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound
    split
    · omega
    · have hc := newtonCount_le (u64At m a.n) (by omega)
      omega
  have hstack : Contract.stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ spec.stackBound .x86_64 m a := by
    apply stackUse_le_of_all
    intro z hz
    rw [hrsp z hz, BitVec.add_comm, BitVec.add_sub_cancel]
    simp [spec, stackBytes]
  refine ⟨?_, hfret⟩
  refine
    { result := ⟨hfrax, hres_u64⟩
      writes := fun p hp => by
        change p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)) at hp
        rw [hdw, List.mem_filter] at hp
        exact Or.inl (addresses_within hfit_out p hp.1)
      reads := fun p hp => by
        change p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)) at hp
        rw [hdr, List.mem_filter] at hp
        exact Or.inl (addresses_within hfit_n p hp.1)
      unchanged := fun p hnw _ _ => by
        change f.mem.read p = m p
        rw [hfmem]
        have hnot : ¬Within a.out 8 p := hnw
        change (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (ref (u64At m a.n))) 8).read p = m p
        rw [writeN_read_outside e.cpu.mem p 8 a.out _ hfit_out hnot]
        exact hadm.memory p
      rollback := fun hnz => absurd hfrax hnz
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ Contract.calls e (observe e.cpu (tr.map Prod.snd)) at hc
        rw [calls_eq_nil_of_no_call e _ (fun z hz => by
          obtain ⟨⟨_, _⟩, htr, hpe⟩ := List.mem_map.mp (observe_mem_snd hz)
          exact (congrArg (fun ins => isCall ins = false) hpe).mp (hnocall _ htr))] at hc
        simp at hc
      stack := hstack
      steps := hsteps
      effects := rfl }

def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e1 e2 m1 m2 a f1 f2 x y hent1 _ ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hsame hpub hex1 hex2
  rcases hex1 with ⟨tr1, hrun1, hclos1, rfl⟩
  rcases hex2 with ⟨tr2, hrun2, hclos2, rfl⟩
  obtain ⟨_, _, hw1, hc1, _, hp1, _⟩ := eval_squareroot e1 m1 a hent1 hfix1 hadm1 hb1
  obtain ⟨_, _, hw2, hc2, _, hp2, _⟩ := eval_squareroot e2 m2 a hent1 hfix2 hadm2 hb2
  obtain ⟨rfl,rfl⟩ := closes_unique hw1 hc1 hrun1 hclos1
  obtain ⟨rfl,rfl⟩ := closes_unique hw2 hc2 hrun2 hclos2
  have hn_eq : u64At m1 a.n = u64At m2 a.n := by
    have hbyte : ∀ k < 8, m1 (addr (a.n + k)) = m2 (addr (a.n + k)) := by
      intro k hk
      apply hpub
      · change Within a.n 8 (addr (a.n + k))
        unfold Within addr
        have hfit := hent1.2.2.1
        have hlt : a.n + k < 2 ^ 64 := by unfold Fits at hfit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      · simp [spec]
    have hrl : ∀ w k, k + w ≤ 8 → readLE m1 (a.n + k) w = readLE m2 (a.n + k) w := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hkw
        simp only [readLE, byteAt]
        rw [hbyte k (by omega)]
        have ih' := ih (k + 1) (by omega)
        rw [show a.n + (k + 1) = a.n + k + 1 by omega] at ih'
        rw [ih']
    simpa [u64At] using hrl 8 0 (by omega)
  rw [hp1,hp2,hn_eq,hsame.1]

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hsame hpub hex1 hex2
  rcases hex1 with ⟨tr1, hrun1, hclos1, rfl⟩
  rcases hex2 with ⟨tr2, hrun2, hclos2, rfl⟩
  obtain ⟨f1', tr1', hrun1', hclos1', _, _, hlen1, hnc1, hdr1, hdw1, _⟩ :=
    eval_squareroot e1 m1 a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', tr2', hrun2', hclos2', _, _, hlen2, hnc2, hdr2, hdw2, _⟩ :=
    eval_squareroot e2 m2 a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hclos1' hrun1 hclos1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hclos2' hrun2 hclos2

  have hn_eq : u64At m1 a.n = u64At m2 a.n := by
    have hbyte : ∀ k < 8, m1 (addr (a.n + k)) = m2 (addr (a.n + k)) := by
      intro k hk
      apply hpub
      · change Within a.n 8 (addr (a.n + k))
        unfold Within addr
        have hfit := hent1.2.2.1
        have hlt : a.n + k < 2 ^ 64 := by unfold Fits at hfit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      · simp [spec]
    have hrl : ∀ w k, k + w ≤ 8 → readLE m1 (a.n + k) w = readLE m2 (a.n + k) w := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hkw
        simp only [readLE, byteAt]
        rw [hbyte k (by omega)]
        have ih' := ih (k + 1) (by omega)
        rw [show a.n + (k + 1) = a.n + k + 1 by omega] at ih'
        rw [ih']
    simpa [u64At] using hrl 8 0 (by omega)
  have hfilt : ∀ (x1 x2 : Contract.Env),
      x1.base = x2.base → x1.textSize = x2.textSize → x1.bound = x2.bound →
      x1.cpu.regs.get .rsp = x2.cpu.regs.get .rsp →
      ∀ wr base,
        (DataAccess.mk wr (addr base) 8).addresses.filter
          (fun p => !(decide (Contract.stack x1 p)) && !(decide (Contract.code x1 p))) =
        (DataAccess.mk wr (addr base) 8).addresses.filter
          (fun p => !(decide (Contract.stack x2 p)) && !(decide (Contract.code x2 p))) := by
    intro x1 x2 hb ht hbd hrsp wr base
    congr 1; funext p
    have hs : Contract.stack x1 p ↔ Contract.stack x2 p := by
      unfold Contract.stack Contract.stackLow; rw [hbd, hrsp]
    have hc : Contract.code x1 p ↔ Contract.code x2 p := by
      unfold Contract.code; rw [hb, ht]
    have hdec : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → decide P = decide Q :=
      fun P Q _ _ h => by by_cases hp : P <;> simp [hp, h.mp, mt h.mpr]
    rw [hdec _ _ hs, hdec _ _ hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e1 false _ = dataBytes e2 false _
    rw [hdr1, hdr2]
    exact hfilt e1 e2 hsame.1 hsame.2.1 hsame.2.2.2.1 hsame.2.2.2.2.2.1 false a.n
  · change dataBytes e1 true _ = dataBytes e2 true _
    rw [hdw1, hdw2]
    exact hfilt e1 e2 hsame.1 hsame.2.1 hsame.2.2.2.1 hsame.2.2.2.2.2.1 true a.out
  · change Contract.calls e1 _ = Contract.calls e2 _
    rw [calls_eq_nil_of_no_call e1 _ (fun z hz => by
      obtain ⟨⟨_, _⟩, ht, he⟩ := List.mem_map.mp (observe_mem_snd hz)
      exact (congrArg (fun ins => isCall ins = false) he).mp (hnc1 _ ht))]
    rw [calls_eq_nil_of_no_call e2 _ (fun z hz => by
      obtain ⟨⟨_, _⟩, ht, he⟩ := List.mem_map.mp (observe_mem_snd hz)
      exact (congrArg (fun ins => isCall ins = false) he).mp (hnc2 _ ht))]
  · change tr1'.length = tr2'.length
    rw [hlen1, hlen2, hn_eq]

/-! ### Non-Vacuity Concrete Witness -/

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x10000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x40008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let cpu : Cpu :=
    { regs := (({} : Regs).set .rdi 0x20000#64).set .rsi 0x30000#64 |>.set .rsp rsp
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun _ => True
      executable := fun _ => True }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => "?"
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  refine ⟨e, mem.read, a,
    ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, Or.inl (by decide)⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := ⟨by decide, bytes0_mem_read_all⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argList, a] at hx; rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, cpu, a, argList, sysvArgRegs, Regs.get, Regs.set]
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        have hp' : (p - (0x40008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
          simpa [Contract.stack, Contract.stackLow, e, cpu, rsp] using hp
        refine ⟨?_, ?_, ?_⟩
        · unfold Contract.code
          change ¬(p - 0x10000#64).toNat < bytes0.size
          have hsz : bytes0.size = 71 := rfl
          rw [hsz]
          bv_omega
        · change ¬Within 0x20000 8 p; unfold Within; bv_omega
        · change ¬Within 0x30000 8 p; unfold Within; bv_omega
      dataApart := fun p hp hc => by
        change Within 0x30000 8 p at hp
        unfold Within at hp
        unfold Contract.code at hc
        change (p - 0x10000#64).toNat < bytes0.size at hc
        have hsz : bytes0.size = 71 := rfl
        rw [hsz] at hc
        bv_omega
      codePerm := fun _ _ => ⟨trivial, trivial⟩
      stackPerm := fun _ _ => ⟨trivial, trivial⟩
      readPerm := fun _ _ => trivial
      writePerm := fun _ _ => ⟨trivial, trivial⟩ }

end Lantern.Proofs.X86_64.lantern_integer_squareroot

namespace Lantern.X86_64.lantern_integer_squareroot

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IntegerSquareroot.Args :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IntegerSquareroot.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.stepBound

theorem equal : Lantern.Reference.IntegerSquareroot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.equal

theorem publicTrace : Lantern.Reference.IntegerSquareroot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IntegerSquareroot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.IntegerSquareroot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.IntegerSquareroot.spec.entry m a → Lantern.Reference.IntegerSquareroot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.IntegerSquareroot.spec.readable m a p → ¬Lantern.Reference.IntegerSquareroot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.lantern_integer_squareroot.controlExecution e f xs → Lantern.Proofs.X86_64.lantern_integer_squareroot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.lantern_integer_squareroot.controlTrace

end Lantern.X86_64.lantern_integer_squareroot
