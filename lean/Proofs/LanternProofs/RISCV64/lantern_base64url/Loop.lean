import LanternProofs.RISCV64.lantern_base64url.Steps

/-!
Symbolic execution, loop invariant, tail execution, and event-trace projection
for `lantern_base64url` on RV64GC.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_base64url

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Reference
open Lantern.Reference.Base64Url

def stepCount (n : Nat) : Nat :=
  2 + 34 * (n / 3) + (if n % 3 = 0 then 4 else if n % 3 = 1 then 21 else 30)

/-! ## One-line `cpuStep` & `mkEvent` reductions -/

private theorem cpuStep_auipc (s : CPU) (imm : BitVec 20) (rd : Reg) :
    cpuStep s (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) =
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64) := rfl

private theorem cpuStep_addi (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl

private theorem cpuStep_andi (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& imm.signExtend 64) := rfl

private theorem cpuStep_srli (s : CPU) (shamt : BitVec 6) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat) := rfl

private theorem cpuStep_add (s : CPU) (rs2 rs1 rd : Reg) :
    cpuStep s (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2) := rfl

private theorem cpuStep_or (s : CPU) (rs2 rs1 rd : Reg) :
    cpuStep s (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2) := rfl

private theorem cpuStep_bltu (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) =
      { s with pc := if s.reg rs1 < s.reg rs2 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_lbu (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1))) =
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs1 + imm.signExtend 64)).zeroExtend 64) := rfl

private theorem cpuStep_sb (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1))) =
      { s with pc := (cpuAdvance s 4).pc,
               mem := writeMem1 s.mem (s.reg rs1 + imm.signExtend 64) ((s.reg rs2).setWidth 8) } := rfl

private theorem cpuStep_c_li (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64) := rfl

private theorem cpuStep_c_addi (s : CPU) (imm : BitVec 6) (rsd : Reg) :
    cpuStep s (.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64) := rfl

private theorem cpuStep_c_slli (s : CPU) (shamt : BitVec 6) (rsd : Reg) :
    cpuStep s (.Make_instruction_C (.C_SLLI (shamt, .Regidx rsd))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd <<< shamt.toNat) := rfl

private theorem cpuStep_c_j (s : CPU) (imm : BitVec 11) :
    cpuStep s (.Make_instruction_C (.C_J imm)) =
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 } := rfl

private theorem cpuStep_c_beqz (s : CPU) (imm : BitVec 8) (rs : cregidx) :
    cpuStep s (.Make_instruction_C (.C_BEQZ (imm, rs))) =
      { s with pc := if s.reg (cregReg rs) = 0#64 then s.pc + (imm +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc } := rfl

private theorem cpuStep_c_jr (s : CPU) (rs1 : Reg) :
    cpuStep s (.Make_instruction_C (.C_JR (.Regidx rs1))) =
      { s with pc := s.reg rs1 } := rfl

private theorem mkEvent_lbu (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    mkEvent s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1))) =
      ⟨s.pc, s.reg 2#5, [⟨false, s.reg rs1 + imm.signExtend 64, 1⟩], none⟩ := rfl

private theorem mkEvent_sb (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    mkEvent s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1))) =
      ⟨s.pc, s.reg 2#5, [⟨true, s.reg rs1 + imm.signExtend 64, 1⟩], none⟩ := rfl


private theorem ExecWalk.step_eq {m m' mf : SailMachine} {s s' sf : CPU} {inst : instruction}
    {ev : Event} {evs : List Event}
    (hstep : stepScalar.run m = .ok (some inst) m')
    (hret : isRetInst inst = false)
    (hs : cpuStep s inst = s')
    (hagree : StateAgrees m' s')
    (hev : mkEvent s inst = ev)
    (hrest : ExecWalk m' s' mf sf evs) :
    ExecWalk m s mf sf (ev :: evs) := by
  subst hs; subst hev
  exact ExecWalk.step hstep hret hagree hrest

private theorem ExecWalk.last_eq {m m' : SailMachine} {s s' : CPU} {inst : instruction}
    {ev : Event}
    (hstep : stepScalar.run m = .ok (some inst) m')
    (hret : isRetInst inst = true)
    (hs : cpuStep s inst = s')
    (hagree : StateAgrees m' s')
    (hev : mkEvent s inst = ev) :
    ExecWalk m s m' s' [ev] := by
  subst hs; subst hev
  exact ExecWalk.last hstep hret hagree

private theorem encodedLen_add3 (n : Nat) :
    encodedLen (n + 3) = encodedLen n + 4 := by
  unfold encodedLen; omega

/-! ## Compact register-preservation & address arithmetic helpers -/

def PreservesGprs (s1 s2 : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 31#5 →
    s2.reg r = s1.reg r

private theorem preservesGprs_trans {s1 s2 s3 : CPU}
    (h12 : PreservesGprs s1 s2) (h23 : PreservesGprs s2 s3) : PreservesGprs s1 s3 :=
  fun r h5 h6 h7 h10 h11 h12' h31 =>
    (h23 r h5 h6 h7 h10 h11 h12' h31).trans (h12 r h5 h6 h7 h10 h11 h12' h31)

private theorem cpu_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem preservesGprs_pc {s : CPU} (p : Addr) :
    PreservesGprs s { s with pc := p } :=
  fun _ _ _ _ _ _ _ _ => rfl

private theorem preservesGprs_store {s : CPU} (a : Addr) (v : BitVec 8) (p : Addr) :
    PreservesGprs s { s with pc := p, mem := writeMem1 s.mem a v } :=
  fun _ _ _ _ _ _ _ _ => rfl

private theorem preservesGprs_put {s : CPU} {n : Nat} {d : Reg} {v : Addr}
    (hd : d = 5#5 ∨ d = 6#5 ∨ d = 7#5 ∨ d = 10#5 ∨ d = 11#5 ∨ d = 12#5 ∨ d = 31#5) :
    PreservesGprs s (cpuPut (cpuAdvance s n) d v) := by
  intro r h5 h6 h7 h10 h11 h12 h31
  rw [cpuPut_reg]
  have hrd : r ≠ d := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hrd, cpuAdvance, CPU.reg]

private theorem cpuPut_reg_same (s : CPU) (n : Nat) (d : Reg) (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut (cpuAdvance s n) d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) (n : Nat) (d r : Reg) (v : Addr) (hrd : r ≠ d) :
    (cpuPut (cpuAdvance s n) d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hrd, cpuAdvance, CPU.reg]

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv_addr_step (base : Addr) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv_ofNat_add]

private theorem bv_c_j_neg114 (base : Addr) :
    base + BitVec.ofNat 64 0x7a + ((-57#11 : BitVec 11) +++ 0#1).signExtend 64 =
      base + BitVec.ofNat 64 0x08 := by
  rw [BitVec.add_assoc]; congr 1

private theorem bv_c_addi_neg3 (rem : Nat) (hge : 3 ≤ rem) (hlt : rem < 2 ^ 64) :
    BitVec.ofNat 64 rem + (61#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 (rem - 3) := by
  have hneg : (61#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - 3) := by decide
  rw [hneg, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show rem + (2 ^ 64 - 3) = (rem - 3) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-! ## 24-bit packing & sextet extraction on 64-bit registers -/

private theorem nat_testBit_eq (x i : Nat) :
    x.testBit i = decide (x / 2 ^ i % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) <;> simp_all

private theorem div_pow2_add_mul (a b i : Nat) (hb : b < 2 ^ 8) :
    (a * 2 ^ 8 + b).testBit i = if i < 8 then b.testBit i else a.testBit (i - 8) := by
  rw [nat_testBit_eq, nat_testBit_eq, nat_testBit_eq]
  by_cases hi : i < 8
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ 8 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ∣ 2 ^ (8 - i) := by
      have : 2 ^ (8 - i) = 2 * 2 ^ (8 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [this]; exact Nat.dvd_mul_right _ _
    obtain ⟨k, hk⟩ := h2
    have hpow : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
    have hdiv : (a * 2 ^ 8 + b) / 2 ^ i = a * 2 ^ (8 - i) + b / 2 ^ i := by
      rw [hsplit, show a * (2 ^ i * 2 ^ (8 - i)) + b = 2 ^ i * (a * 2 ^ (8 - i)) + b by
          rw [← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc],
        Nat.mul_add_div hpow]
    rw [hdiv, hk, show a * (2 * k) + b / 2 ^ i = 2 * (a * k) + b / 2 ^ i by
        rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc],
      Nat.mul_add_mod_self_left]
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, ← Nat.div_div_eq_div_mul]
    have hdiv8 : (a * 2 ^ 8 + b) / 2 ^ 8 = a := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 8),
        Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hdiv8]

private theorem testBit_ge_of_lt {x i k : Nat} (hx : x < 2 ^ k) (hik : k ≤ i) :
    x.testBit i = false := by
  rw [nat_testBit_eq]
  have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hik
  have hzero : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hp)
  simp [hzero]

private theorem pack24_64_eq (b0 b1 b2 : BitVec 8) :
    ((b0.zeroExtend 64 <<< 16) ||| (b1.zeroExtend 64 <<< 8)) ||| b2.zeroExtend 64 =
      BitVec.ofNat 64 (b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat) := by
  have hb0 := b0.isLt
  have hb1 := b1.isLt
  have hb2 := b2.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hsum : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat =
      ((b0.toNat * 2 ^ 8 + b1.toNat) * 2 ^ 8 + b2.toNat) := by omega
  rw [hsum, div_pow2_add_mul _ _ i hb2]
  by_cases h1 : i < 8
  · have hlt16 : (i <b 16) = true := by simp; omega
    have hlt8 : (i <b 8) = true := by simp; omega
    rw [hlt16, hlt8]
    simp only [h1, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_or]
    rfl
  · have hlt8 : (i <b 8) = false := by simp; omega
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1), div_pow2_add_mul b0.toNat b1.toNat (i - 8) hb1]
    have hb2f : b2.getLsbD i = false := by
      change b2.toNat.testBit i = false
      exact testBit_ge_of_lt hb2 (by omega)
    by_cases h2 : i < 16
    · have hlt16 : (i <b 16) = true := by simp; omega
      have hsub : i - 8 < 8 := by omega
      have hsub64 : (i - 8 <b 64) = true := by simp; omega
      rw [hlt16, hlt8, hsub64, hb2f]
      simp only [hsub, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
      rfl
    · have hlt16 : (i <b 16) = false := by simp; omega
      have hnotsub : ¬(i - 8 < 8) := by omega
      have hb1f : b1.getLsbD (i - 8) = false := by
        change b1.toNat.testBit (i - 8) = false
        exact testBit_ge_of_lt hb1 (by omega)
      have hsub16 : i - 8 - 8 = i - 16 := by omega
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnotsub), hsub16, hlt16, hlt8, hb1f, hb2f]
      have hsub64 : (i - 16 <b 64) = true := by simp; omega
      rw [hsub64]
      simp only [Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
      by_cases h3 : i < 24
      · rfl
      · have hb0f : b0.getLsbD (i - 16) = false := by
          change b0.toNat.testBit (i - 16) = false
          exact testBit_ge_of_lt hb0 (by omega)
        rw [hb0f]
        exact (testBit_ge_of_lt hb0 (by omega)).symm

private theorem pack16_64_eq (b0 b1 : BitVec 8) :
    (b0.zeroExtend 64 <<< 16) ||| (b1.zeroExtend 64 <<< 8) =
      BitVec.ofNat 64 (b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8) := by
  have h := pack24_64_eq b0 b1 0#8
  simpa using h

private theorem pack8_64_eq (b0 : BitVec 8) :
    b0.zeroExtend 64 <<< 16 = BitVec.ofNat 64 (b0.toNat * 2 ^ 16) := by
  have h := pack24_64_eq b0 0#8 0#8
  simpa using h

private theorem bv_ushiftRight_lt (w : Nat) (hw : w < 2 ^ 64) (sh : Nat) :
    BitVec.ofNat 64 w >>> sh = BitVec.ofNat 64 (w / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self w (2 ^ sh)) hw)]

private theorem bv_and_63 (n : Nat) :
    BitVec.ofNat 64 n &&& 63#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have h63 : (63 : Nat).testBit i = decide (i < 6) := by
    by_cases hlt : i < 6
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [hlt, decide_false]
      exact testBit_ge_of_lt (by decide : 63 < 2 ^ 6) (by omega)
  rw [h63]
  by_cases hlt : i < 6
  · simp only [hlt, decide_true, Bool.and_true, nat_testBit_eq]
    have hsplit : 2 ^ 6 = 2 ^ i * 2 ^ (6 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ∣ 2 ^ (6 - i) := by
      have : 2 ^ (6 - i) = 2 * 2 ^ (6 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [this]; exact Nat.dvd_mul_right _ _
    obtain ⟨k, hk⟩ := h2
    have hpow : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
    have hdecomp : n = 2 ^ i * (2 * k * (n / (2 ^ i * (2 * k)))) + n % (2 ^ i * (2 * k)) := by
      have h := Nat.div_add_mod n (2 ^ i * (2 * k))
      rw [Nat.mul_assoc (2 ^ i)] at h
      exact h.symm
    have hrhs : n / 2 ^ i % 2 = (n % (2 ^ i * (2 * k))) / 2 ^ i % 2 := by
      rw [show n / 2 ^ i % 2 = (2 ^ i * (2 * k * (n / (2 ^ i * (2 * k)))) + n % (2 ^ i * (2 * k))) / 2 ^ i % 2 by
          rw [← hdecomp],
        Nat.mul_add_div hpow,
        show 2 * k * (n / (2 ^ i * (2 * k))) = 2 * (k * (n / (2 ^ i * (2 * k)))) by rw [Nat.mul_assoc],
        Nat.mul_add_mod_self_left]
    have hdivmod : (n % 64) / 2 ^ i % 2 = n / 2 ^ i % 2 := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, hsplit, hk, hrhs]
    rw [hdivmod]
  · simp only [hlt, decide_false, Bool.and_false]
    exact (testBit_ge_of_lt (k := 6) (Nat.lt_of_lt_of_eq (Nat.mod_lt n (by decide : 0 < 64)) (by decide)) (by omega)).symm

private theorem sextet0_64 {n3 : Nat} (hn : n3 < 2 ^ 24) :
    BitVec.ofNat 64 n3 >>> 18 = BitVec.ofNat 64 (n3 / 2 ^ 18) ∧ n3 / 2 ^ 18 < 64 :=
  ⟨bv_ushiftRight_lt n3 (by omega) 18, by omega⟩

private theorem sextet1_64 {n3 : Nat} (hn : n3 < 2 ^ 24) :
    (BitVec.ofNat 64 n3 >>> 12) &&& 63#64 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) ∧
      n3 / 2 ^ 12 % 64 < 64 :=
  ⟨by rw [bv_ushiftRight_lt n3 (by omega) 12, bv_and_63], Nat.mod_lt _ (by decide)⟩

private theorem sextet2_64 {n3 : Nat} (hn : n3 < 2 ^ 24) :
    (BitVec.ofNat 64 n3 >>> 6) &&& 63#64 = BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) ∧
      n3 / 2 ^ 6 % 64 < 64 :=
  ⟨by rw [bv_ushiftRight_lt n3 (by omega) 6, bv_and_63], Nat.mod_lt _ (by decide)⟩

private theorem sextet3_64 (n3 : Nat) :
    BitVec.ofNat 64 n3 &&& 63#64 = BitVec.ofNat 64 (n3 % 64) ∧ n3 % 64 < 64 :=
  ⟨bv_and_63 n3, Nat.mod_lt _ (by decide)⟩

/-! ## `writeMemBytes` and `bvEncodeRange` -/

def writeMemBytes (m : Lantern.Reference.Memory) (dst : Addr) :
    List (BitVec 8) → Lantern.Reference.Memory
  | [] => m
  | b :: bs => writeMemBytes (writeMem1 m dst b) (dst + 1#64) bs

theorem writeMemBytes_snoc (m : Lantern.Reference.Memory) (dst : Addr)
    (bs : List (BitVec 8)) (b : BitVec 8) :
    writeMemBytes m dst (bs ++ [b]) =
      writeMem1 (writeMemBytes m dst bs) (dst + BitVec.ofNat 64 bs.length) b := by
  induction bs generalizing m dst with
  | nil => simp [writeMemBytes]
  | cons x xs ih =>
    simp only [List.cons_append, writeMemBytes, ih, List.length_cons, BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.add_comm]

theorem writeMemBytes_read_ne (m : Lantern.Reference.Memory) (dst a : Addr) (bs : List (BitVec 8))
    (hout : ∀ j < bs.length, dst + BitVec.ofNat 64 j ≠ a) :
    writeMemBytes m dst bs a = m a := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeMemBytes]
    have h0 : dst ≠ a := by
      have := hout 0 (by simp)
      simpa using this
    rw [ih (writeMem1 m dst b) (dst + 1#64) (fun j hj => by
      have := hout (j + 1) (by simp only [List.length_cons]; omega)
      rwa [show dst + 1#64 + BitVec.ofNat 64 j = dst + BitVec.ofNat 64 (j + 1) by
        rw [BitVec.add_assoc, bv_ofNat_add, Nat.add_comm]])]
    simp [writeMem1, h0.symm]

theorem writeMemBytes_read_eq (m : Lantern.Reference.Memory) (dst : Addr) (bs : List (BitVec 8))
    (hfit : dst.toNat + bs.length ≤ 2 ^ 64) (j : Nat) (hj : j < bs.length) :
    writeMemBytes m dst bs (dst + BitVec.ofNat 64 j) = bs[j]'hj := by
  induction bs generalizing m dst j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      simp only [writeMemBytes, BitVec.add_zero, List.getElem_cons_zero]
      rw [writeMemBytes_read_ne _ _ _ _ (fun k hk heq => by
        have hklt : k + 1 ≤ rest.length := by omega
        have hlen : dst.toNat + (1 + k) < 2 ^ 64 := by simp only [List.length_cons] at hfit; omega
        have h1 : dst.toNat + 1 < 2 ^ 64 := by omega
        have hne : (dst + 1#64 + BitVec.ofNat 64 k).toNat = dst.toNat + 1 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt h1,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]
        have := congrArg BitVec.toNat heq
        rw [hne] at this
        omega)]
      simp [writeMem1]
    | succ j' =>
      simp only [writeMemBytes, List.getElem_cons_succ]
      have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
      have hfit' : (dst + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hfit
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have haddr : dst + BitVec.ofNat 64 (j' + 1) = dst + 1#64 + BitVec.ofNat 64 j' := by
        rw [BitVec.add_assoc, bv_ofNat_add, Nat.add_comm]
      rw [haddr]
      exact ih (writeMem1 m dst b) (dst + 1#64) hfit' j' hj'

def bvEncodeRange (m : Lantern.Reference.Memory) (src len : Nat) : List (BitVec 8) :=
  (encodeRange m src len).map UInt8.toBitVec

theorem bvEncodeRange_length (m : Lantern.Reference.Memory) (src len : Nat) :
    (bvEncodeRange m src len).length = encodedLen len := by
  simp [bvEncodeRange, encodeRange_length]

theorem bvEncodeRange_eq_at (m : Lantern.Reference.Memory) (src len : Nat)
    (j : Nat) (hj : j < encodedLen len) :
    (bvEncodeRange m src len)[j]'(by rw [bvEncodeRange_length]; exact hj) =
      ((encodeRange m src len)[j]'(by rw [encodeRange_length]; exact hj)).toBitVec := by
  simp [bvEncodeRange]

private theorem byteAt_toNat_eq (m : Lantern.Reference.Memory) (p : Nat) :
    (byteAt m p).toNat = (m (BitVec.ofNat 64 p)).toNat := rfl

private theorem bvEncodeRange_add3 (m : Lantern.Reference.Memory) (src n : Nat) :
    let b0 := (m (BitVec.ofNat 64 src)).toNat
    let b1 := (m (BitVec.ofNat 64 (src + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (src + 2))).toNat
    let w := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    bvEncodeRange m src (n + 3) =
      [(sextetByte (w / 2 ^ 18)).toBitVec,
       (sextetByte (w / 2 ^ 12 % 64)).toBitVec,
       (sextetByte (w / 2 ^ 6 % 64)).toBitVec,
       (sextetByte (w % 64)).toBitVec] ++ bvEncodeRange m (src + 3) n := by
  intro b0 b1 b2 w
  unfold bvEncodeRange
  rw [encodeRange_add3]
  simp only [byteAt_toNat_eq, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem bvEncodeRange_one (m : Lantern.Reference.Memory) (src : Nat) :
    let w := (m (BitVec.ofNat 64 src)).toNat * 2 ^ 16
    bvEncodeRange m src 1 =
      [(sextetByte (w / 2 ^ 18)).toBitVec, (sextetByte (w / 2 ^ 12 % 64)).toBitVec] := by
  unfold bvEncodeRange
  rw [encodeRange_one]
  simp [byteAt_toNat_eq]

private theorem bvEncodeRange_two (m : Lantern.Reference.Memory) (src : Nat) :
    let w := (m (BitVec.ofNat 64 src)).toNat * 2 ^ 16 + (m (BitVec.ofNat 64 (src + 1))).toNat * 2 ^ 8
    bvEncodeRange m src 2 =
      [(sextetByte (w / 2 ^ 18)).toBitVec,
       (sextetByte (w / 2 ^ 12 % 64)).toBitVec,
       (sextetByte (w / 2 ^ 6 % 64)).toBitVec] := by
  unfold bvEncodeRange
  rw [encodeRange_two]
  simp [byteAt_toNat_eq]

private theorem bvEncodeRange_zero (m : Lantern.Reference.Memory) (src : Nat) :
    bvEncodeRange m src 0 = [] := by
  unfold bvEncodeRange
  rw [encodeRange_zero]
  rfl

/-! ## Canonical event trace matching `mkEvent` -/

def evNoAccess (pc sp : Addr) : Contract.Event := ⟨pc, sp, [], none⟩
def evLoad (pc sp ea : Addr) : Contract.Event := ⟨pc, sp, [⟨false, ea, 1⟩], none⟩
def evStore (pc sp ea : Addr) : Contract.Event := ⟨pc, sp, [⟨true, ea, 1⟩], none⟩

def bodyEvents (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) : List Contract.Event :=
  let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
  let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
  let b2 := (m (BitVec.ofNat 64 (bytes + off + 2))).toNat
  let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
  let a0 := BitVec.ofNat 64 (bytes + off)
  let a2 := BitVec.ofNat 64 (out + wOff)
  let t6 := base + 224#64
  [ evNoAccess (base + 0x08#64) sp,
    evNoAccess (base + 0x0a#64) sp,
    evLoad (base + 0x0e#64) sp a0,
    evNoAccess (base + 0x12#64) sp,
    evLoad (base + 0x14#64) sp (a0 + 1#64),
    evNoAccess (base + 0x18#64) sp,
    evNoAccess (base + 0x1a#64) sp,
    evLoad (base + 0x1e#64) sp (a0 + 2#64),
    evNoAccess (base + 0x22#64) sp,
    evNoAccess (base + 0x26#64) sp,
    evNoAccess (base + 0x28#64) sp,
    evNoAccess (base + 0x2a#64) sp,
    evNoAccess (base + 0x2e#64) sp,
    evLoad (base + 0x32#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
    evStore (base + 0x36#64) sp a2,
    evNoAccess (base + 0x3a#64) sp,
    evNoAccess (base + 0x3c#64) sp,
    evNoAccess (base + 0x40#64) sp,
    evNoAccess (base + 0x44#64) sp,
    evLoad (base + 0x48#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
    evStore (base + 0x4c#64) sp (a2 + 1#64),
    evNoAccess (base + 0x50#64) sp,
    evNoAccess (base + 0x52#64) sp,
    evNoAccess (base + 0x56#64) sp,
    evNoAccess (base + 0x5a#64) sp,
    evLoad (base + 0x5e#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)),
    evStore (base + 0x62#64) sp (a2 + 2#64),
    evNoAccess (base + 0x66#64) sp,
    evNoAccess (base + 0x68#64) sp,
    evNoAccess (base + 0x6c#64) sp,
    evLoad (base + 0x70#64) sp (t6 + BitVec.ofNat 64 (n3 % 64)),
    evStore (base + 0x74#64) sp (a2 + 3#64),
    evNoAccess (base + 0x78#64) sp,
    evNoAccess (base + 0x7a#64) sp ]

def tailEvents (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off rem out wOff : Nat) : List Contract.Event :=
  let a0 := BitVec.ofNat 64 (bytes + off)
  let a2 := BitVec.ofNat 64 (out + wOff)
  let t6 := base + 224#64
  if rem = 0 then
    [ evNoAccess (base + 0x08#64) sp,
      evNoAccess (base + 0x0a#64) sp,
      evNoAccess (base + 0x7c#64) sp,
      evNoAccess (base + 0xd8#64) sp ]
  else if rem = 1 then
    let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let n3 := b0 * 2 ^ 16
    [ evNoAccess (base + 0x08#64) sp,
      evNoAccess (base + 0x0a#64) sp,
      evNoAccess (base + 0x7c#64) sp,
      evLoad (base + 0x7e#64) sp a0,
      evNoAccess (base + 0x82#64) sp,
      evNoAccess (base + 0x84#64) sp,
      evNoAccess (base + 0x86#64) sp,
      evNoAccess (base + 0x94#64) sp,
      evNoAccess (base + 0x98#64) sp,
      evLoad (base + 0x9c#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
      evStore (base + 0xa0#64) sp a2,
      evNoAccess (base + 0xa4#64) sp,
      evNoAccess (base + 0xa6#64) sp,
      evNoAccess (base + 0xaa#64) sp,
      evNoAccess (base + 0xae#64) sp,
      evLoad (base + 0xb2#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
      evStore (base + 0xb6#64) sp (a2 + 1#64),
      evNoAccess (base + 0xba#64) sp,
      evNoAccess (base + 0xbc#64) sp,
      evNoAccess (base + 0xbe#64) sp,
      evNoAccess (base + 0xd8#64) sp ]
  else
    let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8
    [ evNoAccess (base + 0x08#64) sp,
      evNoAccess (base + 0x0a#64) sp,
      evNoAccess (base + 0x7c#64) sp,
      evLoad (base + 0x7e#64) sp a0,
      evNoAccess (base + 0x82#64) sp,
      evNoAccess (base + 0x84#64) sp,
      evNoAccess (base + 0x86#64) sp,
      evLoad (base + 0x8a#64) sp (a0 + 1#64),
      evNoAccess (base + 0x8e#64) sp,
      evNoAccess (base + 0x90#64) sp,
      evNoAccess (base + 0x94#64) sp,
      evNoAccess (base + 0x98#64) sp,
      evLoad (base + 0x9c#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
      evStore (base + 0xa0#64) sp a2,
      evNoAccess (base + 0xa4#64) sp,
      evNoAccess (base + 0xa6#64) sp,
      evNoAccess (base + 0xaa#64) sp,
      evNoAccess (base + 0xae#64) sp,
      evLoad (base + 0xb2#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
      evStore (base + 0xb6#64) sp (a2 + 1#64),
      evNoAccess (base + 0xba#64) sp,
      evNoAccess (base + 0xbc#64) sp,
      evNoAccess (base + 0xbe#64) sp,
      evNoAccess (base + 0xc2#64) sp,
      evNoAccess (base + 0xc6#64) sp,
      evNoAccess (base + 0xca#64) sp,
      evLoad (base + 0xce#64) sp (t6 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)),
      evStore (base + 0xd2#64) sp (a2 + 2#64),
      evNoAccess (base + 0xd6#64) sp,
      evNoAccess (base + 0xd8#64) sp ]

def loopEvents (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes n out : Nat) : Nat → Nat → Nat → List Contract.Event
  | 0, off, wOff => tailEvents base sp m bytes off (n - off) out wOff
  | q' + 1, off, wOff =>
      bodyEvents base sp m bytes off out wOff ++
        loopEvents base sp m bytes n out q' (off + 3) (wOff + 4)

def fullEvents (base sp : Addr) (m : Lantern.Reference.Memory) (a : Args) : List Contract.Event :=
  [evNoAccess base sp, evNoAccess (base + 0x04#64) sp] ++
    loopEvents base sp m a.bytes a.n a.out (a.n / 3) 0 0

/-! ## Execution preconditions & memory safety helpers -/

structure RunEnv (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  hfix : fixEnv e
  hadm : Contract.Admissible (argsList a) 0 (Base64Url.spec.readable m a)
           (Base64Url.spec.writable m a) e m
  hentry : Base64Url.spec.entry m a

private theorem runEnv_n_lt {e m a} (h : RunEnv e m a) : a.n < 2 ^ 64 :=
  h.hentry.2.1

private theorem runEnv_fits_bytes {e m a} (h : RunEnv e m a) : a.bytes + a.n ≤ 2 ^ 64 :=
  h.hentry.2.2.2.1

private theorem runEnv_fits_out {e m a} (h : RunEnv e m a) : a.out + encodedLen a.n ≤ 2 ^ 64 :=
  h.hentry.2.2.2.2.1

private theorem runEnv_base2 {e m a} (h : RunEnv e m a) : e.base.toNat % 2 = 0 :=
  h.hfix.2.2.1

private theorem runEnv_board {e m a} (h : RunEnv e m a) : ScalarBoard e.sail := by
  have hb := h.hadm.board; rwa [h.hfix.2.2.2.1] at hb

private theorem runEnv_view {e m a} (h : RunEnv e m a) : StateAgrees e.sail e.cpu := by
  have hv := h.hadm.view; rwa [h.hfix.2.2.2.2.1] at hv

private theorem runEnv_placed {e m a} (h : RunEnv e m a) : RAMWindow e.base textSize := by
  have hp := h.hadm.placed; rwa [h.hfix.2.2.2.2.2.1] at hp

private theorem runEnv_loaded {e m a} (h : RunEnv e m a) : CodeLoaded e.base e.cpu.mem := by
  have hl := h.hadm.imageRead; rwa [h.hfix.2.2.2.2.2.2.1] at hl

private theorem runEnv_codeLoaded {e m a} (h : RunEnv e m a) (bs : List (BitVec 8))
    (hbs : bs.length ≤ encodedLen a.n) :
    CodeLoaded e.base (writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) bs) := by
  have hfit_o := runEnv_fits_out h
  have hplaced := runEnv_placed h
  have hload := runEnv_loaded h
  have htext : e.textBytes = textSize := h.hfix.2.1
  suffices hgen : ∀ (bs' : List (BitVec 8)) (mem0 : Lantern.Reference.Memory) (k0 : Nat),
      CodeLoaded e.base mem0 → k0 + bs'.length ≤ encodedLen a.n →
      CodeLoaded e.base (writeMemBytes mem0 (BitVec.ofNat 64 (a.out + k0)) bs') by
    simpa using hgen bs e.cpu.mem 0 hload (by omega)
  intro bs' mem0 k0 hload0 hk0
  induction bs' generalizing mem0 k0 with
  | nil => exact hload0
  | cons b rest ih =>
    simp only [writeMemBytes]
    have hk0_lt : k0 < encodedLen a.n := by simp only [List.length_cons] at hk0; omega
    have hout_addr : ¬Within e.base.toNat textSize (BitVec.ofNat 64 (a.out + k0)) := by
      have hap := h.hadm.dataApart (BitVec.ofNat 64 (a.out + k0)) (by
        dsimp only [Base64Url.spec, Within]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
      simpa [Contract.image, htext] using hap
    have hload1 := CodeLoaded.writeMem1_outside hload0 hplaced _ b hout_addr
    have hstep : BitVec.ofNat 64 (a.out + k0) + 1#64 = BitVec.ofNat 64 (a.out + (k0 + 1)) := by
      rw [bv_ofNat_add]; congr 1
    rw [hstep]
    exact ih (writeMem1 mem0 (BitVec.ofNat 64 (a.out + k0)) b) (k0 + 1) hload1
      (by simp only [List.length_cons] at hk0; omega)

private theorem runEnv_read_src {e m a} (h : RunEnv e m a) (bs : List (BitVec 8))
    (hbs : bs.length ≤ encodedLen a.n) (idx : Nat) (hidx : idx < a.n) :
    writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) bs (BitVec.ofNat 64 (a.bytes + idx)) =
      m (BitVec.ofNat 64 (a.bytes + idx)) ∧
    RAMWindow (BitVec.ofNat 64 (a.bytes + idx)) 1 := by
  have hfit_b := runEnv_fits_bytes h
  have hfit_o := runEnv_fits_out h
  have hapart := h.hentry.2.2.2.2.2
  unfold Apart at hapart
  have hout : ∀ j < bs.length,
      BitVec.ofNat 64 a.out + BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (a.bytes + idx) := by
    intro j hj heq
    have hn := congrArg BitVec.toNat heq
    rw [bv_ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    have hlo : ¬Within a.out (encodedLen a.n) (BitVec.ofNat 64 (a.bytes + idx)) := by
      intro hw
      have hwb : Within a.bytes a.n (BitVec.ofNat 64 (a.bytes + idx)) := by
        rw [Within, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      unfold Within at hw hwb
      omega
    apply hlo
    rw [Within, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_⟩
  · rw [writeMemBytes_read_ne _ _ _ _ hout, h.hadm.memory]
  · have hcr := h.hadm.readPerm (BitVec.ofNat 64 (a.bytes + idx)) (by
      dsimp only [Base64Url.spec, Within]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
    rw [h.hfix.2.2.2.2.2.2.2.1] at hcr
    exact of_decide_eq_true hcr

private theorem runEnv_win_out {e m a} (h : RunEnv e m a) (j : Nat) (hj : j < encodedLen a.n) :
    RAMWindow (BitVec.ofNat 64 (a.out + j)) 1 := by
  have hfit_o := runEnv_fits_out h
  have hcw := (h.hadm.writePerm (BitVec.ofNat 64 (a.out + j)) (by
    dsimp only [Base64Url.spec, Within]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)).2
  rw [h.hfix.2.2.2.2.2.2.2.2.1] at hcw
  exact of_decide_eq_true hcw

private theorem read_alpha_at {e m a} (h : RunEnv e m a) (mem : Lantern.Reference.Memory)
    (hload : CodeLoaded e.base mem) {idx : Nat} (hidx : idx < 64) :
    mem (e.base + 224#64 + BitVec.ofNat 64 idx) = (sextetByte idx).toBitVec ∧
    RAMWindow (e.base + 224#64 + BitVec.ofNat 64 idx) 1 := by
  have hplaced := runEnv_placed h
  have haddr : e.base + 224#64 + BitVec.ofNat 64 idx = e.base + BitVec.ofNat 64 (rodataOff + idx) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; rfl
  rw [haddr]
  refine ⟨?_, hplaced.offset (k := rodataOff + idx) (size := 1) (by
    unfold rodataOff textSize; omega)⟩
  rw [hload (rodataOff + idx) (by unfold rodataOff textSize; omega),
      imageCodeBytes_rodata idx hidx, ← sextetByte_eq_alphabet ⟨idx, hidx⟩]

/-! ## Block execution lemmas -/

theorem exec_prologue {e m a} (h : RunEnv e m a) :
    ∃ m2 s2,
      ScalarBoard m2 ∧ StateAgrees m2 s2 ∧ CodeLoaded e.base s2.mem ∧
      s2.pc = e.base + 0x08#64 ∧
      s2.mem = e.cpu.mem ∧
      s2.reg 10#5 = BitVec.ofNat 64 a.bytes ∧
      s2.reg 11#5 = BitVec.ofNat 64 a.n ∧
      s2.reg 12#5 = BitVec.ofNat 64 a.out ∧
      s2.reg 31#5 = e.base + 224#64 ∧
      PreservesGprs e.cpu s2 ∧
      ∀ mf sf evs, ExecWalk m2 s2 mf sf evs →
        ExecWalk e.sail e.cpu mf sf
          ([evNoAccess e.base (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x04#64) (e.cpu.reg 2#5)] ++ evs) := by
  have hboard0 := runEnv_board h
  have hagree0 := runEnv_view h
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 := runEnv_loaded h
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [h.hadm.pc, h.hfix.1]
  have ha0 : e.cpu.reg 10#5 = BitVec.ofNat 64 a.bytes := by
    simpa [argsList] using h.hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = BitVec.ofNat 64 a.n := by
    simpa [argsList] using h.hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = BitVec.ofNat 64 a.out := by
    simpa [argsList] using h.hadm.argRegs 2 (by simp [argsList])
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_auipc hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x00000f97 e.sail hboard0.privilege hboard0.security)
  rw [cpuStep_auipc] at hagree1
  let s1 := cpuPut (cpuAdvance e.cpu 4) 31#5 (e.cpu.pc + (0#20 ++ 0#12).signExtend 64)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x04 := by simp [s1, cpuPut, cpuAdvance, hpc0]
  have hs1_mem : s1.mem = e.cpu.mem := by simp [s1]
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_t6 : s1.reg 31#5 = e.base := by
    dsimp only [s1]; rw [cpuPut_reg_same _ 4 31#5 _ (by decide), hpc0]; simp
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_addi hboard1 hagree1 hplaced hbase2 hs1_load hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0e0f8f93 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_addi] at hagree2
  let s2 := cpuPut (cpuAdvance s1 4) 31#5 (s1.reg 31#5 + (224#12 : BitVec 12).signExtend 64)
  have hp1 : PreservesGprs e.cpu s1 := preservesGprs_put (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hp2 : PreservesGprs s1 s2 := preservesGprs_put (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hs2_pc : s2.pc = e.base + 0x08#64 := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = e.cpu.mem := by simp [s2, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 a.bytes := by
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 4 31#5 10#5 _ (by decide), cpuPut_reg_ne _ 4 31#5 10#5 _ (by decide), ha0]
  have hs2_a1 : s2.reg 11#5 = BitVec.ofNat 64 a.n := by
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 4 31#5 11#5 _ (by decide), cpuPut_reg_ne _ 4 31#5 11#5 _ (by decide), ha1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 a.out := by
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 4 31#5 12#5 _ (by decide), cpuPut_reg_ne _ 4 31#5 12#5 _ (by decide), ha2]
  have hs2_t6 : s2.reg 31#5 = e.base + 224#64 := by
    dsimp only [s2]; rw [cpuPut_reg_same _ 4 31#5 _ (by decide), hs1_t6]; rfl
  refine ⟨m2, s2, hboard2, hagree2, by rw [hs2_mem]; exact hload0, hs2_pc, hs2_mem,
    hs2_a0, hs2_a1, hs2_a2, hs2_t6, preservesGprs_trans hp1 hp2, ?_⟩
  intro mf sf evs hrest
  have hev0 : mkEvent e.cpu (.Make_instruction_U (.UTYPE (0#20, .Regidx 31#5, .AUIPC))) =
      evNoAccess e.base (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hpc0]
  have hev1 : mkEvent s1 (.Make_instruction_I (.ITYPE (224#12, .Regidx 31#5, .Regidx 31#5, .ADDI))) =
      evNoAccess (e.base + 0x04#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs1_pc,
      hp1 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
    (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1 hrest)

private theorem exec_loop_check {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {rem : Nat} (hrem_lt : rem < 2 ^ 64)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0) (hload0 : CodeLoaded e.base s0.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 0x08)
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 rem)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    ∃ m2 s2,
      ScalarBoard m2 ∧ StateAgrees m2 s2 ∧ CodeLoaded e.base s2.mem ∧
      s2.pc = (if rem < 3 then e.base + 0x7c#64 else e.base + 0x0e#64) ∧
      s2.mem = s0.mem ∧
      (∀ r, r ≠ 6#5 → s2.reg r = s0.reg r) ∧
      PreservesGprs s0 s2 ∧
      ∀ mf sf evs, ExecWalk m2 s2 mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x08#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x0a#64) (e.cpu.reg 2#5)] ++ evs) := by
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_c_li hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x430d m0 hboard0.misa)
  rw [cpuStep_c_li] at hagree1
  let s1 := cpuPut (cpuAdvance s0 2) 6#5 ((3#6 : BitVec 6).signExtend 64)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x0a := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_t1 : s1.reg 6#5 = 3#64 := by dsimp only [s1]; rw [cpuPut_reg_same _ 2 6#5 _ (by decide)]; rfl
  have hs1_a1 : s1.reg 11#5 = BitVec.ofNat 64 rem := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 2 6#5 11#5 _ (by decide), ha1]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 2 6#5 2#5 _ (by decide), hsp]
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_bltu hboard1 hagree1 hplaced hbase2 hs1_load hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) (by decide) (dec_0x0665e963 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_bltu] at hagree2
  let s2 : CPU := { s1 with pc := if s1.reg 11#5 < s1.reg 6#5 then s1.pc + (114#13 : BitVec 13).signExtend 64 else (cpuAdvance s1 4).pc }
  have hlt_iff : (s1.reg 11#5 < s1.reg 6#5) ↔ rem < 3 := by
    rw [hs1_a1, hs1_t1, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64)]
  have hs2_pc : s2.pc = (if rem < 3 then e.base + 0x7c#64 else e.base + 0x0e#64) := by
    dsimp only [s2, cpuAdvance]
    rw [hs1_pc]
    by_cases hlt : rem < 3
    · have hlt' : s1.reg 11#5 < s1.reg 6#5 := hlt_iff.mpr hlt
      simp only [hlt, ↓reduceIte, hlt', BitVec.add_assoc]; congr 1
    · have hlt' : ¬(s1.reg 11#5 < s1.reg 6#5) := mt hlt_iff.mp hlt
      simp only [hlt, ↓reduceIte, hlt', bv_addr_step]
  have hp1 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp2 : PreservesGprs s1 s2 := preservesGprs_pc _
  refine ⟨m2, s2, hboard2, hagree2, by dsimp [s2]; rw [hs1_mem]; exact hload0, hs2_pc, hs1_mem, ?_,
    preservesGprs_trans hp1 hp2, ?_⟩
  · intro r hr6
    change s1.reg r = s0.reg r
    dsimp only [s1]; exact cpuPut_reg_ne _ 2 6#5 r _ hr6
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_C (.C_LI (3#6, .Regidx 6#5))) =
        evNoAccess (e.base + 0x08#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev1 : mkEvent s1 (.Make_instruction_B (.BTYPE (114#13, .Regidx 6#5, .Regidx 11#5, .BLTU))) =
        evNoAccess (e.base + 0x0a#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs1_pc, hs1_sp]
    exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1 hrest)

/-! ## Generic 4-step sextet emitter (`add t2, t6, t1; lbu t2, 0(t2); sb t2, 0(a2); c.addi a2, 1`) -/

private theorem emit_sextet {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {written : List (BitVec 8)}
    {offAdd offLbu offSb offAddi offNext sextetIdx : Nat}
    (hoffLbu : offAdd + 4 = offLbu) (hoffSb : offLbu + 4 = offSb)
    (hoffAddi : offSb + 4 = offAddi) (hoffNext : offAddi + 2 = offNext)
    (hfitAdd : offAdd + 4 ≤ codeSize) (hfitLbu : offLbu + 4 ≤ codeSize)
    (hfitSb : offSb + 4 ≤ codeSize) (hfitAddi : offAddi + 2 ≤ codeSize)
    (heven : offAdd % 2 = 0)
    (hwAdd : expectedWordAt offAdd = 0x006f83b3#32)
    (hrvcAdd : isRVC (expectedHalfAt offAdd) = false)
    (hwLbu : expectedWordAt offLbu = 0x0003c383#32)
    (hrvcLbu : isRVC (expectedHalfAt offLbu) = false)
    (hwSb : expectedWordAt offSb = 0x00760023#32)
    (hrvcSb : isRVC (expectedHalfAt offSb) = false)
    (hwAddi : expectedHalfAt offAddi = 0x0605#16)
    (hrvcAddi : isRVC (expectedHalfAt offAddi) = true)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 offAdd)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (hwlen : written.length < encodedLen a.n)
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (ht1 : s0.reg 6#5 = BitVec.ofNat 64 sextetIdx) (hsex : sextetIdx < 64)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + written.length))
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    ∃ m4 s4,
      ScalarBoard m4 ∧ StateAgrees m4 s4 ∧
      s4.pc = e.base + BitVec.ofNat 64 offNext ∧
      s4.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out)
        (written ++ [(sextetByte sextetIdx).toBitVec]) ∧
      s4.reg 12#5 = BitVec.ofNat 64 (a.out + (written.length + 1)) ∧
      (∀ r, r ≠ 7#5 → r ≠ 12#5 → s4.reg r = s0.reg r) ∧
      PreservesGprs s0 s4 ∧
      ∀ mf sf evs, ExecWalk m4 s4 mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + BitVec.ofNat 64 offAdd) (e.cpu.reg 2#5),
            evLoad (e.base + BitVec.ofNat 64 offLbu) (e.cpu.reg 2#5)
              (e.base + 224#64 + BitVec.ofNat 64 sextetIdx),
            evStore (e.base + BitVec.ofNat 64 offSb) (e.cpu.reg 2#5)
              (BitVec.ofNat 64 (a.out + written.length)),
            evNoAccess (e.base + BitVec.ofNat 64 offAddi) (e.cpu.reg 2#5)] ++ evs) := by
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by
    rw [hmem0]; exact runEnv_codeLoaded h written (by omega)
  -- Step 0: add t2, t6, t1
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_add hboard0 hagree0 hplaced hbase2 hload0 hpc0 hfitAdd heven hwAdd hrvcAdd
      (dec_0x006f83b3 m0 hboard0.privilege hboard0.security)
  rw [cpuStep_add] at hagree1
  let s1 := cpuPut (cpuAdvance s0 4) 7#5 (s0.reg 31#5 + s0.reg 6#5)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 offLbu := by
    simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step, hoffLbu]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_t2 : s1.reg 7#5 = e.base + 224#64 + BitVec.ofNat 64 sextetIdx := by
    dsimp only [s1]; rw [cpuPut_reg_same _ 4 7#5 _ (by decide), ht6, ht1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 7#5 12#5 _ (by decide), ha2]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 7#5 2#5 _ (by decide), hsp]
  -- Step 1: lbu t2, 0(t2)
  obtain ⟨halpha_val, halpha_win⟩ := read_alpha_at h s1.mem hs1_load hsex
  have hwinLbu : RAMWindow (s1.reg 7#5 + (0#12 : BitVec 12).signExtend 64) 1 := by
    simpa [hs1_t2] using halpha_win
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_lbu hboard1 hagree1 hplaced hbase2 hs1_load hs1_pc hfitLbu (by omega) hwLbu hrvcLbu
      hwinLbu (dec_0x0003c383 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_lbu] at hagree2
  let s2 := cpuPut (cpuAdvance s1 4) 7#5 ((s1.mem (s1.reg 7#5 + (0#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 offSb := by
    simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step, hoffSb]
  have hs2_mem : s2.mem = s0.mem := by simp [s2, hs1_mem]
  have hs2_load : CodeLoaded e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_t2 : s2.reg 7#5 = ((sextetByte sextetIdx).toBitVec).zeroExtend 64 := by
    dsimp only [s2]; rw [cpuPut_reg_same _ 4 7#5 _ (by decide)]
    simpa [hs1_t2] using congrArg (BitVec.zeroExtend 64) halpha_val
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 4 7#5 12#5 _ (by decide), hs1_a2]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 4 7#5 2#5 _ (by decide), hs1_sp]
  -- Step 2: sb t2, 0(a2)
  have hwinOut := runEnv_win_out h written.length hwlen
  have hwinSb : RAMWindow (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 1 := by
    simpa [hs2_a2] using hwinOut
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_sb hboard2 hagree2 hplaced hbase2 hs2_load hs2_pc hfitSb (by omega) hwSb hrvcSb
      hwinSb (dec_0x00760023 m2 hboard2.privilege hboard2.security)
  rw [cpuStep_sb] at hagree3
  let s3 : CPU := { s2 with
    pc := (cpuAdvance s2 4).pc
    mem := writeMem1 s2.mem (s2.reg 12#5 + (0#12 : BitVec 12).signExtend 64) ((s2.reg 7#5).setWidth 8) }
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 offAddi := by
    simp [s3, cpuAdvance, hs2_pc, bv_addr_step, hoffAddi]
  have hbyte8 : (s2.reg 7#5).setWidth 8 = (sextetByte sextetIdx).toBitVec := by
    rw [hs2_t2]; apply BitVec.eq_of_toNat_eq; simp
  have hs3_mem : s3.mem =
      writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (written ++ [(sextetByte sextetIdx).toBitVec]) := by
    dsimp only [s3]
    rw [hs2_mem, hmem0, hs2_a2, hbyte8, writeMemBytes_snoc]
    simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rw [← bv_ofNat_add]
  have hs3_load : CodeLoaded e.base s3.mem := by
    rw [hs3_mem]; exact runEnv_codeLoaded h _ (by simp; omega)
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := hs2_a2
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := hs2_sp
  -- Step 3: c.addi a2, 1
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_c_addi hboard3 hagree3 hplaced hbase2 hs3_load hs3_pc hfitAddi (by omega) hwAddi (by rw [← hwAddi]; exact hrvcAddi)
      (dec_0x0605 m3 hboard3.misa)
  rw [cpuStep_c_addi] at hagree4
  let s4 := cpuPut (cpuAdvance s3 2) 12#5 (s3.reg 12#5 + (1#6 : BitVec 6).signExtend 64)
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 offNext := by
    simp [s4, cpuPut, cpuAdvance, hs3_pc, bv_addr_step, hoffNext]
  have hs4_mem : s4.mem = s3.mem := by simp [s4]
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (a.out + (written.length + 1)) := by
    dsimp only [s4]
    rw [cpuPut_reg_same _ 2 12#5 _ (by decide), hs3_a2,
      show (1#6 : BitVec 6).signExtend 64 = 1#64 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hp1 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inr (Or.inl rfl)))
  have hp2 : PreservesGprs s1 s2 := preservesGprs_put (Or.inr (Or.inr (Or.inl rfl)))
  have hp3 : PreservesGprs s2 s3 := preservesGprs_store _ _ _
  have hp4 : PreservesGprs s3 s4 := preservesGprs_put (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine ⟨m4, s4, hboard4, hagree4, hs4_pc, by rw [hs4_mem, hs3_mem], hs4_a2, ?_,
    preservesGprs_trans hp1 (preservesGprs_trans hp2 (preservesGprs_trans hp3 hp4)), ?_⟩
  · intro r hr7 hr12
    have h4 : s4.reg r = s3.reg r := by dsimp only [s4]; exact cpuPut_reg_ne _ 2 12#5 r _ hr12
    have h3 : s3.reg r = s2.reg r := rfl
    have h2 : s2.reg r = s1.reg r := by dsimp only [s2]; exact cpuPut_reg_ne _ 4 7#5 r _ hr7
    have h1 : s1.reg r = s0.reg r := by dsimp only [s1]; exact cpuPut_reg_ne _ 4 7#5 r _ hr7
    exact h4.trans (h3.trans (h2.trans h1))
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 31#5, .Regidx 7#5, .ADD))) =
        evNoAccess (e.base + BitVec.ofNat 64 offAdd) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev1 : mkEvent s1 (.Make_instruction_L (.LOAD (0#12, .Regidx 7#5, .Regidx 7#5, true, 1))) =
        evLoad (e.base + BitVec.ofNat 64 offLbu) (e.cpu.reg 2#5)
          (e.base + 224#64 + BitVec.ofNat 64 sextetIdx) := by
      rw [mkEvent_lbu, hs1_pc, hs1_sp, hs1_t2]
      simp [evLoad]
    have hev2 : mkEvent s2 (.Make_instruction_S (.STORE (0#12, .Regidx 7#5, .Regidx 12#5, 1))) =
        evStore (e.base + BitVec.ofNat 64 offSb) (e.cpu.reg 2#5)
          (BitVec.ofNat 64 (a.out + written.length)) := by
      rw [mkEvent_sb, hs2_pc, hs2_sp, hs2_a2]
      simp [evStore]
    have hev3 : mkEvent s3 (.Make_instruction_C (.C_ADDI (1#6, .Regidx 12#5))) =
        evNoAccess (e.base + BitVec.ofNat 64 offAddi) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs3_pc, hs3_sp]
    exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1
        (ExecWalk.step_eq hstep2 rfl rfl hagree3 hev2
          (ExecWalk.step_eq hstep3 rfl rfl hagree4 hev3 hrest)))

/-! ## Loop body blocks (`0x0e..0x7a`) -/

private theorem exec_pack3 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off : Nat} {written : List (BitVec 8)}
    (hoff3 : off + 3 ≤ a.n) (hwlen : written.length ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x0e#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    ∃ m7 s7,
      ScalarBoard m7 ∧ StateAgrees m7 s7 ∧
      s7.pc = e.base + 0x26#64 ∧
      s7.mem = s0.mem ∧
      s7.reg 5#5 = BitVec.ofNat 64 n3 ∧
      (∀ r, r ≠ 5#5 → r ≠ 6#5 → s7.reg r = s0.reg r) ∧
      PreservesGprs s0 s7 ∧
      ∀ mf sf evs, ExecWalk m7 s7 mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evLoad (e.base + 0x0e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off)),
            evNoAccess (e.base + 0x12#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x14#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off) + 1#64),
            evNoAccess (e.base + 0x18#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x1a#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x1e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off) + 2#64),
            evNoAccess (e.base + 0x22#64) (e.cpu.reg 2#5)] ++ evs) := by
  intro b0 b1 b2 n3
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by rw [hmem0]; exact runEnv_codeLoaded h written hwlen
  obtain ⟨hr0_val, hr0_win⟩ := runEnv_read_src h written hwlen off (by omega)
  obtain ⟨hr1_val, hr1_win⟩ := runEnv_read_src h written hwlen (off + 1) (by omega)
  obtain ⟨hr2_val, hr2_win⟩ := runEnv_read_src h written hwlen (off + 2) (by omega)
  have haddr1 : BitVec.ofNat 64 (a.bytes + off) + (1#12 : BitVec 12).signExtend 64 =
      BitVec.ofNat 64 (a.bytes + (off + 1)) := by
    rw [show (1#12 : BitVec 12).signExtend 64 = 1#64 from rfl, bv_ofNat_add, Nat.add_assoc]
  have haddr2 : BitVec.ofNat 64 (a.bytes + off) + (2#12 : BitVec 12).signExtend 64 =
      BitVec.ofNat 64 (a.bytes + (off + 2)) := by
    rw [show (2#12 : BitVec 12).signExtend 64 = 2#64 from rfl, bv_ofNat_add, Nat.add_assoc]
  -- 0x0e: lbu t0, 0(a0)
  have hwin0 : RAMWindow (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 := by
    simpa [ha0] using hr0_win
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_lbu hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide) (by rfl) (by rfl)
      hwin0 (dec_0x00054283 m0 hboard0.privilege hboard0.security)
  rw [cpuStep_lbu] at hagree1
  let s1 := cpuPut (cpuAdvance s0 4) 5#5 ((s0.mem (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs1_pc : s1.pc = e.base + 0x12#64 := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_t0 : s1.reg 5#5 = (m (BitVec.ofNat 64 (a.bytes + off))).zeroExtend 64 := by
    dsimp only [s1]
    rw [cpuPut_reg_same _ 4 5#5 _ (by decide), ha0,
      show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hmem0, hr0_val]
  have hs1_a0 : s1.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 5#5 10#5 _ (by decide), ha0]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 5#5 2#5 _ (by decide), hsp]
  -- 0x12: c.slli t0, 16
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_c_slli hboard1 hagree1 hplaced hbase2 (by rw [hs1_mem]; exact hload0) hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x02c2 m1 hboard1.misa)
  rw [cpuStep_c_slli] at hagree2
  let s2 := cpuPut (cpuAdvance s1 2) 5#5 (s1.reg 5#5 <<< (16#6 : BitVec 6).toNat)
  have hs2_pc : s2.pc = e.base + 0x14#64 := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = s0.mem := by simp [s2, hs1_mem]
  have hs2_t0 : s2.reg 5#5 = (m (BitVec.ofNat 64 (a.bytes + off))).zeroExtend 64 <<< 16 := by
    dsimp only [s2]; rw [cpuPut_reg_same _ 2 5#5 _ (by decide), hs1_t0]; rfl
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 2 5#5 10#5 _ (by decide), hs1_a0]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 2 5#5 2#5 _ (by decide), hs1_sp]
  -- 0x14: lbu t1, 1(a0)
  have hwin1 : RAMWindow (s2.reg 10#5 + (1#12 : BitVec 12).signExtend 64) 1 := by
    rw [hs2_a0, haddr1]; exact hr1_win
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_lbu hboard2 hagree2 hplaced hbase2 (by rw [hs2_mem]; exact hload0) hs2_pc (by decide) (by decide)
      (by rfl) (by rfl) hwin1 (dec_0x00154303 m2 hboard2.privilege hboard2.security)
  rw [cpuStep_lbu] at hagree3
  let s3 := cpuPut (cpuAdvance s2 4) 6#5 ((s2.mem (s2.reg 10#5 + (1#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs3_pc : s3.pc = e.base + 0x18#64 := by simp [s3, cpuPut, cpuAdvance, hs2_pc, bv_addr_step]
  have hs3_mem : s3.mem = s0.mem := by simp [s3, hs2_mem]
  have hs3_t1 : s3.reg 6#5 = (m (BitVec.ofNat 64 (a.bytes + off + 1))).zeroExtend 64 := by
    dsimp only [s3]
    rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs2_a0, haddr1, hs2_mem, hmem0,
      hr1_val, show a.bytes + (off + 1) = a.bytes + off + 1 by omega]
  have hs3_t0 : s3.reg 5#5 = s2.reg 5#5 := by
    dsimp only [s3]; exact cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide)
  have hs3_a0 : s3.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := by
    dsimp only [s3]; rw [cpuPut_reg_ne _ 4 6#5 10#5 _ (by decide), hs2_a0]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s3]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs2_sp]
  -- 0x18: c.slli t1, 8
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_c_slli hboard3 hagree3 hplaced hbase2 (by rw [hs3_mem]; exact hload0) hs3_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0322 m3 hboard3.misa)
  rw [cpuStep_c_slli] at hagree4
  let s4 := cpuPut (cpuAdvance s3 2) 6#5 (s3.reg 6#5 <<< (8#6 : BitVec 6).toNat)
  have hs4_pc : s4.pc = e.base + 0x1a#64 := by simp [s4, cpuPut, cpuAdvance, hs3_pc, bv_addr_step]
  have hs4_mem : s4.mem = s0.mem := by simp [s4, hs3_mem]
  have hs4_t1 : s4.reg 6#5 = (m (BitVec.ofNat 64 (a.bytes + off + 1))).zeroExtend 64 <<< 8 := by
    dsimp only [s4]; rw [cpuPut_reg_same _ 2 6#5 _ (by decide), hs3_t1]; rfl
  have hs4_t0 : s4.reg 5#5 = s2.reg 5#5 := by
    dsimp only [s4]; rw [cpuPut_reg_ne _ 2 6#5 5#5 _ (by decide), hs3_t0]
  have hs4_a0 : s4.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := by
    dsimp only [s4]; rw [cpuPut_reg_ne _ 2 6#5 10#5 _ (by decide), hs3_a0]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s4]; rw [cpuPut_reg_ne _ 2 6#5 2#5 _ (by decide), hs3_sp]
  -- 0x1a: or t0, t0, t1
  obtain ⟨m5, hstep4, hboard5, hagree5⟩ :=
    step_or hboard4 hagree4 hplaced hbase2 (by rw [hs4_mem]; exact hload0) hs4_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0062e2b3 m4 hboard4.privilege hboard4.security)
  rw [cpuStep_or] at hagree5
  let s5 := cpuPut (cpuAdvance s4 4) 5#5 (s4.reg 5#5 ||| s4.reg 6#5)
  have hs5_pc : s5.pc = e.base + 0x1e#64 := by simp [s5, cpuPut, cpuAdvance, hs4_pc, bv_addr_step]
  have hs5_mem : s5.mem = s0.mem := by simp [s5, hs4_mem]
  have hs5_t0 : s5.reg 5#5 =
      ((m (BitVec.ofNat 64 (a.bytes + off))).zeroExtend 64 <<< 16) |||
        ((m (BitVec.ofNat 64 (a.bytes + off + 1))).zeroExtend 64 <<< 8) := by
    dsimp only [s5]; rw [cpuPut_reg_same _ 4 5#5 _ (by decide), hs4_t0, hs2_t0, hs4_t1]
  have hs5_a0 : s5.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := by
    dsimp only [s5]; rw [cpuPut_reg_ne _ 4 5#5 10#5 _ (by decide), hs4_a0]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s5]; rw [cpuPut_reg_ne _ 4 5#5 2#5 _ (by decide), hs4_sp]
  -- 0x1e: lbu t1, 2(a0)
  have hwin2 : RAMWindow (s5.reg 10#5 + (2#12 : BitVec 12).signExtend 64) 1 := by
    rw [hs5_a0, haddr2]; exact hr2_win
  obtain ⟨m6, hstep5, hboard6, hagree6⟩ :=
    step_lbu hboard5 hagree5 hplaced hbase2 (by rw [hs5_mem]; exact hload0) hs5_pc (by decide) (by decide)
      (by rfl) (by rfl) hwin2 (dec_0x00254303 m5 hboard5.privilege hboard5.security)
  rw [cpuStep_lbu] at hagree6
  let s6 := cpuPut (cpuAdvance s5 4) 6#5 ((s5.mem (s5.reg 10#5 + (2#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs6_pc : s6.pc = e.base + 0x22#64 := by simp [s6, cpuPut, cpuAdvance, hs5_pc, bv_addr_step]
  have hs6_mem : s6.mem = s0.mem := by simp [s6, hs5_mem]
  have hs6_t1 : s6.reg 6#5 = (m (BitVec.ofNat 64 (a.bytes + off + 2))).zeroExtend 64 := by
    dsimp only [s6]
    rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs5_a0, haddr2, hs5_mem, hmem0,
      hr2_val, show a.bytes + (off + 2) = a.bytes + off + 2 by omega]
  have hs6_t0 : s6.reg 5#5 = s5.reg 5#5 := by
    dsimp only [s6]; exact cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide)
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs5_sp]
  -- 0x22: or t0, t0, t1
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ :=
    step_or hboard6 hagree6 hplaced hbase2 (by rw [hs6_mem]; exact hload0) hs6_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0062e2b3 m6 hboard6.privilege hboard6.security)
  rw [cpuStep_or] at hagree7
  let s7 := cpuPut (cpuAdvance s6 4) 5#5 (s6.reg 5#5 ||| s6.reg 6#5)
  have hs7_pc : s7.pc = e.base + 0x26#64 := by simp [s7, cpuPut, cpuAdvance, hs6_pc, bv_addr_step]
  have hs7_mem : s7.mem = s0.mem := by simp [s7, hs6_mem]
  have hs7_t0 : s7.reg 5#5 = BitVec.ofNat 64 n3 := by
    dsimp only [s7]; rw [cpuPut_reg_same _ 4 5#5 _ (by decide), hs6_t0, hs5_t0, hs6_t1]
    exact pack24_64_eq _ _ _
  have hp1 : PreservesGprs s0 s1 := preservesGprs_put (Or.inl rfl)
  have hp2 : PreservesGprs s1 s2 := preservesGprs_put (Or.inl rfl)
  have hp3 : PreservesGprs s2 s3 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp4 : PreservesGprs s3 s4 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp5 : PreservesGprs s4 s5 := preservesGprs_put (Or.inl rfl)
  have hp6 : PreservesGprs s5 s6 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp7 : PreservesGprs s6 s7 := preservesGprs_put (Or.inl rfl)
  have hpall := preservesGprs_trans hp1 (preservesGprs_trans hp2 (preservesGprs_trans hp3
    (preservesGprs_trans hp4 (preservesGprs_trans hp5 (preservesGprs_trans hp6 hp7)))))
  refine ⟨m7, s7, hboard7, hagree7, hs7_pc, hs7_mem, hs7_t0, ?_, hpall, ?_⟩
  · intro r hr5 hr6
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [cpuPut_reg_ne _ 4 5#5 r _ hr5, cpuPut_reg_ne _ 4 6#5 r _ hr6,
      cpuPut_reg_ne _ 4 5#5 r _ hr5, cpuPut_reg_ne _ 2 6#5 r _ hr6,
      cpuPut_reg_ne _ 4 6#5 r _ hr6, cpuPut_reg_ne _ 2 5#5 r _ hr5,
      cpuPut_reg_ne _ 4 5#5 r _ hr5]
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, true, 1))) =
        evLoad (e.base + 0x0e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off)) := by
      rw [mkEvent_lbu, hpc0, hsp, ha0]; simp [evLoad]
    have hev1 : mkEvent s1 (.Make_instruction_C (.C_SLLI (16#6, .Regidx 5#5))) =
        evNoAccess (e.base + 0x12#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs1_pc, hs1_sp]
    have hev2 : mkEvent s2 (.Make_instruction_L (.LOAD (1#12, .Regidx 10#5, .Regidx 6#5, true, 1))) =
        evLoad (e.base + 0x14#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off) + 1#64) := by
      rw [mkEvent_lbu, hs2_pc, hs2_sp, hs2_a0]; rfl
    have hev3 : mkEvent s3 (.Make_instruction_C (.C_SLLI (8#6, .Regidx 6#5))) =
        evNoAccess (e.base + 0x18#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs3_pc, hs3_sp]
    have hev4 : mkEvent s4 (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR))) =
        evNoAccess (e.base + 0x1a#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs4_pc, hs4_sp]
    have hev5 : mkEvent s5 (.Make_instruction_L (.LOAD (2#12, .Regidx 10#5, .Regidx 6#5, true, 1))) =
        evLoad (e.base + 0x1e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off) + 2#64) := by
      rw [mkEvent_lbu, hs5_pc, hs5_sp, hs5_a0]; rfl
    have hev6 : mkEvent s6 (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR))) =
        evNoAccess (e.base + 0x22#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs6_pc, hs6_sp]
    exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1
        (ExecWalk.step_eq hstep2 rfl rfl hagree3 hev2
          (ExecWalk.step_eq hstep3 rfl rfl hagree4 hev3
            (ExecWalk.step_eq hstep4 rfl rfl hagree5 hev4
              (ExecWalk.step_eq hstep5 rfl rfl hagree6 hev5
                (ExecWalk.step_eq hstep6 rfl rfl hagree7 hev6 hrest))))))

private theorem exec_advance_ptr3 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off rem : Nat}
    (hrem_ge : 3 ≤ rem) (hrem_lt : rem < 2 ^ 64)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0) (hload0 : CodeLoaded e.base s0.mem)
    (hpc0 : s0.pc = e.base + 0x26#64)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 rem)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    ∃ m2 s2,
      ScalarBoard m2 ∧ StateAgrees m2 s2 ∧
      s2.pc = e.base + 0x2a#64 ∧
      s2.mem = s0.mem ∧
      s2.reg 10#5 = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s2.reg 11#5 = BitVec.ofNat 64 (rem - 3) ∧
      (∀ r, r ≠ 10#5 → r ≠ 11#5 → s2.reg r = s0.reg r) ∧
      PreservesGprs s0 s2 ∧
      ∀ mf sf evs, ExecWalk m2 s2 mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x26#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x28#64) (e.cpu.reg 2#5)] ++ evs) := by
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_c_addi hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x050d m0 hboard0.misa)
  rw [cpuStep_c_addi] at hagree1
  let s1 := cpuPut (cpuAdvance s0 2) 10#5 (s0.reg 10#5 + (3#6 : BitVec 6).signExtend 64)
  have hs1_pc : s1.pc = e.base + 0x28#64 := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_a0 : s1.reg 10#5 = BitVec.ofNat 64 (a.bytes + (off + 3)) := by
    dsimp only [s1]
    rw [cpuPut_reg_same _ 2 10#5 _ (by decide), ha0,
      show (3#6 : BitVec 6).signExtend 64 = 3#64 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hs1_a1 : s1.reg 11#5 = BitVec.ofNat 64 rem := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 2 10#5 11#5 _ (by decide), ha1]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 2 10#5 2#5 _ (by decide), hsp]
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_c_addi hboard1 hagree1 hplaced hbase2 (by rw [hs1_mem]; exact hload0) hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x15f5 m1 hboard1.misa)
  rw [cpuStep_c_addi] at hagree2
  let s2 := cpuPut (cpuAdvance s1 2) 11#5 (s1.reg 11#5 + (61#6 : BitVec 6).signExtend 64)
  have hs2_pc : s2.pc = e.base + 0x2a#64 := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = s0.mem := by simp [s2, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 (a.bytes + (off + 3)) := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 2 11#5 10#5 _ (by decide), hs1_a0]
  have hs2_a1 : s2.reg 11#5 = BitVec.ofNat 64 (rem - 3) := by
    dsimp only [s2]; rw [cpuPut_reg_same _ 2 11#5 _ (by decide), hs1_a1]
    exact bv_c_addi_neg3 rem hrem_ge hrem_lt
  have hp1 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hp2 : PreservesGprs s1 s2 := preservesGprs_put (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨m2, s2, hboard2, hagree2, hs2_pc, hs2_mem, hs2_a0, hs2_a1, ?_, preservesGprs_trans hp1 hp2, ?_⟩
  · intro r hr10 hr11
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 2 11#5 r _ hr11, cpuPut_reg_ne _ 2 10#5 r _ hr10]
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_C (.C_ADDI (3#6, .Regidx 10#5))) =
        evNoAccess (e.base + 0x26#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev1 : mkEvent s1 (.Make_instruction_C (.C_ADDI (61#6, .Regidx 11#5))) =
        evNoAccess (e.base + 0x28#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs1_pc, hs1_sp]
    exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1 hrest)

private theorem exec_body_s01 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {n3 : Nat} (hn3 : n3 < 2 ^ 24)
    {written : List (BitVec 8)} (hwlen : written.length + 4 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x2a#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ht0 : s0.reg 5#5 = BitVec.ofNat 64 n3)
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + written.length))
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let w1 := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
    ∃ m' s',
      ScalarBoard m' ∧ StateAgrees m' s' ∧
      s'.pc = e.base + 0x52#64 ∧
      s'.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) w1 ∧
      s'.reg 12#5 = BitVec.ofNat 64 (a.out + (written.length + 2)) ∧
      (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 12#5 → s'.reg r = s0.reg r) ∧
      PreservesGprs s0 s' ∧
      ∀ mf sf evs, ExecWalk m' s' mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x2a#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x2e#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x32#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
            evStore (e.base + 0x36#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written.length)),
            evNoAccess (e.base + 0x3a#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x3c#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x40#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x44#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x48#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
            evStore (e.base + 0x4c#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written.length) + 1#64),
            evNoAccess (e.base + 0x50#64) (e.cpu.reg 2#5)] ++ evs) := by
  intro w1
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by
    rw [hmem0]; exact runEnv_codeLoaded h written (by omega)
  have ⟨hs0_eq, hs0_lt⟩ := sextet0_64 hn3
  have ⟨hs1_eq, hs1_lt⟩ := sextet1_64 hn3
  -- 0x2a: srli t1, t0, 18
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_srli hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0122d313 m0 hboard0.privilege hboard0.security)
  rw [cpuStep_srli] at hagree1
  let s1 := cpuPut (cpuAdvance s0 4) 6#5 (s0.reg 5#5 >>> (18#6 : BitVec 6).toNat)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2e := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := by simp [s1, hmem0]
  have hs1_t1 : s1.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 18) := by
    dsimp only [s1]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), ht0]; exact hs0_eq
  have hs1_t6 : s1.reg 31#5 = e.base + 224#64 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), ht6]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), ha2]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hsp]
  -- 0x2e..0x3a: emit sextet 0
  obtain ⟨m5, s5, hboard5, hagree5, hs5_pc, hs5_mem, hs5_a2, hs5_regs, hp5, hwalk5⟩ :=
    emit_sextet h (offAdd := 0x2e) (offLbu := 0x32) (offSb := 0x36) (offAddi := 0x3a) (offNext := 0x3c)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard1 hagree1 hs1_pc hs1_mem (by omega) hs1_t6 hs1_t1 hs0_lt hs1_a2 hs1_sp
  let ws1 := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec]
  have hload5 : CodeLoaded e.base s5.mem := by
    rw [hs5_mem]; exact runEnv_codeLoaded h ws1 (by simp [ws1]; omega)
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 n3 := by
    rw [hs5_regs 5#5 (by decide) (by decide)]
    rw [show s1.reg 5#5 = s0.reg 5#5 from cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide), ht0]
  have hs5_t6 : s5.reg 31#5 = e.base + 224#64 := by rw [hs5_regs 31#5 (by decide) (by decide), hs1_t6]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_regs 2#5 (by decide) (by decide), hs1_sp]
  -- 0x3c: srli t1, t0, 12
  obtain ⟨m6, hstep5, hboard6, hagree6⟩ :=
    step_srli hboard5 hagree5 hplaced hbase2 hload5 hs5_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x00c2d313 m5 hboard5.privilege hboard5.security)
  rw [cpuStep_srli] at hagree6
  let s6 := cpuPut (cpuAdvance s5 4) 6#5 (s5.reg 5#5 >>> (12#6 : BitVec 6).toNat)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x40 := by simp [s6, cpuPut, cpuAdvance, hs5_pc, bv_addr_step]
  have hs6_mem : s6.mem = s5.mem := by simp [s6]
  have hs6_load : CodeLoaded e.base s6.mem := by rw [hs6_mem]; exact hload5
  have hs6_t1 : s6.reg 6#5 = BitVec.ofNat 64 n3 >>> 12 := by
    dsimp only [s6]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs5_t0]; rfl
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs5_sp]
  -- 0x40: andi t1, t1, 63
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ :=
    step_andi hboard6 hagree6 hplaced hbase2 hs6_load hs6_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x03f37313 m6 hboard6.privilege hboard6.security)
  rw [cpuStep_andi] at hagree7
  let s7 := cpuPut (cpuAdvance s6 4) 6#5 (s6.reg 6#5 &&& (63#12 : BitVec 12).signExtend 64)
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x44 := by simp [s7, cpuPut, cpuAdvance, hs6_pc, bv_addr_step]
  have hs7_mem : s7.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) ws1 := by
    rw [show s7.mem = s6.mem from rfl, hs6_mem, hs5_mem]
  have hs7_t1 : s7.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) := by
    dsimp only [s7]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs6_t1,
      show (63#12 : BitVec 12).signExtend 64 = 63#64 from rfl]
    exact hs1_eq
  have hs7_t6 : s7.reg 31#5 = e.base + 224#64 := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), hs5_t6]
  have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (a.out + ws1.length) := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), hs5_a2]
    simp [ws1]
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs6_sp]
  -- 0x44..0x50: emit sextet 1
  obtain ⟨m11, s11, hboard11, hagree11, hs11_pc, hs11_mem, hs11_a2, hs11_regs, hp11, hwalk11⟩ :=
    emit_sextet h (offAdd := 0x44) (offLbu := 0x48) (offSb := 0x4c) (offAddi := 0x50) (offNext := 0x52)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard7 hagree7 hs7_pc hs7_mem (by simp [ws1]; omega) hs7_t6 hs7_t1 hs1_lt hs7_a2 hs7_sp
  have hp0 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp6 : PreservesGprs s5 s6 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp7 : PreservesGprs s6 s7 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hpall := preservesGprs_trans hp0 (preservesGprs_trans hp5
    (preservesGprs_trans hp6 (preservesGprs_trans hp7 hp11)))
  refine ⟨m11, s11, hboard11, hagree11, hs11_pc, ?_, ?_, ?_, hpall, ?_⟩
  · simpa [ws1, w1, List.append_assoc] using hs11_mem
  · simpa [ws1, Nat.add_assoc] using hs11_a2
  · intro r hr6 hr7 hr12
    rw [hs11_regs r hr7 hr12]
    rw [show s7.reg r = s6.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6,
      show s6.reg r = s5.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6,
      hs5_regs r hr7 hr12,
      show s1.reg r = s0.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6]
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_S (.SHIFTIOP (18#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
        evNoAccess (e.base + 0x2a#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev5 : mkEvent s5 (.Make_instruction_S (.SHIFTIOP (12#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
        evNoAccess (e.base + 0x3c#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs5_pc, hs5_sp]
    have hev6 : mkEvent s6 (.Make_instruction_I (.ITYPE (63#12, .Regidx 6#5, .Regidx 6#5, .ANDI))) =
        evNoAccess (e.base + 0x40#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs6_pc, hs6_sp]
    have hw_len1 : ws1.length = written.length + 1 := by simp [ws1]
    have hstep_full := ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0 (hwalk5 _ _ _
      (ExecWalk.step_eq hstep5 rfl rfl hagree6 hev5
        (ExecWalk.step_eq hstep6 rfl rfl hagree7 hev6 (hwalk11 _ _ _ hrest))))
    simpa only [List.cons_append, List.append_assoc, List.nil_append, hw_len1, ← bv_ofNat_add, ← BitVec.add_assoc] using hstep_full

private theorem exec_body_s23 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {n3 : Nat} (hn3 : n3 < 2 ^ 24)
    {written0 : List (BitVec 8)} {w1 : List (BitVec 8)}
    (hw1 : w1.length = written0.length + 2)
    (hwlen : written0.length + 4 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x52#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) w1)
    (ht0 : s0.reg 5#5 = BitVec.ofNat 64 n3)
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + (written0.length + 2)))
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let w2 := w1 ++ [(sextetByte (n3 / 2 ^ 6 % 64)).toBitVec, (sextetByte (n3 % 64)).toBitVec]
    ∃ m' s',
      ScalarBoard m' ∧ StateAgrees m' s' ∧ CodeLoaded e.base s'.mem ∧
      s'.pc = e.base + 0x08#64 ∧
      s'.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) w2 ∧
      s'.reg 12#5 = BitVec.ofNat 64 (a.out + (written0.length + 4)) ∧
      (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 12#5 → s'.reg r = s0.reg r) ∧
      PreservesGprs s0 s' ∧
      ∀ mf sf evs, ExecWalk m' s' mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x52#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x56#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x5a#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x5e#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 / 2 ^ 6 % 64)),
            evStore (e.base + 0x62#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written0.length) + 2#64),
            evNoAccess (e.base + 0x66#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x68#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x6c#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x70#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 % 64)),
            evStore (e.base + 0x74#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written0.length) + 3#64),
            evNoAccess (e.base + 0x78#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x7a#64) (e.cpu.reg 2#5)] ++ evs) := by
  intro w2
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by
    rw [hmem0]; exact runEnv_codeLoaded h w1 (by omega)
  have ⟨hs2_eq, hs2_lt⟩ := sextet2_64 hn3
  have ⟨hs3_eq, hs3_lt⟩ := sextet3_64 n3
  -- 0x52: srli t1, t0, 6
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_srli hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0062d313 m0 hboard0.privilege hboard0.security)
  rw [cpuStep_srli] at hagree1
  let s1 := cpuPut (cpuAdvance s0 4) 6#5 (s0.reg 5#5 >>> (6#6 : BitVec 6).toNat)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x56 := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_t1 : s1.reg 6#5 = BitVec.ofNat 64 n3 >>> 6 := by
    dsimp only [s1]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), ht0]; rfl
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hsp]
  -- 0x56: andi t1, t1, 63
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_andi hboard1 hagree1 hplaced hbase2 (by rw [hs1_mem]; exact hload0) hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x03f37313 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_andi] at hagree2
  let s2 := cpuPut (cpuAdvance s1 4) 6#5 (s1.reg 6#5 &&& (63#12 : BitVec 12).signExtend 64)
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x5a := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) w1 := by simp [s2, hs1_mem, hmem0]
  have hs2_t1 : s2.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) := by
    dsimp only [s2]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs1_t1,
      show (63#12 : BitVec 12).signExtend 64 = 63#64 from rfl]
    exact hs2_eq
  have hs2_t6 : s2.reg 31#5 = e.base + 224#64 := by
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), ht6]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (a.out + w1.length) := by
    dsimp only [s2, s1]
    rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), ha2, hw1]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs1_sp]
  -- 0x5a..0x66: emit sextet 2
  obtain ⟨m6, s6, hboard6, hagree6, hs6_pc, hs6_mem, hs6_a2, hs6_regs, hp6, hwalk6⟩ :=
    emit_sextet h (offAdd := 0x5a) (offLbu := 0x5e) (offSb := 0x62) (offAddi := 0x66) (offNext := 0x68)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard2 hagree2 hs2_pc hs2_mem (by omega) hs2_t6 hs2_t1 hs2_lt hs2_a2 hs2_sp
  let ws2 := w1 ++ [(sextetByte (n3 / 2 ^ 6 % 64)).toBitVec]
  have hload6 : CodeLoaded e.base s6.mem := by rw [hs6_mem]; exact runEnv_codeLoaded h ws2 (by simp [ws2]; omega)
  have hs6_t0 : s6.reg 5#5 = BitVec.ofNat 64 n3 := by
    rw [hs6_regs 5#5 (by decide) (by decide)]
    rw [show s2.reg 5#5 = s1.reg 5#5 from cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide),
      show s1.reg 5#5 = s0.reg 5#5 from cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide), ht0]
  have hs6_t6 : s6.reg 31#5 = e.base + 224#64 := by rw [hs6_regs 31#5 (by decide) (by decide), hs2_t6]
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_regs 2#5 (by decide) (by decide), hs2_sp]
  -- 0x68: andi t1, t0, 63
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ :=
    step_andi hboard6 hagree6 hplaced hbase2 hload6 hs6_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x03f2f313 m6 hboard6.privilege hboard6.security)
  rw [cpuStep_andi] at hagree7
  let s7 := cpuPut (cpuAdvance s6 4) 6#5 (s6.reg 5#5 &&& (63#12 : BitVec 12).signExtend 64)
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x6c := by simp [s7, cpuPut, cpuAdvance, hs6_pc, bv_addr_step]
  have hs7_mem : s7.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) ws2 := by
    rw [show s7.mem = s6.mem from rfl, hs6_mem]
  have hs7_t1 : s7.reg 6#5 = BitVec.ofNat 64 (n3 % 64) := by
    dsimp only [s7]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs6_t0,
      show (63#12 : BitVec 12).signExtend 64 = 63#64 from rfl]
    exact hs3_eq
  have hs7_t6 : s7.reg 31#5 = e.base + 224#64 := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), hs6_t6]
  have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (a.out + ws2.length) := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), hs6_a2]; simp [ws2]
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs6_sp]
  -- 0x6c..0x78: emit sextet 3
  obtain ⟨m11, s11, hboard11, hagree11, hs11_pc, hs11_mem, hs11_a2, hs11_regs, hp11, hwalk11⟩ :=
    emit_sextet h (offAdd := 0x6c) (offLbu := 0x70) (offSb := 0x74) (offAddi := 0x78) (offNext := 0x7a)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard7 hagree7 hs7_pc hs7_mem (by simp [ws2]; omega) hs7_t6 hs7_t1 hs3_lt hs7_a2 hs7_sp
  have hload11 : CodeLoaded e.base s11.mem := by
    rw [hs11_mem]; exact runEnv_codeLoaded h _ (by simp [ws2]; omega)
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_regs 2#5 (by decide) (by decide), hs7_sp]
  -- 0x7a: c.j -114 -> 0x08
  obtain ⟨m12, hstep11, hboard12, hagree12⟩ :=
    step_c_j hboard11 hagree11 hplaced hbase2 hload11 hs11_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0xb779 m11 hboard11.misa)
  rw [cpuStep_c_j] at hagree12
  let s12 : CPU := { s11 with pc := s11.pc + ((-57#11 : BitVec 11) +++ 0#1).signExtend 64 }
  have hs12_pc : s12.pc = e.base + 0x08#64 := by
    dsimp only [s12]; rw [hs11_pc]; exact bv_c_j_neg114 e.base
  have hs12_mem : s12.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) w2 := by
    simpa [s12, ws2, w2, List.append_assoc] using hs11_mem
  have hs12_reg : ∀ r, s12.reg r = s11.reg r := fun r => cpu_pc_reg s11 _ r
  have hs12_a2 : s12.reg 12#5 = BitVec.ofNat 64 (a.out + (written0.length + 4)) := by
    rw [hs12_reg, hs11_a2]; simp [ws2, hw1, Nat.add_assoc]
  have hp0 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp1 : PreservesGprs s1 s2 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp7 : PreservesGprs s6 s7 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp12 : PreservesGprs s11 s12 := preservesGprs_pc _
  have hpall := preservesGprs_trans hp0 (preservesGprs_trans hp1 (preservesGprs_trans hp6
    (preservesGprs_trans hp7 (preservesGprs_trans hp11 hp12))))
  refine ⟨m12, s12, hboard12, hagree12, by rw [hs12_mem]; exact runEnv_codeLoaded h w2 (by simp [w2]; omega),
    hs12_pc, hs12_mem, hs12_a2, ?_, hpall, ?_⟩
  · intro r hr6 hr7 hr12
    rw [hs12_reg, hs11_regs r hr7 hr12,
      show s7.reg r = s6.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6, hs6_regs r hr7 hr12,
      show s2.reg r = s1.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6,
      show s1.reg r = s0.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6]
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_S (.SHIFTIOP (6#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
        evNoAccess (e.base + 0x52#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev1 : mkEvent s1 (.Make_instruction_I (.ITYPE (63#12, .Regidx 6#5, .Regidx 6#5, .ANDI))) =
        evNoAccess (e.base + 0x56#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs1_pc, hs1_sp]
    have hev6 : mkEvent s6 (.Make_instruction_I (.ITYPE (63#12, .Regidx 5#5, .Regidx 6#5, .ANDI))) =
        evNoAccess (e.base + 0x68#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs6_pc, hs6_sp]
    have hev11 : mkEvent s11 (.Make_instruction_C (.C_J (-57#11))) =
        evNoAccess (e.base + 0x7a#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs11_pc, hs11_sp]
    have hw_len2 : ws2.length = written0.length + 3 := by simp [ws2, hw1]
    have hstep_full := ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1 (hwalk6 _ _ _
        (ExecWalk.step_eq hstep6 rfl rfl hagree7 hev6 (hwalk11 _ _ _
          (ExecWalk.step_eq hstep11 rfl rfl hagree12 hev11 hrest)))))
    simpa only [List.cons_append, List.append_assoc, List.nil_append, hw1, hw_len2,
      ← bv_ofNat_add, ← BitVec.add_assoc, Nat.add_assoc] using hstep_full

theorem exec_body {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off wOff : Nat} {written : List (BitVec 8)}
    (hoff3 : off + 3 ≤ a.n) (hwlen : written.length = wOff) (hwfit : wOff + 4 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0) (hload0 : CodeLoaded e.base s0.mem)
    (hpc0 : s0.pc = e.base + 0x08#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 (a.n - off))
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + wOff))
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    let bs4 := [(sextetByte (n3 / 2 ^ 18)).toBitVec,
                (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec,
                (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec,
                (sextetByte (n3 % 64)).toBitVec]
    ∃ m' s',
      ScalarBoard m' ∧ StateAgrees m' s' ∧ CodeLoaded e.base s'.mem ∧
      s'.pc = e.base + 0x08#64 ∧
      s'.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (written ++ bs4) ∧
      s'.reg 10#5 = BitVec.ofNat 64 (a.bytes + (off + 3)) ∧
      s'.reg 11#5 = BitVec.ofNat 64 (a.n - (off + 3)) ∧
      s'.reg 12#5 = BitVec.ofNat 64 (a.out + (wOff + 4)) ∧
      s'.reg 31#5 = e.base + 224#64 ∧
      PreservesGprs s0 s' ∧
      ∀ mf sf evs, ExecWalk m' s' mf sf evs →
        ExecWalk m0 s0 mf sf (bodyEvents e.base (e.cpu.reg 2#5) m a.bytes off a.out wOff ++ evs) := by
  intro b0 b1 b2 n3 bs4
  have hn_lt := runEnv_n_lt h
  have hrem_ge : 3 ≤ a.n - off := by omega
  have hrem_lt : a.n - off < 2 ^ 64 := by omega
  have hn3_lt : n3 < 2 ^ 24 := by
    have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt
    have hb1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).isLt
    have hb2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).isLt
    omega
  obtain ⟨m2, s2, hboard2, hagree2, hload2, hs2_pc, hs2_mem, hs2_regs, hp2, hwalk2⟩ :=
    exec_loop_check h hrem_lt hboard0 hagree0 hload0 hpc0 ha1 hsp
  have hnot_lt : ¬(a.n - off < 3) := by omega
  simp only [hnot_lt, ite_false] at hs2_pc
  have hs2_mem' : s2.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := hs2_mem.trans hmem0
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := (hs2_regs 10#5 (by decide)).trans ha0
  have hs2_a1 : s2.reg 11#5 = BitVec.ofNat 64 (a.n - off) := (hs2_regs 11#5 (by decide)).trans ha1
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    rw [hwlen]; exact (hs2_regs 12#5 (by decide)).trans ha2
  have hs2_t6 : s2.reg 31#5 = e.base + 224#64 := (hs2_regs 31#5 (by decide)).trans ht6
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := (hs2_regs 2#5 (by decide)).trans hsp
  obtain ⟨m3, s3, hboard3, hagree3, hs3_pc, hs3_mem, hs3_t0, hs3_regs, hp3, hwalk3⟩ :=
    exec_pack3 h hoff3 (by omega) hboard2 hagree2 hs2_pc hs2_mem' hs2_a0 hs2_sp
  have hs3_load : CodeLoaded e.base s3.mem := by rw [hs3_mem, hs2_mem]; exact hload0
  have hs3_a0 : s3.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) :=
    (hs3_regs 10#5 (by decide) (by decide)).trans hs2_a0
  have hs3_a1 : s3.reg 11#5 = BitVec.ofNat 64 (a.n - off) :=
    (hs3_regs 11#5 (by decide) (by decide)).trans hs2_a1
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 :=
    (hs3_regs 2#5 (by decide) (by decide)).trans hs2_sp
  obtain ⟨m4, s4, hboard4, hagree4, hs4_pc, hs4_mem, hs4_a0, hs4_a1, hs4_regs, hp4, hwalk4⟩ :=
    exec_advance_ptr3 h hrem_ge hrem_lt hboard3 hagree3 hs3_load hs3_pc hs3_a0 hs3_a1 hs3_sp
  have hs4_mem' : s4.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written :=
    hs4_mem.trans (hs3_mem.trans hs2_mem')
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 n3 :=
    (hs4_regs 5#5 (by decide) (by decide)).trans hs3_t0
  have hs4_t6 : s4.reg 31#5 = e.base + 224#64 :=
    (hs4_regs 31#5 (by decide) (by decide)).trans ((hs3_regs 31#5 (by decide) (by decide)).trans hs2_t6)
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) :=
    (hs4_regs 12#5 (by decide) (by decide)).trans ((hs3_regs 12#5 (by decide) (by decide)).trans hs2_a2)
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := (hs4_regs 2#5 (by decide) (by decide)).trans hs3_sp
  obtain ⟨m5, s5, hboard5, hagree5, hs5_pc, hs5_mem, hs5_a2, hs5_regs, hp5, hwalk5⟩ :=
    exec_body_s01 h hn3_lt (by omega) hboard4 hagree4 hs4_pc hs4_mem' hs4_t0 hs4_t6 hs4_a2 hs4_sp
  let w1 := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 n3 :=
    (hs5_regs 5#5 (by decide) (by decide) (by decide)).trans hs4_t0
  have hs5_t6 : s5.reg 31#5 = e.base + 224#64 :=
    (hs5_regs 31#5 (by decide) (by decide) (by decide)).trans hs4_t6
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 :=
    (hs5_regs 2#5 (by decide) (by decide) (by decide)).trans hs4_sp
  obtain ⟨m6, s6, hboard6, hagree6, hload6, hs6_pc, hs6_mem, hs6_a2, hs6_regs, hp6, hwalk6⟩ :=
    exec_body_s23 h hn3_lt (w1 := w1) (by simp [w1]) (by omega) hboard5 hagree5 hs5_pc hs5_mem
      hs5_t0 hs5_t6 hs5_a2 hs5_sp
  have hs6_a0 : s6.reg 10#5 = BitVec.ofNat 64 (a.bytes + (off + 3)) :=
    (hs6_regs 10#5 (by decide) (by decide) (by decide)).trans
      ((hs5_regs 10#5 (by decide) (by decide) (by decide)).trans hs4_a0)
  have hs6_a1 : s6.reg 11#5 = BitVec.ofNat 64 (a.n - (off + 3)) := by
    rw [hs6_regs 11#5 (by decide) (by decide) (by decide),
      hs5_regs 11#5 (by decide) (by decide) (by decide), hs4_a1, Nat.sub_sub]
  have hs6_t6 : s6.reg 31#5 = e.base + 224#64 :=
    (hs6_regs 31#5 (by decide) (by decide) (by decide)).trans hs5_t6
  refine ⟨m6, s6, hboard6, hagree6, hload6, hs6_pc, ?_, hs6_a0, hs6_a1, ?_, hs6_t6,
    preservesGprs_trans hp2 (preservesGprs_trans hp3 (preservesGprs_trans hp4 (preservesGprs_trans hp5 hp6))), ?_⟩
  · simpa [w1, bs4, List.append_assoc] using hs6_mem
  · simpa [hwlen] using hs6_a2
  · intro mf sf evs hrest
    have hfull := hwalk2 _ _ _ (hwalk3 _ _ _ (hwalk4 _ _ _ (hwalk5 _ _ _ (hwalk6 _ _ _ hrest))))
    simpa only [bodyEvents, hwlen, List.append_assoc, List.cons_append, List.nil_append] using hfull

/-! ## Tail execution (`0x08 -> 0x7c .. 0xd8 -> return`) -/

private theorem exec_tail_0 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {written : List (BitVec 8)}
    (hwlen : written.length ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x7c#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha1 : s0.reg 11#5 = 0#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5) :
    ∃ m2 s2,
      ScalarBoard m2 ∧ StateAgrees m2 s2 ∧
      s2.pc = e.cpu.reg 1#5 ∧
      s2.mem = s0.mem ∧
      s2.reg 12#5 = s0.reg 12#5 ∧
      PreservesGprs s0 s2 ∧
      ExecWalk m0 s0 m2 s2
        [evNoAccess (e.base + 0x7c#64) (e.cpu.reg 2#5),
         evNoAccess (e.base + 0xd8#64) (e.cpu.reg 2#5)] := by
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by rw [hmem0]; exact runEnv_codeLoaded h written hwlen
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_c_beqz hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0xcdb1 m0 hboard0.misa)
  rw [cpuStep_c_beqz] at hagree1
  let s1 : CPU := { s0 with pc := if s0.reg (cregReg (.Cregidx 3#3)) = 0#64 then
      s0.pc + ((46#8 : BitVec 8) +++ 0#1).signExtend 64 else (cpuAdvance s0 2).pc }
  have hcreg11 : cregReg (.Cregidx 3#3) = 11#5 := rfl
  have hs1_pc : s1.pc = e.base + 0xd8#64 := by
    dsimp only [s1]; rw [hcreg11, ha1]; simp only [↓reduceIte, hpc0, BitVec.add_assoc]; congr 1
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := hra
  have hs1_ra2 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_ra]; exact h.hadm.raEven
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hsp
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_c_jr hboard1 hagree1 hplaced hbase2 hs1_load hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) hs1_ra2 (dec_0x8082 m1 hboard1.misa)
  rw [cpuStep_c_jr] at hagree2
  let s2 : CPU := { s1 with pc := s1.reg 1#5 }
  have hev0 : mkEvent s0 (.Make_instruction_C (.C_BEQZ (46#8, .Cregidx 3#3))) =
      evNoAccess (e.base + 0x7c#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
  have hev1 : mkEvent s1 (.Make_instruction_C (.C_JR (.Regidx 1#5))) =
      evNoAccess (e.base + 0xd8#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs1_pc, hs1_sp]
  have hp1 : PreservesGprs s0 s1 := preservesGprs_pc _
  have hp2 : PreservesGprs s1 s2 := preservesGprs_pc _
  refine ⟨m2, s2, hboard2, hagree2, hs1_ra, hs1_mem, rfl, preservesGprs_trans hp1 hp2, ?_⟩
  exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0 (ExecWalk.last_eq hstep1 rfl rfl hagree2 hev1)

private theorem exec_tail_head {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off rem : Nat} {written : List (BitVec 8)}
    (hoff1 : off + 1 ≤ a.n) (hrem_nz : rem ≠ 0) (hrem_lt : rem < 2 ^ 64)
    (hwlen : written.length ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x7c#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 rem)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    ∃ m5 s5,
      ScalarBoard m5 ∧ StateAgrees m5 s5 ∧ CodeLoaded e.base s5.mem ∧
      s5.pc = (if rem < 2 then e.base + 0x94#64 else e.base + 0x8a#64) ∧
      s5.mem = s0.mem ∧
      s5.reg 5#5 = BitVec.ofNat 64 (b0 * 2 ^ 16) ∧
      (∀ r, r ≠ 5#5 → r ≠ 6#5 → s5.reg r = s0.reg r) ∧
      PreservesGprs s0 s5 ∧
      ∀ mf sf evs, ExecWalk m5 s5 mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x7c#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x7e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off)),
            evNoAccess (e.base + 0x82#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x84#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x86#64) (e.cpu.reg 2#5)] ++ evs) := by
  intro b0
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by rw [hmem0]; exact runEnv_codeLoaded h written hwlen
  obtain ⟨hr0_val, hr0_win⟩ := runEnv_read_src h written hwlen off (by omega)
  -- 0x7c: c.beqz a1, +92 (not taken)
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_c_beqz hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0xcdb1 m0 hboard0.misa)
  rw [cpuStep_c_beqz] at hagree1
  let s1 : CPU := { s0 with pc := if s0.reg (cregReg (.Cregidx 3#3)) = 0#64 then
      s0.pc + ((46#8 : BitVec 8) +++ 0#1).signExtend 64 else (cpuAdvance s0 2).pc }
  have hne0 : s0.reg (cregReg (.Cregidx 3#3)) ≠ 0#64 := by
    change s0.reg 11#5 ≠ 0#64
    rw [ha1]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at this
    exact hrem_nz this
  have hs1_pc : s1.pc = e.base + 0x7e#64 := by
    dsimp only [s1, cpuAdvance]; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne0), hpc0, bv_addr_step]
  have hs1_mem : s1.mem = s0.mem := by simp [s1]
  have hs1_a0 : s1.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := ha0
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hsp
  -- 0x7e: lbu t0, 0(a0)
  have hwin0 : RAMWindow (s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 := by
    simpa [hs1_a0] using hr0_win
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_lbu hboard1 hagree1 hplaced hbase2 (by rw [hs1_mem]; exact hload0) hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) hwin0 (dec_0x00054283 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_lbu] at hagree2
  let s2 := cpuPut (cpuAdvance s1 4) 5#5 ((s1.mem (s1.reg 10#5 + (0#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs2_pc : s2.pc = e.base + 0x82#64 := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = s0.mem := by simp [s2, hs1_mem]
  have hs2_t0 : s2.reg 5#5 = (m (BitVec.ofNat 64 (a.bytes + off))).zeroExtend 64 := by
    dsimp only [s2]
    rw [cpuPut_reg_same _ 4 5#5 _ (by decide), hs1_a0,
      show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs1_mem, hmem0, hr0_val]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 4 5#5 2#5 _ (by decide), hs1_sp]
  -- 0x82: c.slli t0, 16
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_c_slli hboard2 hagree2 hplaced hbase2 (by rw [hs2_mem]; exact hload0) hs2_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x02c2 m2 hboard2.misa)
  rw [cpuStep_c_slli] at hagree3
  let s3 := cpuPut (cpuAdvance s2 2) 5#5 (s2.reg 5#5 <<< (16#6 : BitVec 6).toNat)
  have hs3_pc : s3.pc = e.base + 0x84#64 := by simp [s3, cpuPut, cpuAdvance, hs2_pc, bv_addr_step]
  have hs3_mem : s3.mem = s0.mem := by simp [s3, hs2_mem]
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (b0 * 2 ^ 16) := by
    dsimp only [s3]; rw [cpuPut_reg_same _ 2 5#5 _ (by decide), hs2_t0]; exact pack8_64_eq _
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s3]; rw [cpuPut_reg_ne _ 2 5#5 2#5 _ (by decide), hs2_sp]
  -- 0x84: c.li t1, 2
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_c_li hboard3 hagree3 hplaced hbase2 (by rw [hs3_mem]; exact hload0) hs3_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x4309 m3 hboard3.misa)
  rw [cpuStep_c_li] at hagree4
  let s4 := cpuPut (cpuAdvance s3 2) 6#5 ((2#6 : BitVec 6).signExtend 64)
  have hs4_pc : s4.pc = e.base + 0x86#64 := by simp [s4, cpuPut, cpuAdvance, hs3_pc, bv_addr_step]
  have hs4_mem : s4.mem = s0.mem := by simp [s4, hs3_mem]
  have hs4_t1 : s4.reg 6#5 = 2#64 := by dsimp only [s4]; rw [cpuPut_reg_same _ 2 6#5 _ (by decide)]; rfl
  have hs4_a1 : s4.reg 11#5 = BitVec.ofNat 64 rem := by
    dsimp only [s4, s3, s2]
    rw [cpuPut_reg_ne _ 2 6#5 11#5 _ (by decide), cpuPut_reg_ne _ 2 5#5 11#5 _ (by decide),
      cpuPut_reg_ne _ 4 5#5 11#5 _ (by decide)]
    exact ha1
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s4]; rw [cpuPut_reg_ne _ 2 6#5 2#5 _ (by decide), hs3_sp]
  -- 0x86: bltu a1, t1, +14
  obtain ⟨m5, hstep4, hboard5, hagree5⟩ :=
    step_bltu hboard4 hagree4 hplaced hbase2 (by rw [hs4_mem]; exact hload0) hs4_pc (by decide) (by decide)
      (by rfl) (by rfl) (by decide) (dec_0x0065e763 m4 hboard4.privilege hboard4.security)
  rw [cpuStep_bltu] at hagree5
  let s5 : CPU := { s4 with pc := if s4.reg 11#5 < s4.reg 6#5 then
      s4.pc + (14#13 : BitVec 13).signExtend 64 else (cpuAdvance s4 4).pc }
  have hlt_iff : (s4.reg 11#5 < s4.reg 6#5) ↔ rem < 2 := by
    rw [hs4_a1, hs4_t1, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]
  have hs5_pc : s5.pc = (if rem < 2 then e.base + 0x94#64 else e.base + 0x8a#64) := by
    dsimp only [s5, cpuAdvance]
    rw [hs4_pc]
    by_cases hlt : rem < 2
    · have hlt' : s4.reg 11#5 < s4.reg 6#5 := hlt_iff.mpr hlt
      simp only [hlt, ↓reduceIte, hlt', BitVec.add_assoc]; congr 1
    · have hlt' : ¬(s4.reg 11#5 < s4.reg 6#5) := mt hlt_iff.mp hlt
      simp only [hlt, ↓reduceIte, hlt', bv_addr_step]
  have hp1 : PreservesGprs s0 s1 := preservesGprs_pc _
  have hp2 : PreservesGprs s1 s2 := preservesGprs_put (Or.inl rfl)
  have hp3 : PreservesGprs s2 s3 := preservesGprs_put (Or.inl rfl)
  have hp4 : PreservesGprs s3 s4 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp5 : PreservesGprs s4 s5 := preservesGprs_pc _
  refine ⟨m5, s5, hboard5, hagree5, by dsimp [s5]; rw [hs4_mem]; exact hload0, hs5_pc, hs4_mem,
    by change s4.reg 5#5 = _; dsimp only [s4]; rw [cpuPut_reg_ne _ 2 6#5 5#5 _ (by decide), hs3_t0],
    ?_, preservesGprs_trans hp1 (preservesGprs_trans hp2 (preservesGprs_trans hp3 (preservesGprs_trans hp4 hp5))), ?_⟩
  · intro r hr5 hr6
    change s4.reg r = s0.reg r
    dsimp only [s4, s3, s2]
    rw [cpuPut_reg_ne _ 2 6#5 r _ hr6, cpuPut_reg_ne _ 2 5#5 r _ hr5, cpuPut_reg_ne _ 4 5#5 r _ hr5]
    rfl
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_C (.C_BEQZ (46#8, .Cregidx 3#3))) =
        evNoAccess (e.base + 0x7c#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev1 : mkEvent s1 (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, true, 1))) =
        evLoad (e.base + 0x7e#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off)) := by
      rw [mkEvent_lbu, hs1_pc, hs1_sp, hs1_a0]; simp [evLoad]
    have hev2 : mkEvent s2 (.Make_instruction_C (.C_SLLI (16#6, .Regidx 5#5))) =
        evNoAccess (e.base + 0x82#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs2_pc, hs2_sp]
    have hev3 : mkEvent s3 (.Make_instruction_C (.C_LI (2#6, .Regidx 6#5))) =
        evNoAccess (e.base + 0x84#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs3_pc, hs3_sp]
    have hev4 : mkEvent s4 (.Make_instruction_B (.BTYPE (14#13, .Regidx 6#5, .Regidx 11#5, .BLTU))) =
        evNoAccess (e.base + 0x86#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs4_pc, hs4_sp]
    exact ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0
      (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1
        (ExecWalk.step_eq hstep2 rfl rfl hagree3 hev2
          (ExecWalk.step_eq hstep3 rfl rfl hagree4 hev3
            (ExecWalk.step_eq hstep4 rfl rfl hagree5 hev4 hrest))))

private theorem exec_tail_pair {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {n3 rem : Nat} (hn3 : n3 < 2 ^ 24)
    (hrem_lt : rem < 2 ^ 64) {written : List (BitVec 8)} (hwlen : written.length + 2 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x94#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ht0 : s0.reg 5#5 = BitVec.ofNat 64 n3)
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 rem)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + written.length))
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5) :
    let wp := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
    ∃ m' s',
      ScalarBoard m' ∧ StateAgrees m' s' ∧ CodeLoaded e.base s'.mem ∧
      s'.pc = (if rem < 2 then e.base + 0xd8#64 else e.base + 0xc2#64) ∧
      s'.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) wp ∧
      s'.reg 12#5 = BitVec.ofNat 64 (a.out + (written.length + 2)) ∧
      (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 12#5 → s'.reg r = s0.reg r) ∧
      PreservesGprs s0 s' ∧
      ∀ mf sf evs, ExecWalk m' s' mf sf evs →
        ExecWalk m0 s0 mf sf
          ([evNoAccess (e.base + 0x94#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0x98#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0x9c#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 / 2 ^ 18)),
            evStore (e.base + 0xa0#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written.length)),
            evNoAccess (e.base + 0xa4#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0xa6#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0xaa#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0xae#64) (e.cpu.reg 2#5),
            evLoad (e.base + 0xb2#64) (e.cpu.reg 2#5) (e.base + 224#64 + BitVec.ofNat 64 (n3 / 2 ^ 12 % 64)),
            evStore (e.base + 0xb6#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.out + written.length) + 1#64),
            evNoAccess (e.base + 0xba#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0xbc#64) (e.cpu.reg 2#5),
            evNoAccess (e.base + 0xbe#64) (e.cpu.reg 2#5)] ++ evs) := by
  intro wp
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hload0 : CodeLoaded e.base s0.mem := by rw [hmem0]; exact runEnv_codeLoaded h written (by omega)
  have ⟨hs0_eq, hs0_lt⟩ := sextet0_64 hn3
  have ⟨hs1_eq, hs1_lt⟩ := sextet1_64 hn3
  -- 0x94: srli t1, t0, 18
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_srli hboard0 hagree0 hplaced hbase2 hload0 hpc0 (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0122d313 m0 hboard0.privilege hboard0.security)
  rw [cpuStep_srli] at hagree1
  let s1 := cpuPut (cpuAdvance s0 4) 6#5 (s0.reg 5#5 >>> (18#6 : BitVec 6).toNat)
  have hs1_pc : s1.pc = e.base + 0x98#64 := by simp [s1, cpuPut, cpuAdvance, hpc0, bv_addr_step]
  have hs1_mem : s1.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := by simp [s1, hmem0]
  have hs1_t1 : s1.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 18) := by
    dsimp only [s1]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), ht0]; exact hs0_eq
  have hs1_t6 : s1.reg 31#5 = e.base + 224#64 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), ht6]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), ha2]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s1]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hsp]
  -- 0x98..0xa4: emit sextet 0
  obtain ⟨m5, s5, hboard5, hagree5, hs5_pc, hs5_mem, hs5_a2, hs5_regs, hp5, hwalk5⟩ :=
    emit_sextet h (offAdd := 0x98) (offLbu := 0x9c) (offSb := 0xa0) (offAddi := 0xa4) (offNext := 0xa6)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard1 hagree1 hs1_pc hs1_mem (by omega) hs1_t6 hs1_t1 hs0_lt hs1_a2 hs1_sp
  let ws1 := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec]
  have hload5 : CodeLoaded e.base s5.mem := by rw [hs5_mem]; exact runEnv_codeLoaded h ws1 (by simp [ws1]; omega)
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 n3 := by
    rw [hs5_regs 5#5 (by decide) (by decide)]
    rw [show s1.reg 5#5 = s0.reg 5#5 from cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide), ht0]
  have hs5_t6 : s5.reg 31#5 = e.base + 224#64 := by rw [hs5_regs 31#5 (by decide) (by decide), hs1_t6]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_regs 2#5 (by decide) (by decide), hs1_sp]
  -- 0xa6: srli t1, t0, 12
  obtain ⟨m6, hstep5, hboard6, hagree6⟩ :=
    step_srli hboard5 hagree5 hplaced hbase2 hload5 hs5_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x00c2d313 m5 hboard5.privilege hboard5.security)
  rw [cpuStep_srli] at hagree6
  let s6 := cpuPut (cpuAdvance s5 4) 6#5 (s5.reg 5#5 >>> (12#6 : BitVec 6).toNat)
  have hs6_pc : s6.pc = e.base + 0xaa#64 := by simp [s6, cpuPut, cpuAdvance, hs5_pc, bv_addr_step]
  have hs6_mem : s6.mem = s5.mem := by simp [s6]
  have hs6_t1 : s6.reg 6#5 = BitVec.ofNat 64 n3 >>> 12 := by
    dsimp only [s6]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs5_t0]; rfl
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs5_sp]
  -- 0xaa: andi t1, t1, 63
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ :=
    step_andi hboard6 hagree6 hplaced hbase2 (by rw [hs6_mem]; exact hload5) hs6_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x03f37313 m6 hboard6.privilege hboard6.security)
  rw [cpuStep_andi] at hagree7
  let s7 := cpuPut (cpuAdvance s6 4) 6#5 (s6.reg 6#5 &&& (63#12 : BitVec 12).signExtend 64)
  have hs7_pc : s7.pc = e.base + 0xae#64 := by simp [s7, cpuPut, cpuAdvance, hs6_pc, bv_addr_step]
  have hs7_mem : s7.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) ws1 := by
    rw [show s7.mem = s6.mem from rfl, hs6_mem, hs5_mem]
  have hs7_t1 : s7.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 12 % 64) := by
    dsimp only [s7]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs6_t1,
      show (63#12 : BitVec 12).signExtend 64 = 63#64 from rfl]
    exact hs1_eq
  have hs7_t6 : s7.reg 31#5 = e.base + 224#64 := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), hs5_t6]
  have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (a.out + ws1.length) := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), hs5_a2]
    simp [ws1]
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs6_sp]
  -- 0xae..0xba: emit sextet 1
  obtain ⟨m11, s11, hboard11, hagree11, hs11_pc, hs11_mem, hs11_a2, hs11_regs, hp11, hwalk11⟩ :=
    emit_sextet h (offAdd := 0xae) (offLbu := 0xb2) (offSb := 0xb6) (offAddi := 0xba) (offNext := 0xbc)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard7 hagree7 hs7_pc hs7_mem (by simp [ws1]; omega) hs7_t6 hs7_t1 hs1_lt hs7_a2 hs7_sp
  have hload11 : CodeLoaded e.base s11.mem := by
    rw [hs11_mem]; exact runEnv_codeLoaded h _ (by simp [ws1]; omega)
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_regs 2#5 (by decide) (by decide), hs7_sp]
  have hs11_a1 : s11.reg 11#5 = BitVec.ofNat 64 rem := by
    rw [hs11_regs 11#5 (by decide) (by decide)]
    rw [show s7.reg 11#5 = s6.reg 11#5 from cpuPut_reg_ne _ 4 6#5 11#5 _ (by decide),
      show s6.reg 11#5 = s5.reg 11#5 from cpuPut_reg_ne _ 4 6#5 11#5 _ (by decide),
      hs5_regs 11#5 (by decide) (by decide)]
    rw [show s1.reg 11#5 = s0.reg 11#5 from cpuPut_reg_ne _ 4 6#5 11#5 _ (by decide), ha1]
  -- 0xbc: c.li t1, 2
  obtain ⟨m12, hstep11, hboard12, hagree12⟩ :=
    step_c_li hboard11 hagree11 hplaced hbase2 hload11 hs11_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x4309 m11 hboard11.misa)
  rw [cpuStep_c_li] at hagree12
  let s12 := cpuPut (cpuAdvance s11 2) 6#5 ((2#6 : BitVec 6).signExtend 64)
  have hs12_pc : s12.pc = e.base + 0xbe#64 := by simp [s12, cpuPut, cpuAdvance, hs11_pc, bv_addr_step]
  have hs12_mem : s12.mem = s11.mem := by simp [s12]
  have hs12_t1 : s12.reg 6#5 = 2#64 := by dsimp only [s12]; rw [cpuPut_reg_same _ 2 6#5 _ (by decide)]; rfl
  have hs12_a1 : s12.reg 11#5 = BitVec.ofNat 64 rem := by
    dsimp only [s12]; rw [cpuPut_reg_ne _ 2 6#5 11#5 _ (by decide), hs11_a1]
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s12]; rw [cpuPut_reg_ne _ 2 6#5 2#5 _ (by decide), hs11_sp]
  -- 0xbe: bltu a1, t1, +26
  obtain ⟨m13, hstep12, hboard13, hagree13⟩ :=
    step_bltu hboard12 hagree12 hplaced hbase2 (by rw [hs12_mem]; exact hload11) hs12_pc (by decide) (by decide)
      (by rfl) (by rfl) (by decide) (dec_0x0065ed63 m12 hboard12.privilege hboard12.security)
  rw [cpuStep_bltu] at hagree13
  let s13 : CPU := { s12 with pc := if s12.reg 11#5 < s12.reg 6#5 then
      s12.pc + (26#13 : BitVec 13).signExtend 64 else (cpuAdvance s12 4).pc }
  have hlt_iff : (s12.reg 11#5 < s12.reg 6#5) ↔ rem < 2 := by
    rw [hs12_a1, hs12_t1, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]
  have hs13_pc : s13.pc = (if rem < 2 then e.base + 0xd8#64 else e.base + 0xc2#64) := by
    dsimp only [s13, cpuAdvance]
    rw [hs12_pc]
    by_cases hlt : rem < 2
    · have hlt' : s12.reg 11#5 < s12.reg 6#5 := hlt_iff.mpr hlt
      simp only [hlt, ↓reduceIte, hlt', BitVec.add_assoc]; congr 1
    · have hlt' : ¬(s12.reg 11#5 < s12.reg 6#5) := mt hlt_iff.mp hlt
      simp only [hlt, ↓reduceIte, hlt', bv_addr_step]
  have hp0 : PreservesGprs s0 s1 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp6 : PreservesGprs s5 s6 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp7 : PreservesGprs s6 s7 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp12 : PreservesGprs s11 s12 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp13 : PreservesGprs s12 s13 := preservesGprs_pc _
  have hpall := preservesGprs_trans hp0 (preservesGprs_trans hp5 (preservesGprs_trans hp6
    (preservesGprs_trans hp7 (preservesGprs_trans hp11 (preservesGprs_trans hp12 hp13)))))
  refine ⟨m13, s13, hboard13, hagree13, by dsimp [s13]; rw [hs12_mem]; exact hload11, hs13_pc,
    by simpa [s13, hs12_mem, ws1, wp, List.append_assoc] using hs11_mem,
    by change s12.reg 12#5 = _; dsimp only [s12]; rw [cpuPut_reg_ne _ 2 6#5 12#5 _ (by decide), hs11_a2]; simp [ws1, Nat.add_assoc],
    ?_, hpall, ?_⟩
  · intro r hr6 hr7 hr12
    change s12.reg r = s0.reg r
    dsimp only [s12]; rw [cpuPut_reg_ne _ 2 6#5 r _ hr6, hs11_regs r hr7 hr12]
    rw [show s7.reg r = s6.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6,
      show s6.reg r = s5.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6,
      hs5_regs r hr7 hr12,
      show s1.reg r = s0.reg r from cpuPut_reg_ne _ 4 6#5 r _ hr6]
  · intro mf sf evs hrest
    have hev0 : mkEvent s0 (.Make_instruction_S (.SHIFTIOP (18#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
        evNoAccess (e.base + 0x94#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hpc0, hsp]
    have hev5 : mkEvent s5 (.Make_instruction_S (.SHIFTIOP (12#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
        evNoAccess (e.base + 0xa6#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs5_pc, hs5_sp]
    have hev6 : mkEvent s6 (.Make_instruction_I (.ITYPE (63#12, .Regidx 6#5, .Regidx 6#5, .ANDI))) =
        evNoAccess (e.base + 0xaa#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs6_pc, hs6_sp]
    have hev11 : mkEvent s11 (.Make_instruction_C (.C_LI (2#6, .Regidx 6#5))) =
        evNoAccess (e.base + 0xbc#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs11_pc, hs11_sp]
    have hev12 : mkEvent s12 (.Make_instruction_B (.BTYPE (26#13, .Regidx 6#5, .Regidx 11#5, .BLTU))) =
        evNoAccess (e.base + 0xbe#64) (e.cpu.reg 2#5) := by
      simp [mkEvent, instrAccesses, evNoAccess, hs12_pc, hs12_sp]
    have hw_len1 : ws1.length = written.length + 1 := by simp [ws1]
    have hstep_full := ExecWalk.step_eq hstep0 rfl rfl hagree1 hev0 (hwalk5 _ _ _
      (ExecWalk.step_eq hstep5 rfl rfl hagree6 hev5
        (ExecWalk.step_eq hstep6 rfl rfl hagree7 hev6 (hwalk11 _ _ _
          (ExecWalk.step_eq hstep11 rfl rfl hagree12 hev11
            (ExecWalk.step_eq hstep12 rfl rfl hagree13 hev12 hrest))))))
    simpa only [List.cons_append, List.append_assoc, List.nil_append, hw_len1, ← bv_ofNat_add, ← BitVec.add_assoc] using hstep_full

private theorem exec_tail_1 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off wOff : Nat} {written : List (BitVec 8)}
    (hoff1 : off + 1 = a.n) (hwlen : written.length = wOff) (hwfit : wOff + 2 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x7c#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = 1#64)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + wOff))
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5) :
    let n3 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16
    let bs := [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
    ∃ mf sf,
      ScalarBoard mf ∧ StateAgrees mf sf ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (written ++ bs) ∧
      sf.reg 12#5 = BitVec.ofNat 64 (a.out + (wOff + 2)) ∧
      PreservesGprs s0 sf ∧
      ExecWalk m0 s0 mf sf
        (tailEvents e.base (e.cpu.reg 2#5) m a.bytes off 1 a.out wOff).tail.tail := by
  intro n3 bs
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hn3_lt : n3 < 2 ^ 24 := by
    have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt; omega
  obtain ⟨m1, s1, hboard1, hagree1, _, hs1_pc, hs1_mem, hs1_t0, hs1_regs, hp1, hwalk1⟩ :=
    exec_tail_head h (rem := 1) (by omega) (by decide) (by decide) (by omega)
      hboard0 hagree0 hpc0 hmem0 ha0 ha1 hsp
  simp only [show (1 : Nat) < 2 by decide, ite_true] at hs1_pc
  have hs1_mem' : s1.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := hs1_mem.trans hmem0
  have hs1_a1 : s1.reg 11#5 = BitVec.ofNat 64 1 := (hs1_regs 11#5 (by decide) (by decide)).trans ha1
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    rw [hwlen]; exact (hs1_regs 12#5 (by decide) (by decide)).trans ha2
  have hs1_t6 : s1.reg 31#5 = e.base + 224#64 := (hs1_regs 31#5 (by decide) (by decide)).trans ht6
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := (hs1_regs 2#5 (by decide) (by decide)).trans hsp
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := (hs1_regs 1#5 (by decide) (by decide)).trans hra
  obtain ⟨m2, s2, hboard2, hagree2, hload2, hs2_pc, hs2_mem, hs2_a2, hs2_regs, hp2, hwalk2⟩ :=
    exec_tail_pair h hn3_lt (by decide) (by omega) hboard1 hagree1 hs1_pc hs1_mem' hs1_t0 hs1_a1 hs1_a2 hs1_t6 hs1_sp
  simp only [show (1 : Nat) < 2 by decide, ite_true] at hs2_pc
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := (hs2_regs 1#5 (by decide) (by decide) (by decide)).trans hs1_ra
  have hs2_ra2 : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_ra]; exact h.hadm.raEven
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := (hs2_regs 2#5 (by decide) (by decide) (by decide)).trans hs1_sp
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_c_jr hboard2 hagree2 hplaced hbase2 hload2 hs2_pc (by decide) (by decide)
      (by rfl) (by rfl) hs2_ra2 (dec_0x8082 m2 hboard2.misa)
  rw [cpuStep_c_jr] at hagree3
  let s3 : CPU := { s2 with pc := s2.reg 1#5 }
  have hev2 : mkEvent s2 (.Make_instruction_C (.C_JR (.Regidx 1#5))) =
      evNoAccess (e.base + 0xd8#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs2_pc, hs2_sp]
  have hp3 : PreservesGprs s2 s3 := preservesGprs_pc _
  refine ⟨m3, s3, hboard3, hagree3, hs2_ra,
    by simp [s3, hs2_mem, bs],
    by change s2.reg 12#5 = _; simpa [hwlen] using hs2_a2,
    preservesGprs_trans hp1 (preservesGprs_trans hp2 hp3), ?_⟩
  have hwalk_end := hwalk1 _ _ _ (hwalk2 _ _ _ (ExecWalk.last_eq (s' := s3) hstep2 rfl rfl hagree3 hev2))
  simpa only [tailEvents, hwlen, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
    List.cons_append, List.append_assoc, List.nil_append, List.tail_cons] using hwalk_end

private theorem exec_tail_2 {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off wOff : Nat} {written : List (BitVec 8)}
    (hoff2 : off + 2 = a.n) (hwlen : written.length = wOff) (hwfit : wOff + 3 ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0)
    (hpc0 : s0.pc = e.base + 0x7c#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = 2#64)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + wOff))
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5) :
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8
    let bs := [(sextetByte (n3 / 2 ^ 18)).toBitVec,
               (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec,
               (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec]
    ∃ mf sf,
      ScalarBoard mf ∧ StateAgrees mf sf ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (written ++ bs) ∧
      sf.reg 12#5 = BitVec.ofNat 64 (a.out + (wOff + 3)) ∧
      PreservesGprs s0 sf ∧
      ExecWalk m0 s0 mf sf
        (tailEvents e.base (e.cpu.reg 2#5) m a.bytes off 2 a.out wOff).tail.tail := by
  intro b0 b1 n3 bs
  have hplaced := runEnv_placed h
  have hbase2 := runEnv_base2 h
  have hn3_lt : n3 < 2 ^ 24 := by
    have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt
    have hb1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).isLt
    omega
  obtain ⟨m1, s1, hboard1, hagree1, hload1, hs1_pc, hs1_mem, hs1_t0, hs1_regs, hp1, hwalk1⟩ :=
    exec_tail_head h (rem := 2) (by omega) (by decide) (by decide) (by omega)
      hboard0 hagree0 hpc0 hmem0 ha0 ha1 hsp
  simp only [show ¬((2 : Nat) < 2) by decide, ite_false] at hs1_pc
  have hs1_mem' : s1.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := hs1_mem.trans hmem0
  have hs1_a0 : s1.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := (hs1_regs 10#5 (by decide) (by decide)).trans ha0
  have hs1_a1 : s1.reg 11#5 = BitVec.ofNat 64 2 := (hs1_regs 11#5 (by decide) (by decide)).trans ha1
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    rw [hwlen]; exact (hs1_regs 12#5 (by decide) (by decide)).trans ha2
  have hs1_t6 : s1.reg 31#5 = e.base + 224#64 := (hs1_regs 31#5 (by decide) (by decide)).trans ht6
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := (hs1_regs 2#5 (by decide) (by decide)).trans hsp
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := (hs1_regs 1#5 (by decide) (by decide)).trans hra
  -- 0x8a..0x90: lbu t1, 1(a0); c.slli t1, 8; or t0, t0, t1
  obtain ⟨hr1_val, hr1_win⟩ := runEnv_read_src h written (by omega) (off + 1) (by omega)
  have haddr1 : BitVec.ofNat 64 (a.bytes + off) + (1#12 : BitVec 12).signExtend 64 =
      BitVec.ofNat 64 (a.bytes + (off + 1)) := by
    rw [show (1#12 : BitVec 12).signExtend 64 = 1#64 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hwin1 : RAMWindow (s1.reg 10#5 + (1#12 : BitVec 12).signExtend 64) 1 := by
    rw [hs1_a0, haddr1]; exact hr1_win
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_lbu hboard1 hagree1 hplaced hbase2 hload1 hs1_pc (by decide) (by decide)
      (by rfl) (by rfl) hwin1 (dec_0x00154303 m1 hboard1.privilege hboard1.security)
  rw [cpuStep_lbu] at hagree2
  let s2 := cpuPut (cpuAdvance s1 4) 6#5 ((s1.mem (s1.reg 10#5 + (1#12 : BitVec 12).signExtend 64)).zeroExtend 64)
  have hs2_pc : s2.pc = e.base + 0x8e#64 := by simp [s2, cpuPut, cpuAdvance, hs1_pc, bv_addr_step]
  have hs2_mem : s2.mem = s1.mem := by simp [s2]
  have hs2_t1 : s2.reg 6#5 = (m (BitVec.ofNat 64 (a.bytes + off + 1))).zeroExtend 64 := by
    dsimp only [s2]
    rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs1_a0, haddr1, hs1_mem',
      hr1_val, show a.bytes + (off + 1) = a.bytes + off + 1 by omega]
  have hs2_t0 : s2.reg 5#5 = s1.reg 5#5 := by dsimp only [s2]; exact cpuPut_reg_ne _ 4 6#5 5#5 _ (by decide)
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s2]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs1_sp]
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_c_slli hboard2 hagree2 hplaced hbase2 (by rw [hs2_mem]; exact hload1) hs2_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0322 m2 hboard2.misa)
  rw [cpuStep_c_slli] at hagree3
  let s3 := cpuPut (cpuAdvance s2 2) 6#5 (s2.reg 6#5 <<< (8#6 : BitVec 6).toNat)
  have hs3_pc : s3.pc = e.base + 0x90#64 := by simp [s3, cpuPut, cpuAdvance, hs2_pc, bv_addr_step]
  have hs3_mem : s3.mem = s1.mem := by simp [s3, hs2_mem]
  have hs3_t1 : s3.reg 6#5 = (m (BitVec.ofNat 64 (a.bytes + off + 1))).zeroExtend 64 <<< 8 := by
    dsimp only [s3]; rw [cpuPut_reg_same _ 2 6#5 _ (by decide), hs2_t1]; rfl
  have hs3_t0 : s3.reg 5#5 = s1.reg 5#5 := by dsimp only [s3]; rw [cpuPut_reg_ne _ 2 6#5 5#5 _ (by decide), hs2_t0]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s3]; rw [cpuPut_reg_ne _ 2 6#5 2#5 _ (by decide), hs2_sp]
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_or hboard3 hagree3 hplaced hbase2 (by rw [hs3_mem]; exact hload1) hs3_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0062e2b3 m3 hboard3.privilege hboard3.security)
  rw [cpuStep_or] at hagree4
  let s4 := cpuPut (cpuAdvance s3 4) 5#5 (s3.reg 5#5 ||| s3.reg 6#5)
  have hs4_pc : s4.pc = e.base + 0x94#64 := by simp [s4, cpuPut, cpuAdvance, hs3_pc, bv_addr_step]
  have hs4_mem : s4.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := by
    simp [s4, hs3_mem, hs1_mem']
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 n3 := by
    dsimp only [s4]; rw [cpuPut_reg_same _ 4 5#5 _ (by decide), hs3_t0, hs1_t0, hs3_t1, ← pack8_64_eq]
    exact pack16_64_eq _ _
  have hs4_a1 : s4.reg 11#5 = BitVec.ofNat 64 2 := by
    dsimp only [s4, s3, s2]
    rw [cpuPut_reg_ne _ 4 5#5 11#5 _ (by decide), cpuPut_reg_ne _ 2 6#5 11#5 _ (by decide),
      cpuPut_reg_ne _ 4 6#5 11#5 _ (by decide), hs1_a1]
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (a.out + written.length) := by
    dsimp only [s4, s3, s2]
    rw [cpuPut_reg_ne _ 4 5#5 12#5 _ (by decide), cpuPut_reg_ne _ 2 6#5 12#5 _ (by decide),
      cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), hs1_a2]
  have hs4_t6 : s4.reg 31#5 = e.base + 224#64 := by
    dsimp only [s4, s3, s2]
    rw [cpuPut_reg_ne _ 4 5#5 31#5 _ (by decide), cpuPut_reg_ne _ 2 6#5 31#5 _ (by decide),
      cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), hs1_t6]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s4]; rw [cpuPut_reg_ne _ 4 5#5 2#5 _ (by decide), hs3_sp]
  -- 0x94..0xbe: pair of sextets
  obtain ⟨m5, s5, hboard5, hagree5, hload5, hs5_pc, hs5_mem, hs5_a2, hs5_regs, hp5, hwalk5⟩ :=
    exec_tail_pair h hn3_lt (by decide) (by omega) hboard4 hagree4 hs4_pc hs4_mem hs4_t0 hs4_a1 hs4_a2 hs4_t6 hs4_sp
  simp only [show ¬((2 : Nat) < 2) by decide, ite_false] at hs5_pc
  let wp := written ++ [(sextetByte (n3 / 2 ^ 18)).toBitVec, (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec]
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 n3 :=
    (hs5_regs 5#5 (by decide) (by decide) (by decide)).trans hs4_t0
  have hs5_t6 : s5.reg 31#5 = e.base + 224#64 :=
    (hs5_regs 31#5 (by decide) (by decide) (by decide)).trans hs4_t6
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 :=
    (hs5_regs 2#5 (by decide) (by decide) (by decide)).trans hs4_sp
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_regs 1#5 (by decide) (by decide) (by decide)]
    rw [show s4.reg 1#5 = s3.reg 1#5 from cpuPut_reg_ne _ 4 5#5 1#5 _ (by decide),
      show s3.reg 1#5 = s2.reg 1#5 from cpuPut_reg_ne _ 2 6#5 1#5 _ (by decide),
      show s2.reg 1#5 = s1.reg 1#5 from cpuPut_reg_ne _ 4 6#5 1#5 _ (by decide), hs1_ra]
  -- 0xc2: srli t1, t0, 6; 0xc6: andi t1, t1, 63; 0xca..0xd6: emit sextet 2; 0xd8: c.jr ra
  have ⟨hs2_eq, hs2_lt⟩ := sextet2_64 hn3_lt
  obtain ⟨m6, hstep5, hboard6, hagree6⟩ :=
    step_srli hboard5 hagree5 hplaced hbase2 hload5 hs5_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x0062d313 m5 hboard5.privilege hboard5.security)
  rw [cpuStep_srli] at hagree6
  let s6 := cpuPut (cpuAdvance s5 4) 6#5 (s5.reg 5#5 >>> (6#6 : BitVec 6).toNat)
  have hs6_pc : s6.pc = e.base + 0xc6#64 := by simp [s6, cpuPut, cpuAdvance, hs5_pc, bv_addr_step]
  have hs6_mem : s6.mem = s5.mem := by simp [s6]
  have hs6_t1 : s6.reg 6#5 = BitVec.ofNat 64 n3 >>> 6 := by
    dsimp only [s6]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs5_t0]; rfl
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs5_sp]
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ :=
    step_andi hboard6 hagree6 hplaced hbase2 (by rw [hs6_mem]; exact hload5) hs6_pc (by decide) (by decide)
      (by rfl) (by rfl) (dec_0x03f37313 m6 hboard6.privilege hboard6.security)
  rw [cpuStep_andi] at hagree7
  let s7 := cpuPut (cpuAdvance s6 4) 6#5 (s6.reg 6#5 &&& (63#12 : BitVec 12).signExtend 64)
  have hs7_pc : s7.pc = e.base + 0xca#64 := by simp [s7, cpuPut, cpuAdvance, hs6_pc, bv_addr_step]
  have hs7_mem : s7.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) wp := by
    rw [show s7.mem = s6.mem from rfl, hs6_mem, hs5_mem]
  have hs7_t1 : s7.reg 6#5 = BitVec.ofNat 64 (n3 / 2 ^ 6 % 64) := by
    dsimp only [s7]; rw [cpuPut_reg_same _ 4 6#5 _ (by decide), hs6_t1,
      show (63#12 : BitVec 12).signExtend 64 = 63#64 from rfl]
    exact hs2_eq
  have hs7_t6 : s7.reg 31#5 = e.base + 224#64 := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 31#5 _ (by decide), hs5_t6]
  have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (a.out + wp.length) := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 12#5 _ (by decide), hs5_a2]
    simp [wp]
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne _ 4 6#5 2#5 _ (by decide), hs6_sp]
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s7, s6]
    rw [cpuPut_reg_ne _ 4 6#5 1#5 _ (by decide), cpuPut_reg_ne _ 4 6#5 1#5 _ (by decide), hs5_ra]
  obtain ⟨m11, s11, hboard11, hagree11, hs11_pc, hs11_mem, hs11_a2, hs11_regs, hp11, hwalk11⟩ :=
    emit_sextet h (offAdd := 0xca) (offLbu := 0xce) (offSb := 0xd2) (offAddi := 0xd6) (offNext := 0xd8)
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      hboard7 hagree7 hs7_pc hs7_mem (by simp [wp]; omega) hs7_t6 hs7_t1 hs2_lt hs7_a2 hs7_sp
  have hload11 : CodeLoaded e.base s11.mem := by
    rw [hs11_mem]; exact runEnv_codeLoaded h _ (by simp [wp]; omega)
  have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := (hs11_regs 1#5 (by decide) (by decide)).trans hs7_ra
  have hs11_ra2 : (s11.reg 1#5).toNat % 2 = 0 := by rw [hs11_ra]; exact h.hadm.raEven
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := (hs11_regs 2#5 (by decide) (by decide)).trans hs7_sp
  obtain ⟨m12, hstep11, hboard12, hagree12⟩ :=
    step_c_jr hboard11 hagree11 hplaced hbase2 hload11 hs11_pc (by decide) (by decide)
      (by rfl) (by rfl) hs11_ra2 (dec_0x8082 m11 hboard11.misa)
  rw [cpuStep_c_jr] at hagree12
  let s12 : CPU := { s11 with pc := s11.reg 1#5 }
  have hev1 : mkEvent s1 (.Make_instruction_L (.LOAD (1#12, .Regidx 10#5, .Regidx 6#5, true, 1))) =
      evLoad (e.base + 0x8a#64) (e.cpu.reg 2#5) (BitVec.ofNat 64 (a.bytes + off) + 1#64) := by
    rw [mkEvent_lbu, hs1_pc, hs1_sp, hs1_a0]; rfl
  have hev2 : mkEvent s2 (.Make_instruction_C (.C_SLLI (8#6, .Regidx 6#5))) =
      evNoAccess (e.base + 0x8e#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs2_pc, hs2_sp]
  have hev3 : mkEvent s3 (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR))) =
      evNoAccess (e.base + 0x90#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs3_pc, hs3_sp]
  have hev5 : mkEvent s5 (.Make_instruction_S (.SHIFTIOP (6#6, .Regidx 5#5, .Regidx 6#5, .SRLI))) =
      evNoAccess (e.base + 0xc2#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs5_pc, hs5_sp]
  have hev6 : mkEvent s6 (.Make_instruction_I (.ITYPE (63#12, .Regidx 6#5, .Regidx 6#5, .ANDI))) =
      evNoAccess (e.base + 0xc6#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs6_pc, hs6_sp]
  have hev11 : mkEvent s11 (.Make_instruction_C (.C_JR (.Regidx 1#5))) =
      evNoAccess (e.base + 0xd8#64) (e.cpu.reg 2#5) := by
    simp [mkEvent, instrAccesses, evNoAccess, hs11_pc, hs11_sp]
  have hp_lbu : PreservesGprs s1 s2 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp_slli : PreservesGprs s2 s3 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp_or : PreservesGprs s3 s4 := preservesGprs_put (Or.inl rfl)
  have hp_srli : PreservesGprs s5 s6 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp_andi : PreservesGprs s6 s7 := preservesGprs_put (Or.inr (Or.inl rfl))
  have hp_jr : PreservesGprs s11 s12 := preservesGprs_pc _
  have hpall := preservesGprs_trans hp1 (preservesGprs_trans hp_lbu (preservesGprs_trans hp_slli
    (preservesGprs_trans hp_or (preservesGprs_trans hp5 (preservesGprs_trans hp_srli
      (preservesGprs_trans hp_andi (preservesGprs_trans hp11 hp_jr)))))))
  refine ⟨m12, s12, hboard12, hagree12, hs11_ra,
    by simpa [s12, wp, bs, List.append_assoc] using hs11_mem,
    by change s11.reg 12#5 = _; simpa [wp, hwlen, Nat.add_assoc] using hs11_a2,
    hpall, ?_⟩
  have hw_lenp : wp.length = written.length + 2 := by simp [wp]
  have hwalk_end := hwalk1 _ _ _ (ExecWalk.step_eq hstep1 rfl rfl hagree2 hev1
    (ExecWalk.step_eq hstep2 rfl rfl hagree3 hev2
      (ExecWalk.step_eq hstep3 rfl rfl hagree4 hev3 (hwalk5 _ _ _
        (ExecWalk.step_eq hstep5 rfl rfl hagree6 hev5
          (ExecWalk.step_eq hstep6 rfl rfl hagree7 hev6 (hwalk11 _ _ _
            (ExecWalk.last_eq (s' := s12) hstep11 rfl rfl hagree12 hev11))))))))
  have ha2_3 : BitVec.ofNat 64 (a.out + wp.length) = BitVec.ofNat 64 (a.out + wOff) + 2#64 := by
    rw [hw_lenp, hwlen, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add, Nat.add_assoc]
  rw [hwlen, ha2_3] at hwalk_end
  simpa only [tailEvents, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    ite_false, List.cons_append, List.append_assoc, List.nil_append, List.tail_cons] using hwalk_end

theorem exec_tail {e m a} (h : RunEnv e m a)
    {m0 : SailMachine} {s0 : CPU} {off wOff : Nat} {written : List (BitVec 8)}
    (hrem : a.n - off < 3) (hoff : off ≤ a.n)
    (hwlen : written.length = wOff) (hwfit : wOff + encodedLen (a.n - off) ≤ encodedLen a.n)
    (hboard0 : ScalarBoard m0) (hagree0 : StateAgrees m0 s0) (hload0 : CodeLoaded e.base s0.mem)
    (hpc0 : s0.pc = e.base + 0x08#64)
    (hmem0 : s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written)
    (ha0 : s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off))
    (ha1 : s0.reg 11#5 = BitVec.ofNat 64 (a.n - off))
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 (a.out + wOff))
    (ht6 : s0.reg 31#5 = e.base + 224#64)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5) :
    ∃ mf sf,
      ScalarBoard mf ∧ StateAgrees mf sf ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out)
        (written ++ bvEncodeRange m (a.bytes + off) (a.n - off)) ∧
      sf.reg 12#5 = BitVec.ofNat 64 (a.out + (wOff + encodedLen (a.n - off))) ∧
      PreservesGprs s0 sf ∧
      ExecWalk m0 s0 mf sf (tailEvents e.base (e.cpu.reg 2#5) m a.bytes off (a.n - off) a.out wOff) := by
  have hn_lt := runEnv_n_lt h
  have hrem_lt : a.n - off < 2 ^ 64 := by omega
  obtain ⟨m2, s2, hboard2, hagree2, hload2, hs2_pc, hs2_mem, hs2_regs, hp2, hwalk2⟩ :=
    exec_loop_check h hrem_lt hboard0 hagree0 hload0 hpc0 ha1 hsp
  simp only [hrem, ite_true] at hs2_pc
  have hs2_mem' : s2.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written := hs2_mem.trans hmem0
  have hs2_a0 : s2.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) := (hs2_regs 10#5 (by decide)).trans ha0
  have hs2_a1 : s2.reg 11#5 = BitVec.ofNat 64 (a.n - off) := (hs2_regs 11#5 (by decide)).trans ha1
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (a.out + wOff) := (hs2_regs 12#5 (by decide)).trans ha2
  have hs2_t6 : s2.reg 31#5 = e.base + 224#64 := (hs2_regs 31#5 (by decide)).trans ht6
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := (hs2_regs 2#5 (by decide)).trans hsp
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := (hs2_regs 1#5 (by decide)).trans hra
  rcases (show a.n - off = 0 ∨ a.n - off = 1 ∨ a.n - off = 2 by omega) with hz | h1 | h2
  · rw [hz] at hs2_a1 hwfit ⊢
    obtain ⟨mf, sf, hbf, hagf, hpcf, hmemf, ha2f, hpf, hwf⟩ :=
      exec_tail_0 h (by omega) hboard2 hagree2 hs2_pc hs2_mem' hs2_a1 hs2_sp hs2_ra
    refine ⟨mf, sf, hbf, hagf, hpcf, ?_, ?_, preservesGprs_trans hp2 hpf, ?_⟩
    · rw [hmemf, hs2_mem', bvEncodeRange_zero, List.append_nil]
    · rw [ha2f, hs2_a2]; rfl
    · simpa only [tailEvents, ite_true, List.cons_append, List.nil_append] using hwalk2 _ _ _ hwf
  · rw [h1] at hs2_a1 hwfit ⊢
    have hlen1 : encodedLen 1 = 2 := by decide
    rw [hlen1] at hwfit
    obtain ⟨mf, sf, hbf, hagf, hpcf, hmemf, ha2f, hpf, hwf⟩ :=
      exec_tail_1 h (by omega) hwlen hwfit hboard2 hagree2 hs2_pc hs2_mem' hs2_a0 hs2_a1 hs2_a2 hs2_t6 hs2_sp hs2_ra
    refine ⟨mf, sf, hbf, hagf, hpcf, ?_, ?_, preservesGprs_trans hp2 hpf, ?_⟩
    · rw [hmemf, bvEncodeRange_one]
    · simpa [hlen1] using ha2f
    · have htail := hwalk2 _ _ _ hwf
      simpa only [tailEvents, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, hwlen, List.cons_append, List.nil_append, List.tail_cons] using htail
  · rw [h2] at hs2_a1 hwfit ⊢
    have hlen2 : encodedLen 2 = 3 := by decide
    rw [hlen2] at hwfit
    obtain ⟨mf, sf, hbf, hagf, hpcf, hmemf, ha2f, hpf, hwf⟩ :=
      exec_tail_2 h (by omega) hwlen hwfit hboard2 hagree2 hs2_pc hs2_mem' hs2_a0 hs2_a1 hs2_a2 hs2_t6 hs2_sp hs2_ra
    refine ⟨mf, sf, hbf, hagf, hpcf, ?_, ?_, preservesGprs_trans hp2 hpf, ?_⟩
    · rw [hmemf, bvEncodeRange_two]
    · simpa [hlen2] using ha2f
    · have htail := hwalk2 _ _ _ hwf
      simpa only [tailEvents, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false, hwlen, List.cons_append, List.nil_append, List.tail_cons] using htail

/-! ## Loop induction and full execution -/

theorem exec_loop {e m a} (h : RunEnv e m a) :
    ∀ (q off wOff : Nat) (written : List (BitVec 8)),
      (a.n - off) / 3 = q → off ≤ a.n →
      written.length = wOff → wOff + encodedLen (a.n - off) ≤ encodedLen a.n →
      ∀ {m0 : SailMachine} {s0 : CPU},
      ScalarBoard m0 → StateAgrees m0 s0 → CodeLoaded e.base s0.mem →
      s0.pc = e.base + 0x08#64 →
      s0.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) written →
      s0.reg 10#5 = BitVec.ofNat 64 (a.bytes + off) →
      s0.reg 11#5 = BitVec.ofNat 64 (a.n - off) →
      s0.reg 12#5 = BitVec.ofNat 64 (a.out + wOff) →
      s0.reg 31#5 = e.base + 224#64 →
      s0.reg 2#5 = e.cpu.reg 2#5 →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      ∃ mf sf,
        ScalarBoard mf ∧ StateAgrees mf sf ∧
        sf.pc = e.cpu.reg 1#5 ∧
        sf.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out)
          (written ++ bvEncodeRange m (a.bytes + off) (a.n - off)) ∧
        sf.reg 12#5 = BitVec.ofNat 64 (a.out + (wOff + encodedLen (a.n - off))) ∧
        PreservesGprs s0 sf ∧
        ExecWalk m0 s0 mf sf (loopEvents e.base (e.cpu.reg 2#5) m a.bytes a.n a.out q off wOff) := by
  intro q
  induction q with
  | zero =>
    intro off wOff written hq hoff hwlen hwfit m0 s0 hboard0 hagree0 hload0 hpc0 hmem0 ha0 ha1 ha2 ht6 hsp hra
    have hrem : a.n - off < 3 := by omega
    simpa only [loopEvents] using
      exec_tail h hrem hoff hwlen hwfit hboard0 hagree0 hload0 hpc0 hmem0 ha0 ha1 ha2 ht6 hsp hra
  | succ q' ih =>
    intro off wOff written hq hoff hwlen hwfit m0 s0 hboard0 hagree0 hload0 hpc0 hmem0 ha0 ha1 ha2 ht6 hsp hra
    have hoff3 : off + 3 ≤ a.n := by omega
    have hq' : (a.n - (off + 3)) / 3 = q' := by omega
    have hrem_eq : a.n - off = (a.n - (off + 3)) + 3 := by omega
    have henc_eq : encodedLen (a.n - off) = encodedLen (a.n - (off + 3)) + 4 := by
      rw [hrem_eq]; exact encodedLen_add3 (a.n - (off + 3))
    obtain ⟨m1, s1, hboard1, hagree1, hload1, hs1_pc, hs1_mem, hs1_a0, hs1_a1, hs1_a2, hs1_t6, hp1, hwalk1⟩ :=
      exec_body h hoff3 hwlen (by omega) hboard0 hagree0 hload0 hpc0 hmem0 ha0 ha1 ha2 ht6 hsp
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 :=
      (hp1 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 :=
      (hp1 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra
    let b0 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat
    let b2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat
    let n3 := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    let bs4 := [(sextetByte (n3 / 2 ^ 18)).toBitVec,
                (sextetByte (n3 / 2 ^ 12 % 64)).toBitVec,
                (sextetByte (n3 / 2 ^ 6 % 64)).toBitVec,
                (sextetByte (n3 % 64)).toBitVec]
    obtain ⟨mf, sf, hbf, hagf, hpcf, hmemf, ha2f, hp2, hwalk2⟩ :=
      ih (off + 3) (wOff + 4) (written ++ bs4) hq' hoff3 (by simp [hwlen, bs4]) (by omega)
        hboard1 hagree1 hload1 hs1_pc hs1_mem hs1_a0 hs1_a1 hs1_a2 hs1_t6 hs1_sp hs1_ra
    refine ⟨mf, sf, hbf, hagf, hpcf, ?_, ?_, preservesGprs_trans hp1 hp2, ?_⟩
    · rw [hmemf, hrem_eq, bvEncodeRange_add3,
        show a.bytes + off + 3 = a.bytes + (off + 3) by omega, List.append_assoc]
    · rw [ha2f, henc_eq, show wOff + 4 + encodedLen (a.n - (off + 3)) = wOff + (encodedLen (a.n - (off + 3)) + 4) by omega]
    · simpa only [loopEvents] using hwalk1 _ _ _ hwalk2

theorem exec_full {e m a} (h : RunEnv e m a) :
    ∃ fSail fCpu,
      ExecWalk e.sail e.cpu fSail fCpu (fullEvents e.base (e.cpu.reg 2#5) m a) ∧
      ScalarBoard fSail ∧ StateAgrees fSail fCpu ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.mem = writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (bvEncodeRange m a.bytes a.n) ∧
      fCpu.reg 12#5 = BitVec.ofNat 64 (a.out + encodedLen a.n) ∧
      PreservesGprs e.cpu fCpu := by
  obtain ⟨m2, s2, hboard2, hagree2, hload2, hs2_pc, hs2_mem, hs2_a0, hs2_a1, hs2_a2, hs2_t6, hp2, hwalk2⟩ :=
    exec_prologue h
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 :=
    hp2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 :=
    hp2 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨mf, sf, hbf, hagf, hpcf, hmemf, ha2f, hpf, hwf⟩ :=
    exec_loop h (a.n / 3) 0 0 [] (by simp) (by omega) rfl (by simp)
      hboard2 hagree2 hload2 hs2_pc (by simpa [writeMemBytes] using hs2_mem)
      (by simpa using hs2_a0) (by simpa using hs2_a1) (by simpa using hs2_a2) hs2_t6 hs2_sp hs2_ra
  exact ⟨mf, sf, hwalk2 _ _ _ hwf, hbf, hagf, hpcf, by simpa using hmemf, by simpa using ha2f,
    preservesGprs_trans hp2 hpf⟩

/-! ## Event trace properties (`steps`, `calls`, `stackUse`, `reads`, `writes`) -/

private theorem bodyEvents_length (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    (bodyEvents base sp m bytes off out wOff).length = 34 := by
  simp [bodyEvents]

private theorem tailEvents_length (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off rem out wOff : Nat) :
    (tailEvents base sp m bytes off rem out wOff).length =
      if rem = 0 then 4 else if rem = 1 then 21 else 30 := by
  by_cases h0 : rem = 0
  · simp [tailEvents, h0]
  · by_cases h1 : rem = 1
    · simp [tailEvents, h1]
    · simp [tailEvents, h0, h1]

private theorem loopEvents_length (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes n out : Nat) :
    ∀ q off wOff, (n - off) / 3 = q → off ≤ n →
      (loopEvents base sp m bytes n out q off wOff).length =
        34 * q + (if (n - off) % 3 = 0 then 4 else if (n - off) % 3 = 1 then 21 else 30) := by
  intro q
  induction q with
  | zero =>
    intro off wOff hq hoff
    have hrem : n - off < 3 := by omega
    rw [loopEvents, tailEvents_length, Nat.mod_eq_of_lt hrem]
    omega
  | succ q' ih =>
    intro off wOff hq hoff
    have hq' : (n - (off + 3)) / 3 = q' := by omega
    have hmod : (n - off) % 3 = (n - (off + 3)) % 3 := by omega
    rw [loopEvents, List.length_append, bodyEvents_length, ih (off + 3) (wOff + 4) hq' (by omega), hmod]
    omega

theorem fullEvents_length (base sp : Addr) (m : Lantern.Reference.Memory) (a : Args) :
    (fullEvents base sp m a).length = stepCount a.n := by
  rw [fullEvents, List.length_append, loopEvents_length _ _ _ _ _ _ (a.n / 3) 0 0 (by simp) (by omega)]
  simp [stepCount, Nat.sub_zero]; omega

private theorem bodyEvents_calls (f : Event → Option String) (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) (hf : ∀ p s a, f ⟨p, s, a, none⟩ = none) :
    (bodyEvents base sp m bytes off out wOff).filterMap f = [] := by
  simp [bodyEvents, evNoAccess, evLoad, evStore, hf]

private theorem tailEvents_calls (f : Event → Option String) (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off rem out wOff : Nat) (hf : ∀ p s a, f ⟨p, s, a, none⟩ = none) :
    (tailEvents base sp m bytes off rem out wOff).filterMap f = [] := by
  by_cases h0 : rem = 0
  · simp [tailEvents, h0, evNoAccess, hf]
  · by_cases h1 : rem = 1
    · simp [tailEvents, h1, evNoAccess, evLoad, evStore, hf]
    · simp [tailEvents, h0, h1, evNoAccess, evLoad, evStore, hf]

theorem fullEvents_calls (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (fullEvents e.base (e.cpu.reg 2#5) m a) = [] := by
  have hf : ∀ p s x, (fun ev : Event => ev.target.map e.calleeName) ⟨p, s, x, none⟩ = none := fun _ _ _ => rfl
  have hloop : ∀ q off wOff,
      (loopEvents e.base (e.cpu.reg 2#5) m a.bytes a.n a.out q off wOff).filterMap
        (fun ev => ev.target.map e.calleeName) = [] := by
    intro q
    induction q with
    | zero => intro off wOff; exact tailEvents_calls _ _ _ _ _ _ _ _ _ hf
    | succ q' ih =>
      intro off wOff
      rw [loopEvents, List.filterMap_append, bodyEvents_calls (fun ev => ev.target.map e.calleeName) _ _ _ _ _ _ _ hf, ih, List.nil_append]
  unfold calls
  simp [fullEvents, evNoAccess, hloop]

theorem fullEvents_stackUse (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (fullEvents e.base (e.cpu.reg 2#5) m a) = 0 := by
  have hsp : ∀ ev ∈ fullEvents e.base (e.cpu.reg 2#5) m a, ev.sp = e.cpu.reg 2#5 := by
    have hbody : ∀ off wOff, ∀ ev ∈ bodyEvents e.base (e.cpu.reg 2#5) m a.bytes off a.out wOff,
        ev.sp = e.cpu.reg 2#5 := by
      intro off wOff ev hev
      simp only [bodyEvents, evNoAccess, evLoad, evStore, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> rfl
    have htail : ∀ off rem wOff, ∀ ev ∈ tailEvents e.base (e.cpu.reg 2#5) m a.bytes off rem a.out wOff,
        ev.sp = e.cpu.reg 2#5 := by
      intro off rem wOff ev hev
      by_cases h0 : rem = 0
      · simp only [tailEvents, h0, ite_true, evNoAccess, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;> rfl
      · by_cases h1 : rem = 1
        · subst h1
          simp only [tailEvents, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true,
            List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [tailEvents, h0, h1, ite_false] at hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> rfl
    have hloop : ∀ q off wOff, ∀ ev ∈ loopEvents e.base (e.cpu.reg 2#5) m a.bytes a.n a.out q off wOff,
        ev.sp = e.cpu.reg 2#5 := by
      intro q
      induction q with
      | zero => intro off wOff ev hev; exact htail off (a.n - off) wOff ev hev
      | succ q' ih =>
        intro off wOff ev hev
        simp only [loopEvents, List.mem_append] at hev
        rcases hev with hb | hl
        · exact hbody off wOff ev hb
        · exact ih (off + 3) (wOff + 4) ev hl
    intro ev hev
    simp only [fullEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, evNoAccess] at hev
    rcases hev with (rfl | rfl) | hl
    · rfl
    · rfl
    · exact hloop (a.n / 3) 0 0 ev hl
  unfold stackUse
  have hzero : (fullEvents e.base (e.cpu.reg 2#5) m a).map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) =
      List.replicate (fullEvents e.base (e.cpu.reg 2#5) m a).length 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      rw [hsp _ (List.getElem_mem _)]
      change (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0
      rw [BitVec.sub_self]
      rfl
  rw [hzero]
  clear hsp hzero
  induction (fullEvents e.base (e.cpu.reg 2#5) m a).length with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, List.foldl_cons] using ih

private theorem rodata_in_image (e : Contract.Env) (htext : e.textBytes = textSize)
    (hplaced : RAMWindow e.base textSize) {idx : Nat} (hidx : idx < 64) :
    Contract.image e (e.base + 224#64 + BitVec.ofNat 64 idx) := by
  unfold Contract.image Within
  have hno := hplaced.noWrap
  have hts : textSize = 288 := rfl
  have hadd : (e.base + 224#64 + BitVec.ofNat 64 idx).toNat = e.base.toNat + 224 + idx := by
    rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hadd, htext, hts]
  omega

private theorem bodyEvents_rawReads (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    (((bodyEvents base sp m bytes off out wOff).flatMap Event.accesses).filter
      fun d => d.write == false).flatMap DataAccess.addresses =
    [BitVec.ofNat 64 (bytes + off),
     BitVec.ofNat 64 (bytes + off) + 1#64,
     BitVec.ofNat 64 (bytes + off) + 2#64,
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8 +
       (m (BitVec.ofNat 64 (bytes + off + 2))).toNat) / 2 ^ 18),
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8 +
       (m (BitVec.ofNat 64 (bytes + off + 2))).toNat) / 2 ^ 12 % 64),
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8 +
       (m (BitVec.ofNat 64 (bytes + off + 2))).toNat) / 2 ^ 6 % 64),
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8 +
       (m (BitVec.ofNat 64 (bytes + off + 2))).toNat) % 64)] := by
  simp [bodyEvents, evNoAccess, evLoad, evStore, DataAccess.addresses]

private theorem bodyEvents_rawWrites (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    (((bodyEvents base sp m bytes off out wOff).flatMap Event.accesses).filter
      fun d => d.write == true).flatMap DataAccess.addresses =
    [BitVec.ofNat 64 (out + wOff),
     BitVec.ofNat 64 (out + wOff) + 1#64,
     BitVec.ofNat 64 (out + wOff) + 2#64,
     BitVec.ofNat 64 (out + wOff) + 3#64] := by
  simp [bodyEvents, evNoAccess, evLoad, evStore, DataAccess.addresses]

private theorem tailEvents_rawReads_1 (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    (((tailEvents base sp m bytes off 1 out wOff).flatMap Event.accesses).filter
      fun d => d.write == false).flatMap DataAccess.addresses =
    [BitVec.ofNat 64 (bytes + off),
     base + 224#64 + BitVec.ofNat 64 ((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 / 2 ^ 18),
     base + 224#64 + BitVec.ofNat 64 ((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 / 2 ^ 12 % 64)] := by
  simp [tailEvents, evNoAccess, evLoad, evStore, DataAccess.addresses]

private theorem tailEvents_rawReads_2 (base sp : Addr) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    (((tailEvents base sp m bytes off 2 out wOff).flatMap Event.accesses).filter
      fun d => d.write == false).flatMap DataAccess.addresses =
    [BitVec.ofNat 64 (bytes + off),
     BitVec.ofNat 64 (bytes + off) + 1#64,
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8) / 2 ^ 18),
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8) / 2 ^ 12 % 64),
     base + 224#64 + BitVec.ofNat 64 (((m (BitVec.ofNat 64 (bytes + off))).toNat * 2 ^ 16 +
       (m (BitVec.ofNat 64 (bytes + off + 1))).toNat * 2 ^ 8) / 2 ^ 6 % 64)] := by
  simp [tailEvents, evNoAccess, evLoad, evStore, DataAccess.addresses]

theorem fullEvents_dataBytes_false (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (htext : e.textBytes = textSize) (hplaced : RAMWindow e.base textSize) :
    dataBytes e false (fullEvents e.base (e.cpu.reg 2#5) m a) =
      ((List.range a.n).map fun i => BitVec.ofNat 64 (a.bytes + i)).filter
        fun p => !decide (Contract.stack e p) && !decide (Contract.image e p) := by
  let pred : Addr → Bool := fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)
  have hro : ∀ idx < 64, pred (e.base + 224#64 + BitVec.ofNat 64 idx) = false := by
    intro idx hidx
    simp [pred, rodata_in_image e htext hplaced hidx]
  have hbody : ∀ off wOff,
      ((((bodyEvents e.base (e.cpu.reg 2#5) m a.bytes off a.out wOff).flatMap Event.accesses).filter
        fun d => d.write == false).flatMap DataAccess.addresses).filter pred =
      [BitVec.ofNat 64 (a.bytes + off),
       BitVec.ofNat 64 (a.bytes + (off + 1)),
       BitVec.ofNat 64 (a.bytes + (off + 2))].filter pred := by
    intro off wOff
    rw [bodyEvents_rawReads]
    have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt
    have hb1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).isLt
    have hb2 := (m (BitVec.ofNat 64 (a.bytes + off + 2))).isLt
    let n3 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
              (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8 +
              (m (BitVec.ofNat 64 (a.bytes + off + 2))).toNat
    have h0 := hro (n3 / 2 ^ 18) (by omega)
    have h1 := hro (n3 / 2 ^ 12 % 64) (Nat.mod_lt _ (by decide))
    have h2 := hro (n3 / 2 ^ 6 % 64) (Nat.mod_lt _ (by decide))
    have h3 := hro (n3 % 64) (Nat.mod_lt _ (by decide))
    have ha1 : BitVec.ofNat 64 (a.bytes + off) + 1#64 = BitVec.ofNat 64 (a.bytes + (off + 1)) := by
      rw [bv_ofNat_add, Nat.add_assoc]
    have ha2 : BitVec.ofNat 64 (a.bytes + off) + 2#64 = BitVec.ofNat 64 (a.bytes + (off + 2)) := by
      rw [bv_ofNat_add, Nat.add_assoc]
    rw [ha1, ha2]
    simp only [List.filter_cons]
    rw [h0, h1, h2, h3]
    cases pred (BitVec.ofNat 64 (a.bytes + off)) <;>
      cases pred (BitVec.ofNat 64 (a.bytes + (off + 1))) <;>
      cases pred (BitVec.ofNat 64 (a.bytes + (off + 2))) <;> rfl
  have htail : ∀ off rem wOff, rem < 3 →
      ((((tailEvents e.base (e.cpu.reg 2#5) m a.bytes off rem a.out wOff).flatMap Event.accesses).filter
        fun d => d.write == false).flatMap DataAccess.addresses).filter pred =
      ((List.range rem).map fun i => BitVec.ofNat 64 (a.bytes + (off + i))).filter pred := by
    intro off rem wOff hrem
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
    · simp [tailEvents, evNoAccess]
    · rw [tailEvents_rawReads_1]
      have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt
      let n3 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16
      have h0 := hro (n3 / 2 ^ 18) (by omega)
      have h1 := hro (n3 / 2 ^ 12 % 64) (Nat.mod_lt _ (by decide))
      dsimp only [n3] at h0 h1
      simp only [List.filter_cons, List.filter_nil, List.range_succ, List.range_zero,
        List.map_nil, List.map_cons, List.nil_append, Nat.add_zero]
      rw [h0, h1]
      cases pred (BitVec.ofNat 64 (a.bytes + off)) <;> rfl
    · rw [tailEvents_rawReads_2]
      have hb0 := (m (BitVec.ofNat 64 (a.bytes + off))).isLt
      have hb1 := (m (BitVec.ofNat 64 (a.bytes + off + 1))).isLt
      let n3 := (m (BitVec.ofNat 64 (a.bytes + off))).toNat * 2 ^ 16 +
                (m (BitVec.ofNat 64 (a.bytes + off + 1))).toNat * 2 ^ 8
      have h0 := hro (n3 / 2 ^ 18) (by omega)
      have h1 := hro (n3 / 2 ^ 12 % 64) (Nat.mod_lt _ (by decide))
      have h2 := hro (n3 / 2 ^ 6 % 64) (Nat.mod_lt _ (by decide))
      have ha1 : BitVec.ofNat 64 (a.bytes + off) + 1#64 = BitVec.ofNat 64 (a.bytes + (off + 1)) := by
        rw [bv_ofNat_add, Nat.add_assoc]
      rw [ha1, show List.range 2 = [0, 1] from rfl]
      dsimp only [n3] at h0 h1 h2
      simp only [List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, Nat.add_zero]
      rw [h0, h1, h2]
      cases pred (BitVec.ofNat 64 (a.bytes + off)) <;>
        cases pred (BitVec.ofNat 64 (a.bytes + (off + 1))) <;> rfl
  have hloop : ∀ q off wOff, (a.n - off) / 3 = q → off ≤ a.n →
      ((((loopEvents e.base (e.cpu.reg 2#5) m a.bytes a.n a.out q off wOff).flatMap Event.accesses).filter
        fun d => d.write == false).flatMap DataAccess.addresses).filter pred =
      ((List.range (a.n - off)).map fun i => BitVec.ofNat 64 (a.bytes + (off + i))).filter pred := by
    intro q
    induction q with
    | zero =>
      intro off wOff hq hoff
      exact htail off (a.n - off) wOff (by omega)
    | succ q' ih =>
      intro off wOff hq hoff
      have hq' : (a.n - (off + 3)) / 3 = q' := by omega
      have hrem : a.n - off = 3 + (a.n - (off + 3)) := by omega
      rw [loopEvents, List.flatMap_append, List.filter_append, List.flatMap_append, List.filter_append,
        hbody off wOff, ih (off + 3) (wOff + 4) hq' (by omega), hrem, List.range_add, List.map_append,
        List.filter_append]
      congr 1
      simp
      congr 1; apply List.map_congr_left; intro i _; dsimp only [Function.comp_def]; rw [show off + 3 + i = off + (3 + i) by omega]
  unfold dataBytes
  simp only [fullEvents, List.flatMap_append, evNoAccess, List.flatMap_cons,
    List.flatMap_nil, List.nil_append]
  simpa [pred, Nat.zero_add, Nat.sub_zero] using hloop (a.n / 3) 0 0 (by simp) (by omega)

theorem fullEvents_dataBytes_true (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    dataBytes e true (fullEvents e.base (e.cpu.reg 2#5) m a) =
      ((List.range (encodedLen a.n)).map fun j => BitVec.ofNat 64 (a.out + j)).filter
        fun p => !decide (Contract.stack e p) && !decide (Contract.image e p) := by
  let pred : Addr → Bool := fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)
  have hbody : ∀ off wOff,
      ((((bodyEvents e.base (e.cpu.reg 2#5) m a.bytes off a.out wOff).flatMap Event.accesses).filter
        fun d => d.write == true).flatMap DataAccess.addresses).filter pred =
      [BitVec.ofNat 64 (a.out + wOff),
       BitVec.ofNat 64 (a.out + (wOff + 1)),
       BitVec.ofNat 64 (a.out + (wOff + 2)),
       BitVec.ofNat 64 (a.out + (wOff + 3))].filter pred := by
    intro off wOff
    rw [bodyEvents_rawWrites]
    have h1 : BitVec.ofNat 64 (a.out + wOff) + 1#64 = BitVec.ofNat 64 (a.out + (wOff + 1)) := by
      rw [bv_ofNat_add, Nat.add_assoc]
    have h2 : BitVec.ofNat 64 (a.out + wOff) + 2#64 = BitVec.ofNat 64 (a.out + (wOff + 2)) := by
      rw [bv_ofNat_add, Nat.add_assoc]
    have h3 : BitVec.ofNat 64 (a.out + wOff) + 3#64 = BitVec.ofNat 64 (a.out + (wOff + 3)) := by
      rw [bv_ofNat_add, Nat.add_assoc]
    rw [h1, h2, h3]
  have htail : ∀ off rem wOff, rem < 3 →
      ((((tailEvents e.base (e.cpu.reg 2#5) m a.bytes off rem a.out wOff).flatMap Event.accesses).filter
        fun d => d.write == true).flatMap DataAccess.addresses).filter pred =
      ((List.range (encodedLen rem)).map fun j => BitVec.ofNat 64 (a.out + (wOff + j))).filter pred := by
    intro off rem wOff hrem
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
    · simp [tailEvents, evNoAccess, show encodedLen 0 = 0 by decide]
    · have h1 : BitVec.ofNat 64 (a.out + wOff) + 1#64 = BitVec.ofNat 64 (a.out + (wOff + 1)) := by
        rw [bv_ofNat_add, Nat.add_assoc]
      simp [tailEvents, evNoAccess, evLoad, evStore, DataAccess.addresses,
        show encodedLen 1 = 2 by decide, List.range_succ, h1]
    · have h1 : BitVec.ofNat 64 (a.out + wOff) + 1#64 = BitVec.ofNat 64 (a.out + (wOff + 1)) := by
        rw [bv_ofNat_add, Nat.add_assoc]
      have h2 : BitVec.ofNat 64 (a.out + wOff) + 2#64 = BitVec.ofNat 64 (a.out + (wOff + 2)) := by
        rw [bv_ofNat_add, Nat.add_assoc]
      simp [tailEvents, evNoAccess, evLoad, evStore, DataAccess.addresses,
        show encodedLen 2 = 3 by decide, List.range_succ, h1, h2]
  have hloop : ∀ q off wOff, (a.n - off) / 3 = q → off ≤ a.n →
      ((((loopEvents e.base (e.cpu.reg 2#5) m a.bytes a.n a.out q off wOff).flatMap Event.accesses).filter
        fun d => d.write == true).flatMap DataAccess.addresses).filter pred =
      ((List.range (encodedLen (a.n - off))).map fun j => BitVec.ofNat 64 (a.out + (wOff + j))).filter pred := by
    intro q
    induction q with
    | zero =>
      intro off wOff hq hoff
      exact htail off (a.n - off) wOff (by omega)
    | succ q' ih =>
      intro off wOff hq hoff
      have hq' : (a.n - (off + 3)) / 3 = q' := by omega
      have hrem : a.n - off = (a.n - (off + 3)) + 3 := by omega
      have henc : encodedLen (a.n - off) = 4 + encodedLen (a.n - (off + 3)) := by
        rw [hrem, encodedLen_add3]; omega
      rw [loopEvents, List.flatMap_append, List.filter_append, List.flatMap_append, List.filter_append,
        hbody off wOff, ih (off + 3) (wOff + 4) hq' (by omega), henc, List.range_add, List.map_append,
        List.filter_append]
      congr 1
      simp
      congr 1; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]; rw [show wOff + 4 + j = wOff + (4 + j) by omega]
  unfold dataBytes
  simp only [fullEvents, List.flatMap_append, evNoAccess, List.flatMap_cons,
    List.flatMap_nil, List.nil_append]
  simpa [pred, Nat.zero_add, Nat.sub_zero] using hloop (a.n / 3) 0 0 (by simp) (by omega)

end Lantern.Proofs.RISCV64.lantern_base64url
end
