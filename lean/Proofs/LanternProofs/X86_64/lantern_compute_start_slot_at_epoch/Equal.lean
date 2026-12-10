import LanternReference.ComputeStartSlotAtEpoch
import LanternModels.X86_64.lantern_compute_start_slot_at_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_start_slot_at_epoch` on x86-64 (`x86-64-v1`,
System V AMD64 psABI 1.0) across both presets (`mainnet`, `minimal`) and all 8 forks
(`phase0`..`gloas`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_start_slot_at_epoch
open Lantern.Reference
open Lantern.Reference.ComputeStartSlotAtEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.ComputeStartSlotAtEpoch.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 28 := by
  cases p <;> decide

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def i6 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (shiftLimit p))), 4⟩
private def i10 : Instr := ⟨.jcc .ne 10#64, 2⟩
private def i12 (p : Preset) : Instr :=
  ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i16 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i19 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i21 : Instr := ⟨.ret, 1⟩
private def i22 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i27 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 6  => some (i6 p)
  | 10 => some i10
  | 12 => some (i12 p)
  | 16 => some i16
  | 19 => some i19
  | 21 => some i21
  | 22 => some i22
  | 27 => some i27
  | _  => none

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  let bs := presetBytes v.preset
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Contract.Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ## Memory and bitvector helpers -/

private theorem addr_add_nat (a k : Nat) (hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem readN_toNat_eq_readLE (mem : Mem) (m : Lantern.Reference.Memory) (a n : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    (mem.readN (addr a) n).toNat = readLE m a n := by
  induction n generalizing a with
  | zero => simp [Mem.readN, readLE]
  | succ n ih =>
    have ih' : (mem.readN (addr a + 1) n).toNat = readLE m (a + 1) n := by
      cases n with
      | zero => simp [Mem.readN, readLE]
      | succ k =>
        have h1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
        have hadd : addr a + 1 = addr (a + 1) := by
          simpa using addr_add_nat a 1 (by omega)
        rw [hadd]
        exact ih (a + 1) h1 (by omega)
    have htail_lt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
    have hhi_lt : (mem.readN (addr a + 1) n).toNat < 2 ^ 56 := by omega
    have hlo_lt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
    have hbyte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      simp [byteAt, hm (addr a), addr]
    unfold Mem.readN readLE
    let hi := mem.readN (addr a + 1) n
    let lo := (mem.read (addr a)).setWidth 64
    have hlo_val : lo.toNat = (mem.read (addr a)).toNat := by
      dsimp [lo]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt (by decide : 256 < 2 ^ 64))]
    have hshl : (hi <<< 8).toNat = hi.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
    have hdisj : (hi <<< 8) &&& lo = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk8 : k < 8
      · simp [BitVec.getLsbD_shiftLeft, hk8]
      · have hlo_bit : lo.getLsbD k = false := by
          change lo.toNat.testBit k = false
          rw [hlo_val]
          have hpow' : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) hpow'))
        simp [hlo_bit]
    have hor : (hi <<< 8 ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      have hadd_or := BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
      rw [← hadd_or, BitVec.toNat_add, hshl, hlo_val, Nat.mod_eq_of_lt]
      omega
    show (hi <<< 8 ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor, hlo_val, ih', hbyte]
    omega

private theorem readSize_q_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  simpa [Mem.readSize, u64At] using
    readN_toNat_eq_readLE mem m a 8 hm (by unfold Fits at hfit; exact hfit) (by decide)

private theorem readSize_q_eq_ofNat (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At mem m a hm hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (u64At_lt m a)]

private theorem readN_congr (m1 m2 : Mem) (a : Val) (n : Nat)
    (h : ∀ k, k < n → m1.read (a + BitVec.ofNat 64 k) = m2.read (a + BitVec.ofNat 64 k)) :
    m1.readN a n = m2.readN a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readN
    have h0 : m1.read a = m2.read a := by simpa using h 0 (by omega)
    have hrest : m1.readN (a + 1) n = m2.readN (a + 1) n := by
      apply ih
      intro k hk
      have hk1 := h (k + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (k + 1) = (a + 1) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [h0, hrest]

private theorem writeN_read_outside (mem : Mem) (a v p : Val) (n : Nat)
    (hp : ∀ i, i < n → p ≠ a + BitVec.ofNat 64 i) :
    (mem.writeN a v n).read p = mem.read p := by
  induction n generalizing mem a v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    have hp0 : p ≠ a := by simpa using hp 0 (by omega)
    have hrest : ∀ i, i < n → p ≠ (a + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have hne := hp (i + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (i + 1) = (a + 1) + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [ih _ (a + 1) (v >>> 8) hrest]
    exact Mem.read_write_ne mem a p _ hp0

private theorem writeSize_q_read_outside (mem : Mem) (a : Nat) (v : Val) (p : Val)
    (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 8).read p = mem.read p
  apply writeN_read_outside
  intro j hj heq
  apply hnw
  rw [heq]
  exact within_of_add hfit hj

private theorem writeN_in (mem : Mem) (n : Nat) (a v : Val) :
    ∀ j, j < n → n ≤ 8 →
      (mem.writeN a v n).read (a + BitVec.ofNat 64 j) = ((v >>> (8 * j)).setWidth 8) := by
  induction n generalizing mem a v with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hn
    unfold Mem.writeN
    cases j with
    | zero =>
      have h0 : a + BitVec.ofNat 64 0 = a := by simp
      rw [h0]
      have hout : (mem.write a (v.setWidth 8)).read a = v.setWidth 8 := Mem.read_write_same mem a _
      have hr := writeN_read_outside (mem.write a (v.setWidth 8)) (a + 1) (v >>> 8) a n (by
        intro i hi heq
        have h1 : (a + 1 + BitVec.ofNat 64 i) - a = 1#64 + BitVec.ofNat 64 i := by
          rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]; rfl
        have h2 : a - a = 0#64 := BitVec.sub_self a
        have h3 : (1#64 + BitVec.ofNat 64 i) = 0#64 := by
          rw [← h1, ← heq, h2]
        have h4 := congrArg BitVec.toNat h3
        have hlt : (1#64 + BitVec.ofNat 64 i).toNat = i + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 1 + i < 2 ^ 64)]
          omega
        rw [hlt] at h4
        simp at h4)
      rw [hr]; exact hout
    | succ j =>
      have hadd : a + BitVec.ofNat 64 (j + 1) = (a + 1) + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      rw [hadd, ih (mem.write a (v.setWidth 8)) (a + 1) (v >>> 8) j (by omega) (by omega)]
      have hsh : v >>> 8 >>> (8 * j) = v >>> (8 * (j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hsh]

private theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (mem.writeSize .q (addr a) v).read a 8 = v.toNat := by
  have h1 : ∀ j, j < 8 →
      (byteAt (mem.writeSize .q (addr a) v).read (a + j)).toNat = (v.toNat / 256 ^ j) % 256 := by
    intro j hj
    have hlt : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
    have ha : addr (a + j) = addr a + BitVec.ofNat 64 j := (addr_add_nat a j hlt).symm
    change ((mem.writeN (addr a) v 8).read (addr (a + j))).toNat = _
    rw [ha, writeN_in mem 8 (addr a) v j hj (by decide)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (2 : Nat) ^ (8 * j) = 256 ^ j by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul],
      show (2 : Nat) ^ 8 = 256 by decide]
  simp only [readLE, Nat.add_assoc]
  have h0 : (byteAt (mem.writeSize .q (addr a) v).read a).toNat = (v.toNat / 256 ^ 0) % 256 := h1 0 (by omega)
  rw [h0, h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
      h1 4 (by omega), h1 5 (by omega), h1 6 (by omega), h1 7 (by omega)]
  have hv := v.isLt
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

/-! ## Per-instruction step lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rax ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s = (s.setReg .q .rcx (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i6 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i6 p) s
    let n := shiftLimit p
    let res := s.regs.get .rcx >>> n
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = (res == 0#64) ∧
    s'.regs.get .rcx = res ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (shiftLimit p)) = shiftLimit p := by
    cases p <;> decide
  have hne0 : shiftLimit p ≠ 0 := by cases p <;> decide
  have hnot_ge : ¬(Size.q.bits ≤ shiftLimit p) := by cases p <;> decide
  have hne1 : shiftLimit p ≠ 1 := by cases p <;> decide
  have heq : X86.step (i6 p) s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q (s.getReg .q .rcx)
        ((Value.trunc .q (s.getReg .q .rcx)) >>> shiftLimit p) (shiftLimit p)
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rcx ((Value.trunc .q (s.getReg .q .rcx)) >>> shiftLimit p)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i6, Op.lockIllegal, hcnt, hne0, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.shiftFlags, Flags.fromResult]
    simp only [Value.isZero, trunc_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i10_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false)
    (hcan : canonical (s.rip + 2#64 + 10#64) = true) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 10#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s = { s with rip := s.rip + 2#64 + 10#64 } := by
    simp [X86.step, hstop, i10, Op.lockIllegal, Cc.eval, hzf, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i10_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s = s.setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i10, Op.lockIllegal, Cc.eval, hzf]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i12 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i12 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by
    cases p <;> decide
  have hne0 : log2SlotsPerEpoch p ≠ 0 := by cases p <;> decide
  have heq : X86.step (i12 p) s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shl .q (s.getReg .q .rax)
        ((Value.trunc .q (s.getReg .q .rax)) <<< log2SlotsPerEpoch p) (log2SlotsPerEpoch p)
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rax ((Value.trunc .q (s.getReg .q .rax)) <<< log2SlotsPerEpoch p)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, hcnt, hne0, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i16 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i16 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i16, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; rfl
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i22 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i22 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i22, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_ret (i : Instr) (hi : i = i21 ∨ i = i27) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    rcases hi with rfl | rfl <;> simp [X86.step, hstop, i21, i27, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

/-! ## Execution & Guarantees -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      (Contract.project e f trace).reads =
        (((List.range 8).map fun k => addr a.epoch + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) ∧
      (Contract.project e f trace).writes =
        (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then
          (((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
            fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)))
        else []) ∧
      (Contract.project e f trace).calls = [] ∧
      (Contract.project e f trace).steps =
        (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then 8 else 6) ∧
      spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e f trace) ∧
      Contract.Returned e f := by
  rcases hadm with ⟨⟨⟨v, hv, htext, hcent, hfetch, hload, hval⟩, hadm_base, hbound⟩,
    ⟨v', hv', hvp, htext', hcent', hfetch', hload', hval'⟩⟩
  have hsz : (presetBytes a.preset).size = 28 := presetBytes_size a.preset
  have hm := hadm_base.memory
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hvp, ← hload']; exact hadm_base.loaded
  have hfetch_eq : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base := by
    rw [← hvp]; exact hfetch'
  have htext_eq : e.textSize = (presetBytes a.preset).size := by
    rw [← hvp]; exact htext'
  have harg0 : e.cpu.regs.get .rdi = addr a.epoch := by
    have h0 := hadm_base.argValues 0 (by simp [argList])
    simpa [argList, sysvArgRegs] using h0
  have harg1 : e.cpu.regs.get .rsi = addr a.out := by
    have h1 := hadm_base.argValues 1 (by simp [argList])
    simpa [argList, sysvArgRegs] using h1
  rcases hent with ⟨_, _, hfit_ep, hfit_out, _hapart⟩
  have hf_at : ∀ s off i, s.mem = e.cpu.mem → s.rip = e.base + BitVec.ofNat 64 off →
      instrAt a.preset off = some i → off + i.len ≤ 28 → e.fetch s = some i := by
    intro s off i hsm hsr hi hfit
    rw [hfetch_eq]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s off i
      (hsm ▸ hload0) hsr hi (by rw [hsz]; exact hfit) (by omega)
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm_base.pc, hcent']
  -- Step 0: mov (%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := hf_at e.cpu 0 i0 rfl hrip0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 := hs1_eq ▸ step_i0 e.cpu hadm_base.live
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    rw [hs1.2.2.1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1.2.2.2.2.1, harg0]
    exact readSize_q_eq_ofNat e.cpu.mem m a.epoch hm hfit_ep
  -- Step 1: mov %rax, %rcx
  have hf3 : e.fetch s1 = some i3 := hf_at s1 3 i3 hs1.2.1 hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hs2 := hs2_eq ▸ step_i3 s1 hs1.1
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 6 := by
    rw [hs2.2.2.1, hs1_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2.2.2.2.2.1, hs1_rax]
  -- Step 2: shr $(64 - LOG2_SLOTS_PER_EPOCH), %rcx
  have hf6 : e.fetch s2 = some (i6 a.preset) :=
    hf_at s2 6 (i6 a.preset) (hs2.2.1.trans hs1.2.1) hs2_rip rfl (by cases a.preset <;> decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step (i6 a.preset) s2 := ⟨_, rfl⟩
  have hs3 := hs3_eq ▸ step_i6 a.preset s2 hs2.1
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 10 := by
    rw [hs3.2.2.1, hs2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsh_eq : (s2.regs.get .rcx >>> shiftLimit a.preset) =
      BitVec.ofNat 64 ((u64At m a.epoch) >>> shiftLimit a.preset) := by
    rw [hs2_rcx]
    apply BitVec.eq_of_toNat_eq
    have h64 := u64At_lt m a.epoch
    have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hlt_sh]
  have hzf_eq : s3.flags.zf = decide ((u64At m a.epoch) >>> shiftLimit a.preset = 0) := by
    rw [hs3.2.2.2.2.1, hsh_eq]
    have h64 := u64At_lt m a.epoch
    have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
    cases h : (u64At m a.epoch) >>> shiftLimit a.preset with
    | zero => decide
    | succ k =>
      have hne0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by rw [← h]; exact hlt_sh)] at hnat
        omega
      rw [hne0]; rfl
  have hmem3 : s3.mem = e.cpu.mem := hs3.2.1.trans (hs2.2.1.trans hs1.2.1)
  have hf10 : e.fetch s3 = some i10 := hf_at s3 10 i10 hmem3 hs3_rip rfl (by decide)
  have href_eq := ref_eq_if a.preset (u64At m a.epoch) (u64At_lt m a.epoch)
  have hspec_bound : spec.stackBound .x86_64 m a = 8 := rfl
  have hbound_eq : e.bound = 8 := hbound.trans hspec_bound
  by_cases hzero : (u64At m a.epoch) >>> shiftLimit a.preset = 0
  · -- Non-overflow path
    have hzf : s3.flags.zf = true := by rw [hzf_eq, hzero]; rfl
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hs4 := hs4_eq ▸ step_i10_fall s3 hs3.1 hzf
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 12 := by
      rw [hs4.2.2.1, hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf12 : e.fetch s4 = some (i12 a.preset) :=
      hf_at s4 12 (i12 a.preset) (hs4.2.1.trans hmem3) hs4_rip rfl (by cases a.preset <;> decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step (i12 a.preset) s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_i12 a.preset s4 hs4.1
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 16 := by
      rw [hs5.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have href_some : ref a.preset (u64At m a.epoch) = some ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [href_eq, ite_eq_left hzero]
    have hslot_lt : (u64At m a.epoch) <<< log2SlotsPerEpoch a.preset < 2 ^ 64 :=
      ref_lt (u64At_lt m a.epoch) href_some
    have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [hs5.2.2.2.2.1, hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rax (by decide),
        hs2.2.2.2.2.2 .rax (by decide), hs1_rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.epoch), Nat.mod_eq_of_lt hslot_lt]
    have hs5_rsi : s5.regs.get .rsi = addr a.out := by
      rw [hs5.2.2.2.2.2 .rsi (by decide), hs4.2.2.2.2,
        hs3.2.2.2.2.2.2 .rsi (by decide), hs2.2.2.2.2.2 .rsi (by decide),
        hs1.2.2.2.2.2 .rsi (by decide), harg1]
    have hf16 : e.fetch s5 = some i16 :=
      hf_at s5 16 i16 (hs5.2.1.trans (hs4.2.1.trans hmem3)) hs5_rip rfl (by decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i16 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_i16 s5 hs5.1
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 19 := by
      rw [hs6.2.2.1, hs5_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_mem : s6.mem =
        e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset)) := by
      rw [hs6.2.1, hs5_rsi, hs5_rax, hs5.2.1, hs4.2.1, hmem3]
    have hf19_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      rw [hs6_mem]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        exact hadm_base.dataApart (e.base + BitVec.ofNat 64 k.val) hw (by
          change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext_eq]
          exact k.isLt)
      rw [writeSize_q_read_outside e.cpu.mem a.out _ _ hfit_out hnw]
      exact (hload0.2 k).2
    have hf19 : e.fetch s6 = some i19 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 19 i19
        hf19_load hs6_rip rfl (by rw [hsz]; decide) (by omega)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i19 s6 := ⟨_, rfl⟩
    have hs7 := hs7_eq ▸ step_i19 s6 hs6.1
    have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 21 := by
      rw [hs7.2.2.1, hs6_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf21 : e.fetch s7 = some i21 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 21 i21
        (hs7.2.1 ▸ hf19_load) hs7_rip rfl (by rw [hsz]; decide) (by omega)
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7.2.2.2.2.2 .rsp (by decide), hs6.2.2.2.2,
        hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2,
        hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide),
        hs1.2.2.2.2.2 .rsp (by decide)]
    have hrsp_nw : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - stackLow e).toNat < e.bound
        rw [hbound_eq]
        have hlow : stackLow e = e.cpu.regs.get .rsp := by
          unfold stackLow; rw [hbound_eq]; exact BitVec.add_sub_cancel _ _
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        exact hj
      exact (hadm_base.stackApart _ hstk).2.2 hw
    have hs7_ret_read : s7.mem.readSize .q (s7.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs7.2.1, hs6_mem, hs7_rsp]
      change (e.cpu.mem.writeSize .q (addr a.out) _).readN (e.cpu.regs.get .rsp) 8 =
        e.cpu.mem.readN (e.cpu.regs.get .rsp) 8
      exact readN_congr _ _ _ 8 fun k hk =>
        writeSize_q_read_outside e.cpu.mem a.out _ _ hfit_out (hrsp_nw k hk)
    have hcan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
      rw [hs7_ret_read]; exact hadm_base.returnCanonical
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i21 s7 := ⟨_, rfl⟩
    have hs8 := hs8_eq ▸ step_ret i21 (Or.inl rfl) s7 hs7.1 hcan7
    let tr : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6 a.preset), (s3.rip, i10),
       (s4.rip, i12 a.preset), (s5.rip, i16), (s6.rip, i19), (s7.rip, i21)]
    have hrun : Run e.fetch e.cpu tr s8 := by
      refine Run.step hadm_base.live hf0 ?_
      rw [← hs1_eq]; refine Run.step hs1.1 hf3 ?_
      rw [← hs2_eq]; refine Run.step hs2.1 hf6 ?_
      rw [← hs3_eq]; refine Run.step hs3.1 hf10 ?_
      rw [← hs4_eq]; refine Run.step hs4.1 hf12 ?_
      rw [← hs5_eq]; refine Run.step hs5.1 hf16 ?_
      rw [← hs6_eq]; refine Run.step hs6.1 hf19 ?_
      rw [← hs7_eq]; refine Run.step hs7.1 hf21 ?_
      rw [← hs8_eq]; exact Run.nil s8
    have hclose : closes 0 tr = true := by
      apply closes_append_ret (t := [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6 a.preset),
        (s3.rip, i10), (s4.rip, i12 a.preset), (s5.rip, i16), (s6.rip, i19)])
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | (cases a.preset <;> exact ⟨rfl, rfl⟩)
      · rfl
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset),
         (s5, i16), (s6, i19), (s7, i21)] := by
      simp [tr, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq]
    have hs8_rax : s8.regs.get .rax = 0#64 := by
      rw [hs8.2.2.2.2 .rax (by decide), hs7.2.2.2.2.1]
    have hs8_mem : s8.mem = s6.mem := hs8.1.trans hs7.2.1
    have hproj_reads : (Contract.project e s8 tr).reads =
        (((List.range 8).map fun k => addr a.epoch + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) := by
      dsimp only [Contract.project]
      rw [hobs,
        show [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset),
              (s5, i16), (s6, i19), (s7, i21)] =
            [(e.cpu, i0)] ++ ([(s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset),
              (s5, i16), (s6, i19)] ++ [(s7, i21)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil_mid : dataBytes e false
          [(s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset), (s5, i16), (s6, i19)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i3, i6, i10, i12, i16, i19]
      have hnil_ret : dataBytes e false [(s7, i21)] = [] := by
        have hr := (ret_accesses_filtered e s7 i21 rfl (by omega) (by rw [hbound_eq]; decide) hs7_rsp).1
        simpa [dataBytes, accessList] using hr
      rw [hnil_mid, hnil_ret, List.nil_append, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset, DataAccess.addresses, harg0]
    have hproj_writes : (Contract.project e s8 tr).writes =
        (((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) := by
      dsimp only [Contract.project]
      rw [hobs,
        show [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset),
              (s5, i16), (s6, i19), (s7, i21)] =
            [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset)] ++
            ([(s5, i16)] ++ [(s6, i19), (s7, i21)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil1 : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i12 a.preset)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3, i6, i10, i12]
      have hnil2 : dataBytes e true [(s6, i19), (s7, i21)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i19, i21]
      rw [hnil1, hnil2, List.nil_append, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i16, Ea.addr, Ea.offset, DataAccess.addresses, hs5_rsi]
    have hproj_calls : (Contract.project e s8 tr).calls = [] := by
      dsimp only [Contract.project]
      rw [hobs]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · cases a.preset <;> rfl
      · rfl
      · cases a.preset <;> rfl
      · rfl
      · rfl
      · rfl
    have hguar : spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e s8 tr) := by
      refine
        { result := ?_
          writes := ?_
          reads := ?_
          unchanged := ?_
          rollback := fun hst => by simp [Contract.project, hs8_rax] at hst
          noFailedEffects := fun _ => rfl
          calls := ?_
          stack := ?_
          steps := by simp [Contract.project, tr, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        rw [href_some]
        refine ⟨by simp [hs8_rax, Status.OK], hslot_lt, ?_⟩
        rw [hs8_mem, hs6_mem]
        have hle := readLE_write8 e.cpu.mem a.out
          (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset)) hfit_out
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt] at hle
        exact hle
      · intro p hp
        rw [hproj_writes] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
        exact Or.inl (within_of_add hfit_out hk)
      · intro p hp
        rw [hproj_reads] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
        exact Or.inl (within_of_add hfit_ep hk)
      · intro p hnw _ _
        dsimp only [Contract.project]
        rw [hs8_mem, hs6_mem, writeSize_q_read_outside e.cpu.mem a.out _ p hfit_out hnw, hm p]
      · intro c hc; rw [hproj_calls] at hc; cases hc
      · dsimp only [Contract.project]
        rw [hobs, hspec_bound]
        apply stackUse_le_of_all
        intro x hx
        have h_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact hs1.2.2.2.2.2 .rsp (by decide)
          · rw [hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs6.2.2.2.2, hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · exact hs7_rsp
        rw [h_rsp]
        have hsub : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
        rw [hsub]; decide
    have hret : Contract.Returned e s8 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs8.2.1, hs7_ret_read]
      · rw [hs8.2.2.1, hs7_rsp]
        have h8 : (8#64 : Val) = 8 := rfl
        rw [h8]
      · intro g hg
        have hg' : g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide⟩
        rw [hs8.2.2.2.2 g hg'.2.2, hs7.2.2.2.2.2 g hg'.1, hs6.2.2.2.2 g,
          hs5.2.2.2.2.2 g hg'.1, hs4.2.2.2.2 g, hs3.2.2.2.2.2.2 g hg'.2.1,
          hs2.2.2.2.2.2 g hg'.2.1, hs1.2.2.2.2.2 g hg'.1]
      · rw [hs8.2.2.2.1, hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1,
          hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hadm_base.direction]
    exact ⟨s8, tr, hrun, hclose, hproj_reads, by simpa [hzero] using hproj_writes,
      hproj_calls, by simp [Contract.project, tr, hzero], hguar, hret⟩
  · -- Overflow path
    have hzf : s3.flags.zf = false := by rw [hzf_eq, decide_eq_false hzero]
    have hcan10 : canonical (s3.rip + 2#64 + 10#64) = true := by
      have h22 : s3.rip + 2#64 + 10#64 = e.base + BitVec.ofNat 64 22 := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rw [h22]
      exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hs4 := hs4_eq ▸ step_i10_taken s3 hs3.1 hzf hcan10
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 22 := by
      rw [hs4.2.2.1, hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hf22 : e.fetch s4 = some i22 :=
      hf_at s4 22 i22 (hs4.2.1.trans hmem3) hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i22 s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_i22 s4 hs4.1
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 27 := by
      rw [hs5.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = e.cpu.mem := hs5.2.1.trans (hs4.2.1.trans hmem3)
    have hf27 : e.fetch s5 = some i27 :=
      hf_at s5 27 i27 hs5_mem hs5_rip rfl (by decide)
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2,
        hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide),
        hs1.2.2.2.2.2 .rsp (by decide)]
    have hcan5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hs5_mem, hs5_rsp]; exact hadm_base.returnCanonical
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i27 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_ret i27 (Or.inr rfl) s5 hs5.1 hcan5
    let tr : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6 a.preset), (s3.rip, i10),
       (s4.rip, i22), (s5.rip, i27)]
    have hrun : Run e.fetch e.cpu tr s6 := by
      refine Run.step hadm_base.live hf0 ?_
      rw [← hs1_eq]; refine Run.step hs1.1 hf3 ?_
      rw [← hs2_eq]; refine Run.step hs2.1 hf6 ?_
      rw [← hs3_eq]; refine Run.step hs3.1 hf10 ?_
      rw [← hs4_eq]; refine Run.step hs4.1 hf22 ?_
      rw [← hs5_eq]; refine Run.step hs5.1 hf27 ?_
      rw [← hs6_eq]; exact Run.nil s6
    have hclose : closes 0 tr = true := by
      apply closes_append_ret (t := [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6 a.preset),
        (s3.rip, i10), (s4.rip, i22)])
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | (cases a.preset <;> exact ⟨rfl, rfl⟩)
      · rfl
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i22), (s5, i27)] := by
      simp [tr, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
    have hs6_rax : s6.regs.get .rax = 4#64 := by
      rw [hs6.2.2.2.2 .rax (by decide), hs5.2.2.2.2.1]
    have hs6_mem : s6.mem = e.cpu.mem := hs6.1.trans hs5_mem
    have href_none : ref a.preset (u64At m a.epoch) = none := by
      rw [href_eq, ite_eq_right hzero]
    have hproj_reads : (Contract.project e s6 tr).reads =
        (((List.range 8).map fun k => addr a.epoch + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) := by
      dsimp only [Contract.project]
      rw [hobs,
        show [(e.cpu, i0), (s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i22), (s5, i27)] =
            [(e.cpu, i0)] ++ ([(s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i22)] ++ [(s5, i27)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil_mid : dataBytes e false [(s1, i3), (s2, i6 a.preset), (s3, i10), (s4, i22)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i3, i6, i10, i22]
      have hnil_ret : dataBytes e false [(s5, i27)] = [] := by
        have hr := (ret_accesses_filtered e s5 i27 rfl (by omega) (by rw [hbound_eq]; decide) hs5_rsp).1
        simpa [dataBytes, accessList] using hr
      rw [hnil_mid, hnil_ret, List.nil_append, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset, DataAccess.addresses, harg0]
    have hproj_writes : (Contract.project e s6 tr).writes = [] := by
      dsimp only [Contract.project]
      rw [hobs]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3, i6, i10, i22, i27]
    have hproj_calls : (Contract.project e s6 tr).calls = [] := by
      dsimp only [Contract.project]
      rw [hobs]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · cases a.preset <;> rfl
      · rfl
      · rfl
      · rfl
    have hguar : spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e s6 tr) := by
      refine
        { result := ?_
          writes := ?_
          reads := ?_
          unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hs6_mem, hm p]
          rollback := fun _ p _ => by dsimp only [Contract.project]; rw [hs6_mem, hm p]
          noFailedEffects := fun _ => rfl
          calls := ?_
          stack := ?_
          steps := by simp [Contract.project, tr, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        rw [href_none, hs6_rax]
        rfl
      · intro p hp; rw [hproj_writes] at hp; cases hp
      · intro p hp
        rw [hproj_reads] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
        exact Or.inl (within_of_add hfit_ep hk)
      · intro c hc; rw [hproj_calls] at hc; cases hc
      · dsimp only [Contract.project]
        rw [hobs, hspec_bound]
        apply stackUse_le_of_all
        intro x hx
        have h_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact hs1.2.2.2.2.2 .rsp (by decide)
          · rw [hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · rw [hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide), hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]
          · exact hs5_rsp
        rw [h_rsp]
        have hsub : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
        rw [hsub]; decide
    have hret : Contract.Returned e s6 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs6.2.1, hs5_mem, hs5_rsp]
      · rw [hs6.2.2.1, hs5_rsp]
        have h8 : (8#64 : Val) = 8 := rfl
        rw [h8]
      · intro g hg
        have hg' : g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide⟩
        rw [hs6.2.2.2.2 g hg'.2.2, hs5.2.2.2.2.2 g hg'.1, hs4.2.2.2.2 g,
          hs3.2.2.2.2.2.2 g hg'.2.1, hs2.2.2.2.2.2 g hg'.2.1, hs1.2.2.2.2.2 g hg'.1]
      · rw [hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1,
          hs1.2.2.2.1, hadm_base.direction]
    exact ⟨s6, tr, hrun, hclose, hproj_reads, by simpa [hzero] using hproj_writes,
      hproj_calls, by simp [Contract.project, tr, hzero], hguar, hret⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, tr, hrun, hclose, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclose, rfl⟩⟩, ?_⟩
  rintro f' run ⟨tr', hrun', hclose', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclose hrun' hclose'
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable_eq {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (h : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (hfit : Fits a.epoch 8) :
    u64At m1 a.epoch = u64At m2 a.epoch := by
  have hbyte : ∀ j < 8, byteAt m1 (a.epoch + j) = byteAt m2 (a.epoch + j) := by
    intro j hj
    unfold byteAt
    congr 1
    exact h (addr (a.epoch + j)) (by
      change Within a.epoch 8 (addr (a.epoch + j))
      have hbound : a.epoch + 8 ≤ 2 ^ 64 := hfit
      simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega) (by simp [spec])
  simp only [u64At, readLE, Nat.add_assoc]
  have h0 : byteAt m1 a.epoch = byteAt m2 a.epoch := hbyte 0 (by omega)
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

theorem publicTrace : spec.PublicTrace machine := by
  intro (e1 : Contract.Env) (e2 : Contract.Env) m1 m2 a f1 f2 r1 r2 hent1 hent2 hadm1 hadm2 hpub hmem hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclose1, hr1, hw1, hc1, hs1, _, _⟩ := eval_fn e1 m1 a hent1 hadm1
  obtain ⟨f2', tr2, hrun2, hclose2, hr2, hw2, hc2, hs2, _, _⟩ := eval_fn e2 m2 a hent2 hadm2
  rcases hex1 with ⟨tr1', hrun1', hclose1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hclose2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclose1 hrun1' hclose1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclose2 hrun2' hclose2'
  have hep_eq : u64At m1 a.epoch = u64At m2 a.epoch :=
    u64At_eq_of_readable_eq hmem hent1.2.2.1
  rcases hpub with ⟨hbase, htext, _, hbound, _, hrsp, _, _⟩
  have hstk_eq : ∀ q, Contract.stack e1 q ↔ Contract.stack e2 q := by
    intro q
    simp only [Contract.stack, Contract.stackLow, hrsp, hbound]
  have hcode_eq : ∀ q, Contract.code e1 q ↔ Contract.code e2 q := by
    intro q
    simp only [Contract.code, hbase, htext]
  have hfilt_eq : ∀ q, (!(decide (Contract.stack e1 q)) && !(decide (Contract.code e1 q))) =
      (!(decide (Contract.stack e2 q)) && !(decide (Contract.code e2 q))) := by
    intro q
    have hs : decide (Contract.stack e1 q) = decide (Contract.stack e2 q) :=
      decide_eq_decide.mpr (hstk_eq q)
    have hc : decide (Contract.code e1 q) = decide (Contract.code e2 q) :=
      decide_eq_decide.mpr (hcode_eq q)
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hr1, hr2]; simp only [hfilt_eq]
  · rw [hw1, hw2, hep_eq]; simp only [hfilt_eq]
  · rw [hc1, hc2]
  · rw [hs1, hs2, hep_eq]

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x1000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x20100⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.epoch)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
  have himg0 : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ⟨by decide, by decide,
    by unfold Fits; decide, by unfold Fits; decide,
    by unfold Apart; dsimp [a]; omega⟩,
    ⟨⟨⟨_, hv0, himg0⟩, ?_, rfl⟩, ⟨_, hv0, rfl, himg0⟩⟩⟩
  refine
    { valid := trivial
      loaded := ⟨by decide, bytes0_mem_read_all⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 28; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 28
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch

namespace Lantern.X86_64.lantern_compute_start_slot_at_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeStartSlotAtEpoch.Args :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeStartSlotAtEpoch.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.stepBound

theorem equal : Lantern.Reference.ComputeStartSlotAtEpoch.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeStartSlotAtEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeStartSlotAtEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_start_slot_at_epoch.nonVacuity

end Lantern.X86_64.lantern_compute_start_slot_at_epoch
