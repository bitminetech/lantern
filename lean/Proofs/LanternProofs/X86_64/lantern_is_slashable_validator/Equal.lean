import LanternReference.IsSlashableValidator
import LanternModels.X86_64.lantern_is_slashable_validatorImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Effects

/-!
Formal verification of `lantern_is_slashable_validator` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_is_slashable_validator

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_slashable_validator
open Lantern.Reference
open Lantern.Reference.IsSlashableValidator
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.IsSlashableValidator.Args

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u8At m (a.validator + 88) ≠ 0 then 7
  else if u64At m a.epoch < u64At m (a.validator + 104) then 9
  else 11

private def i0  : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i3  : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i5  : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi, disp := 0x58#64 }) (.imm 0#64), 4⟩
private def i9  : Instr := ⟨.jcc .ne 0xd#64, 2⟩
private def i11 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rdi, disp := 0x68#64 }), 4⟩
private def i15 : Instr := ⟨.jcc .b 7#64, 2⟩
private def i17 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rdi, disp := 0x78#64 }), 4⟩
private def i21 : Instr := ⟨.setcc .b (.reg .rax), 3⟩
private def i24 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i27 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i29 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 5  => some i5
  | 9  => some i9
  | 11 => some i11
  | 15 => some i15
  | 17 => some i17
  | 21 => some i21
  | 24 => some i24
  | 27 => some i27
  | 29 => some i29
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 30 := by decide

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

private theorem readSize_b (mem : Mem) (p : Val) :
    mem.readSize .b p = (mem.read p).zeroExtend 64 := by
  unfold Mem.readSize Size.bytes Mem.readN
  apply BitVec.eq_of_toNat_eq
  simp [Mem.readN, BitVec.zeroExtend]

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
      intro k _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk : k < 8
      · have : (hi <<< 8).getLsbD k = false := by simp [BitVec.getLsbD_shiftLeft, hk]
        simp [this]
      · have hlo_bit : lo.getLsbD k = false := by
          change lo.toNat.testBit k = false
          rw [hlo_val]
          have hpow' : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) hpow'))
        simp [hlo_bit]
    have hor : (hi <<< 8 ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      have hadd_or := BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
      rw [← hadd_or, BitVec.toNat_add, hshl, hlo_val, Nat.mod_eq_of_lt]
      have : hi.toNat < 2 ^ 56 := hhi_lt
      omega
    show (hi <<< 8 ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor, hlo_val, ih', hbyte]
    omega

private theorem readSize_q_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  simpa [Mem.readSize, u64At] using
    readN_toNat_eq_readLE mem m a 8 hm (by unfold Fits at hfit; exact hfit) (by decide)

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

private theorem mem_writeSize_preserves_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8)
    (hloaded : bytesLoaded bytes0 base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_read_outside mem a v _ ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide : 30 < 2 ^ 64))]
    exact k.isLt

private theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (mem.writeN (addr a) v 8).read a 8 = v.toNat := by
  have hmem := writeN_in mem 8 (addr a) v
  have hb : ∀ j, j < 8 → ((mem.writeN (addr a) v 8).read (addr (a + j))).toNat =
      ((v >>> (8 * j)).truncate 8).toNat := by
    intro j hj
    have heq := hmem j hj (by decide)
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)] at heq
    rw [heq]
  have hb' : ∀ j, j < 8 → (byteAt (mem.writeN (addr a) v 8).read (a + j)).toNat =
      (v.toNat / 2 ^ (8 * j)) % 256 := by
    intro j hj
    have h0 := hb j hj
    unfold byteAt
    change ((mem.writeN (addr a) v 8).read (addr (a + j))).toNat = _
    rw [h0]
    simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hvlt : v.toNat < 2 ^ 64 := v.isLt
  have h0 : (byteAt (mem.writeN (addr a) v 8).read a).toNat = (v.toNat / 2 ^ (8 * 0)) % 256 := by
    simpa using hb' 0 (by omega)
  have h1 := hb' 1 (by omega)
  have h2 := hb' 2 (by omega)
  have h3 := hb' 3 (by omega)
  have h4 := hb' 4 (by omega)
  have h5 := hb' 5 (by omega)
  have h6 := hb' 6 (by omega)
  have h7 := hb' 7 (by omega)
  simp only [readLE]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

private theorem regs_set_same (regs : Regs) (g : GPR) (v : Val) :
    (regs.set g v).get g = v := by
  cases g <;> simp [Regs.get, Regs.set]

private theorem trunc_b_val (v : BitVec 8) :
    Value.trunc .b (v.zeroExtend 64) = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  have hlt : v.toNat < 256 := v.isLt
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
  change (v.toNat &&& (2 ^ 8 - 1)) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_xor (i : Instr) (len : Nat) (hi : i = ⟨.bin .xor .d (.reg .rax) (.reg .rax), len⟩)
    (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), len⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i5 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i5 s
    let b := s.mem.read (s.regs.get .rdi + 0x58#64)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (b == 0#8) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr0 : Value.trunc .b 0#64 = 0#64 := by decide
  have heq : X86.step i5 s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi + 0x58#64)) 0#64 s.flags)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, i5, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, htr0]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  have hrb := readSize_b s.mem (s.regs.get .rdi + 0x58#64)
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult, Flags.subResult,
    Value.isZero, hrb, BitVec.sub_zero, trunc_b_val]
  have hlt : (s.mem.read (s.regs.get .rdi + 0x58#64)).toNat < 256 := (s.mem.read _).isLt
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    change ((s.mem.read (s.regs.get .rdi + 0x58#64)).setWidth 64).toNat = (0#64).toNat at h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    simpa using h1
  · intro h; rw [h]; rfl

private theorem step_jcc_taken (i : Instr) (c : Cc) (d : Val) (len : Nat)
    (hi : i = ⟨.jcc c d, len⟩) (s : Cpu) (hlive : s.ms = none)
    (hc : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jcc c d, len⟩ s = { s with rip := s.rip + BitVec.ofNat 64 len + d } := by
    simp [X86.step, hstop, Op.lockIllegal, hc, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (i : Instr) (c : Cc) (d : Val) (len : Nat)
    (hi : i = ⟨.jcc c d, len⟩) (s : Cpu) (hlive : s.ms = none)
    (hc : c.eval s.flags = false) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jcc c d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hc]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cmp_reg_mem (i : Instr) (r : GPR) (ea : Ea) (len : Nat)
    (hi : i = ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩) (hl : ea.lock = false)
    (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get r).toNat < (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hl, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_i21 (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s =
      (s.setReg .b .rax (if Cc.b.eval s.flags then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i21, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, regs_set_same, hrax, Cc.eval]
    by_cases hcf : s.flags.cf <;> simp [hcf] <;> decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i24 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i24 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i24 s =
      (s.writeMem .q (s.regs.get .rdx) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i24, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i29 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i29 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i29 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i29, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

private def runTrace (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :
    List (Val × Instr) :=
  let b := e.base
  if u8At m (a.validator + 88) ≠ 0 then
    [(b, i0), (b + 3, i3), (b + 5, i5), (b + 9, i9), (b + 24, i24), (b + 27, i27), (b + 29, i29)]
  else if u64At m a.epoch < u64At m (a.validator + 104) then
    [(b, i0), (b + 3, i3), (b + 5, i5), (b + 9, i9), (b + 11, i11), (b + 15, i15),
     (b + 24, i24), (b + 27, i27), (b + 29, i29)]
  else
    [(b, i0), (b + 3, i3), (b + 5, i5), (b + 9, i9), (b + 11, i11), (b + 15, i15),
     (b + 17, i17), (b + 21, i21), (b + 24, i24), (b + 27, i27), (b + 29, i29)]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      (∀ p ∈ trace, isCall p.2 = false) ∧
      trace = runTrace e m a ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
  rcases hent with ⟨_, _, _, hfit_v, hfit_e, hfit_o, _, _⟩
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded; rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 := hadm.pc
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.validator := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.epoch := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := hadm.argValues 2 (by simp [argsList])
  have hrip0' : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hrip0
  have hrip0'' : e.cpu.rip = e.base := by simpa using hrip0'
  have hcan24 : canonical (e.base + BitVec.ofNat 64 24) = true :=
    bytesLoaded_canonical_at hload 24 (by rw [bytes0_size]; decide)
  have h_ep : (e.cpu.mem.readSize .q (addr a.epoch)).toNat = u64At m a.epoch :=
    readSize_q_u64At e.cpu.mem m a.epoch hmem0 hfit_e
  have h_act : (e.cpu.mem.readSize .q (addr a.validator + 0x68#64)).toNat =
      u64At m (a.validator + 104) := by
    rw [show (0x68#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
      addr_add_nat a.validator 104 (by unfold Fits at hfit_v; omega)]
    exact readSize_q_u64At e.cpu.mem m (a.validator + 104) hmem0 (by unfold Fits at hfit_v ⊢; omega)
  have h_wit : (e.cpu.mem.readSize .q (addr a.validator + 0x78#64)).toNat =
      u64At m (a.validator + 120) := by
    rw [show (0x78#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl,
      addr_add_nat a.validator 120 (by unfold Fits at hfit_v; omega)]
    exact readSize_q_u64At e.cpu.mem m (a.validator + 120) hmem0 (by unfold Fits at hfit_v ⊢; omega)
  have h_sl : (e.cpu.mem.read (addr a.validator + 0x58#64) == 0#8) =
      decide (u8At m (a.validator + 88) = 0) := by
    rw [show (0x58#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl,
      addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [u8At, byteAt, addr, Lantern.Reference.addr, UInt8.toNat,
      beq_iff_eq, decide_eq_true_eq, ← hmem0 (BitVec.ofNat 64 (a.validator + 88))]
    constructor
    · intro h; simp [h]
    · intro h; exact BitVec.eq_of_toNat_eq h
  -- Common prefix: i0, i3, i5
  let s0 := e.cpu
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s0 0 i0 hload hrip0' rfl (by rw [bytes0_size]; decide)
  let s1 := X86.step i0 s0
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx0, hs1_regs⟩ := step_i0 s0 hlive
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    dsimp only [s1]; rw [hs1_rip0, hrip0', BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_rcx : s1.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
    dsimp only [s1]; rw [hs1_rcx0, hrsi]
  have hs1_rdi : s1.regs.get .rdi = addr a.validator := by
    dsimp only [s1]; rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by
    dsimp only [s1]; rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s1]; rw [hs1_regs .rsp (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s1]; rw [hs1_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (by rw [hs1_mem]; exact hload) hs1_rip rfl
      (by rw [bytes0_size]; decide)
  let s2 := X86.step i3 s1
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rax, hs2_regs⟩ := step_xor i3 2 rfl s1 hs1_live
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 5 := by
    dsimp only [s2]; rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rcx : s2.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
    dsimp only [s2]; rw [hs2_regs .rcx (by decide), hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.validator := by
    dsimp only [s2]; rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by
    dsimp only [s2]; rw [hs2_regs .rdx (by decide), hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s2]; rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s2]; rw [hs2_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs1_cs g hg]
  have hf5 : e.fetch s2 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 5 i5 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip rfl
      (by rw [bytes0_size]; decide)
  let s3 := X86.step i5 s2
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_zf0, hs3_regs⟩ := step_i5 s2 hs2_live
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 9 := by
    dsimp only [s3]; rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem' : s3.mem = e.cpu.mem := by dsimp only [s3]; rw [hs3_mem, hs2_mem, hs1_mem]
  have hs3_df' : s3.flags.df = false := by dsimp only [s3]; rw [hs3_df, hs2_df, hs1_df, hdf]
  have hs3_rax : s3.regs.get .rax = 0#64 := by dsimp only [s3]; rw [hs3_regs .rax, hs2_rax]
  have hs3_rcx : s3.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
    dsimp only [s3]; rw [hs3_regs .rcx, hs2_rcx]
  have hs3_rdi : s3.regs.get .rdi = addr a.validator := by
    dsimp only [s3]; rw [hs3_regs .rdi, hs2_rdi]
  have hs3_rdx : s3.regs.get .rdx = addr a.out := by
    dsimp only [s3]; rw [hs3_regs .rdx, hs2_rdx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s3]; rw [hs3_regs .rsp, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s3]; rw [hs3_regs g, hs2_cs g hg]
  have hs3_zf : s3.flags.zf = decide (u8At m (a.validator + 88) = 0) := by
    dsimp only [s3]; rw [hs3_zf0, hs2_rdi, hs2_mem, hs1_mem, h_sl]
  have hf9 : e.fetch s3 = some i9 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 9 i9 (by rw [hs3_mem']; exact hload) hs3_rip rfl
      (by rw [bytes0_size]; decide)
  -- Common tail from base + 24: i24, i27, i29
  have tail24 : ∀ (st : Cpu),
      st.ms = none →
      st.rip = e.base + BitVec.ofNat 64 24 →
      st.mem = e.cpu.mem →
      st.flags.df = false →
      st.regs.get .rdx = addr a.out →
      st.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g) →
      st.regs.get .rax = (if ref m a then 1#64 else 0#64) →
      ∃ f, Run e.fetch st [(e.base + 24, i24), (e.base + 27, i27), (e.base + 29, i29)] f ∧
        closes 0 [(e.base + 24, i24), (e.base + 27, i27), (e.base + 29, i29)] = true ∧
        (f.regs.get .rax).toNat = Status.OK ∧
        Contract.Returned e f ∧
        f.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
    intro st hst_live hst_rip hst_mem hst_df hst_rdx hst_rsp hst_cs hst_rax
    have hf24 : e.fetch st = some i24 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base st 24 i24 (by rw [hst_mem]; exact hload) hst_rip rfl
        (by rw [bytes0_size]; decide)
    let u1 := X86.step i24 st
    obtain ⟨hu1_live, hu1_mem0, hu1_rip0, hu1_df, hu1_regs⟩ := step_i24 st hst_live
    have hu1_rip : u1.rip = e.base + BitVec.ofNat 64 27 := by
      dsimp only [u1]; rw [hu1_rip0, hst_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hu1_mem : u1.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
      dsimp only [u1]; rw [hu1_mem0, hst_mem, hst_rdx, hst_rax]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
      intro q hq hc
      exact hadm.dataApart q hq (by unfold Contract.code; rw [htext]; exact hc)
    have hl_u1 : bytesLoaded bytes0 e.base u1.mem := by
      rw [hu1_mem]
      exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out _ hfit_o hload hapart_code
    have hf27 : e.fetch u1 = some i27 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base u1 27 i27 hl_u1 hu1_rip rfl
        (by rw [bytes0_size]; decide)
    let u2 := X86.step i27 u1
    obtain ⟨hu2_live, hu2_mem0, hu2_rip0, hu2_df, hu2_rax, hu2_regs⟩ := step_xor i27 2 rfl u1 hu1_live
    have hu2_rip : u2.rip = e.base + BitVec.ofNat 64 29 := by
      dsimp only [u2]; rw [hu2_rip0, hu1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hu2_mem : u2.mem = u1.mem := hu2_mem0
    have hu2_rsp : u2.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp only [u2]; rw [hu2_regs .rsp (by decide)]; dsimp only [u1]; rw [hu1_regs .rsp, hst_rsp]
    have hu2_cs : ∀ g ∈ sysvCalleeSaved, u2.regs.get g = e.cpu.regs.get g := by
      intro g hg
      dsimp only [u2]
      rw [hu2_regs g (by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      dsimp only [u1]; rw [hu1_regs g, hst_cs g hg]
    have hu2_ret_mem : u2.mem.readSize .q (u2.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hu2_rsp, hu2_mem, hu1_mem]
      apply Mem.readN_congr
      intro j hj
      have hj8 : j < 8 := by simpa [Size.bytes] using hj
      apply writeSize_q_read_outside _ _ _ _ hfit_o
      intro hw
      have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Contract.stack Contract.stackLow
        rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
        have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
          rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
        rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact hj8
      exact (hadm.stackApart _ hstk).2.2 hw
    have hu2_retcan : canonical (u2.mem.readSize .q (u2.regs.get .rsp)) = true := by
      rw [hu2_ret_mem]; exact hretcan
    have hf29 : e.fetch u2 = some i29 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base u2 29 i29 (by rw [hu2_mem]; exact hl_u1) hu2_rip rfl
        (by rw [bytes0_size]; decide)
    let u3 := X86.step i29 u2
    obtain ⟨hu3_mem, hu3_rip, hu3_rsp, hu3_df, hu3_regs⟩ := step_i29 u2 hu2_live hu2_retcan
    refine ⟨u3, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : st.rip = e.base + 24 := hst_rip
      have h2 : u1.rip = e.base + 27 := hu1_rip
      have h3 : u2.rip = e.base + 29 := hu2_rip
      rw [← h1, ← h2, ← h3]
      exact Run.step hst_live hf24 (Run.step hu1_live hf27 (Run.step hu2_live hf29 (Run.nil u3)))
    · simp [closes, isReturn, isCall, i24, i27, i29]
    · dsimp only [u3]; rw [hu3_regs .rax (by decide), hu2_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [u3]; rw [hu3_rip, hu2_ret_mem]
      · dsimp only [u3]; rw [hu3_rsp, hu2_rsp]; rfl
      · intro g hg
        have hgr : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        dsimp only [u3]; rw [hu3_regs g hgr, hu2_cs g hg]
      · dsimp only [u3]; rw [hu3_df]; dsimp only [u2]; rw [hu2_df]; dsimp only [u1]; rw [hu1_df, hst_df]
    · dsimp only [u3]; rw [hu3_mem, hu2_mem, hu1_mem]
  -- Dispatch on branches
  by_cases hsl : u8At m (a.validator + 88) ≠ 0
  · have hcc : Cc.ne.eval s3.flags = true := by simp [Cc.eval, hs3_zf, hsl]
    have href : ref m a = false := by rw [ref_eq]; simp [hsl]
    let s4 := X86.step i9 s3
    have hcan_j : canonical (s3.rip + BitVec.ofNat 64 2 + 0xd#64) = true := by
      have h24 : e.base + BitVec.ofNat 64 9 + BitVec.ofNat 64 2 + 0xd#64 = e.base + BitVec.ofNat 64 24 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      rw [hs3_rip, h24]; exact hcan24
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ :=
      step_jcc_taken i9 .ne 0xd#64 2 rfl s3 hs3_live hcc hcan_j
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 24 := by
      dsimp only [s4]; rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by dsimp only [s4]; rw [hs4_mem0, hs3_mem']
    have hs4_df : s4.flags.df = false := by dsimp only [s4]; rw [hs4_df0, hs3_df']
    have hs4_rdx : s4.regs.get .rdx = addr a.out := by dsimp only [s4]; rw [hs4_regs, hs3_rdx]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s4]; rw [hs4_regs, hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg; dsimp only [s4]; rw [hs4_regs, hs3_cs g hg]
    have hs4_rax : s4.regs.get .rax = (if ref m a then 1#64 else 0#64) := by
      dsimp only [s4]; rw [hs4_regs, hs3_rax, href]; rfl
    obtain ⟨f, hrun24, hcl24, hok, hret, hfmem⟩ :=
      tail24 s4 hs4_live hs4_rip hs4_mem hs4_df hs4_rdx hs4_rsp hs4_cs hs4_rax
    have htr : runTrace e m a =
        [(e.base, i0), (e.base + 3#64, i3), (e.base + 5#64, i5), (e.base + 9#64, i9),
         (e.base + 24, i24), (e.base + 27, i27), (e.base + 29, i29)] := by
      unfold runTrace; simp [hsl]
    refine ⟨f, runTrace e m a, ?_, ?_, ?_, rfl, hok, hret, hfmem⟩
    · rw [← hrip0''] at hrun24
      rw [htr, ← hs1_rip, ← hs2_rip, ← hs3_rip, ← hrip0'']
      exact Run.step hlive hf0 (Run.step hs1_live hf3 (Run.step hs2_live hf5 (Run.step hs3_live hf9 hrun24)))
    · rw [htr]; simp [closes, isReturn, isCall, i0, i3, i5, i9, i24, i27, i29]
    · intro ⟨pc, ins⟩ hp; rw [htr] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h | h | h | h <;> (rw [h]; rfl)
  · have hsl0 : u8At m (a.validator + 88) = 0 := Classical.not_not.mp hsl
    have hcc9 : Cc.ne.eval s3.flags = false := by simp [Cc.eval, hs3_zf, hsl0]
    let s4 := X86.step i9 s3
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ :=
      step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcc9
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 11 := by
      dsimp only [s4]; rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by dsimp only [s4]; rw [hs4_mem0, hs3_mem']
    have hs4_df : s4.flags.df = false := by dsimp only [s4]; rw [hs4_df0, hs3_df']
    have hs4_rax : s4.regs.get .rax = 0#64 := by dsimp only [s4]; rw [hs4_regs, hs3_rax]
    have hs4_rcx : s4.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
      dsimp only [s4]; rw [hs4_regs, hs3_rcx]
    have hs4_rdi : s4.regs.get .rdi = addr a.validator := by dsimp only [s4]; rw [hs4_regs, hs3_rdi]
    have hs4_rdx : s4.regs.get .rdx = addr a.out := by dsimp only [s4]; rw [hs4_regs, hs3_rdx]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s4]; rw [hs4_regs, hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg; dsimp only [s4]; rw [hs4_regs, hs3_cs g hg]
    have hf11 : e.fetch s4 = some i11 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 11 i11 (by rw [hs4_mem]; exact hload) hs4_rip rfl
        (by rw [bytes0_size]; decide)
    let s5 := X86.step i11 s4
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df0, hs5_cf0, hs5_regs⟩ :=
      step_cmp_reg_mem i11 .rcx { base := some .rdi, disp := 0x68#64 } 4 rfl rfl s4 hs4_live
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 15 := by
      dsimp only [s5]; rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by dsimp only [s5]; rw [hs5_mem0, hs4_mem]
    have hs5_df : s5.flags.df = false := by dsimp only [s5]; rw [hs5_df0, hs4_df]
    have hs5_rax : s5.regs.get .rax = 0#64 := by dsimp only [s5]; rw [hs5_regs, hs4_rax]
    have hs5_rcx : s5.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
      dsimp only [s5]; rw [hs5_regs, hs4_rcx]
    have hs5_rdi : s5.regs.get .rdi = addr a.validator := by dsimp only [s5]; rw [hs5_regs, hs4_rdi]
    have hs5_rdx : s5.regs.get .rdx = addr a.out := by dsimp only [s5]; rw [hs5_regs, hs4_rdx]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s5]; rw [hs5_regs, hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
      intro g hg; dsimp only [s5]; rw [hs5_regs, hs4_cs g hg]
    have hs5_cf : s5.flags.cf = decide (u64At m a.epoch < u64At m (a.validator + 104)) := by
      dsimp only [s5]
      rw [hs5_cf0, hs4_rcx, hs4_mem]
      simp [Ea.addr, Ea.offset, hs4_rdi, h_ep, h_act]
    have hf15 : e.fetch s5 = some i15 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 15 i15 (by rw [hs5_mem]; exact hload) hs5_rip rfl
        (by rw [bytes0_size]; decide)
    by_cases hact : u64At m a.epoch < u64At m (a.validator + 104)
    · have hcc15 : Cc.b.eval s5.flags = true := by simp [Cc.eval, hs5_cf, hact]
      have href : ref m a = false := by rw [ref_eq]; simp [hsl0]; omega
      let s6 := X86.step i15 s5
      have hcan_j : canonical (s5.rip + BitVec.ofNat 64 2 + 7#64) = true := by
        have h24 : e.base + BitVec.ofNat 64 15 + BitVec.ofNat 64 2 + 7#64 = e.base + BitVec.ofNat 64 24 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        rw [hs5_rip, h24]; exact hcan24
      obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df0, hs6_regs⟩ :=
        step_jcc_taken i15 .b 7#64 2 rfl s5 hs5_live hcc15 hcan_j
      have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 24 := by
        dsimp only [s6]; rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.cpu.mem := by dsimp only [s6]; rw [hs6_mem0, hs5_mem]
      have hs6_df : s6.flags.df = false := by dsimp only [s6]; rw [hs6_df0, hs5_df]
      have hs6_rdx : s6.regs.get .rdx = addr a.out := by dsimp only [s6]; rw [hs6_regs, hs5_rdx]
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s6]; rw [hs6_regs, hs5_rsp]
      have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
        intro g hg; dsimp only [s6]; rw [hs6_regs, hs5_cs g hg]
      have hs6_rax : s6.regs.get .rax = (if ref m a then 1#64 else 0#64) := by
        dsimp only [s6]; rw [hs6_regs, hs5_rax, href]; rfl
      obtain ⟨f, hrun24, hcl24, hok, hret, hfmem⟩ :=
        tail24 s6 hs6_live hs6_rip hs6_mem hs6_df hs6_rdx hs6_rsp hs6_cs hs6_rax
      have htr : runTrace e m a =
          [(e.base, i0), (e.base + 3#64, i3), (e.base + 5#64, i5), (e.base + 9#64, i9),
           (e.base + 11#64, i11), (e.base + 15#64, i15), (e.base + 24, i24), (e.base + 27, i27), (e.base + 29, i29)] := by
        unfold runTrace; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; rfl
      refine ⟨f, runTrace e m a, ?_, ?_, ?_, rfl, hok, hret, hfmem⟩
      · rw [← hrip0''] at hrun24
        rw [htr, ← hs1_rip, ← hs2_rip, ← hs3_rip, ← hs4_rip, ← hs5_rip, ← hrip0'']
        exact Run.step hlive hf0 (Run.step hs1_live hf3 (Run.step hs2_live hf5
          (Run.step hs3_live hf9 (Run.step hs4_live hf11 (Run.step hs5_live hf15 hrun24)))))
      · rw [htr]; simp [closes, isReturn, isCall, i0, i3, i5, i9, i11, i15, i24, i27, i29]
      · intro ⟨pc, ins⟩ hp; rw [htr] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
    · have hle : u64At m (a.validator + 104) ≤ u64At m a.epoch := by omega
      have hcc15 : Cc.b.eval s5.flags = false := by simp [Cc.eval, hs5_cf, hact]
      let s6 := X86.step i15 s5
      obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df0, hs6_regs⟩ :=
        step_jcc_fall i15 .b 7#64 2 rfl s5 hs5_live hcc15
      have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 17 := by
        dsimp only [s6]; rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.cpu.mem := by dsimp only [s6]; rw [hs6_mem0, hs5_mem]
      have hs6_df : s6.flags.df = false := by dsimp only [s6]; rw [hs6_df0, hs5_df]
      have hs6_rax : s6.regs.get .rax = 0#64 := by dsimp only [s6]; rw [hs6_regs, hs5_rax]
      have hs6_rcx : s6.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
        dsimp only [s6]; rw [hs6_regs, hs5_rcx]
      have hs6_rdi : s6.regs.get .rdi = addr a.validator := by dsimp only [s6]; rw [hs6_regs, hs5_rdi]
      have hs6_rdx : s6.regs.get .rdx = addr a.out := by dsimp only [s6]; rw [hs6_regs, hs5_rdx]
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s6]; rw [hs6_regs, hs5_rsp]
      have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
        intro g hg; dsimp only [s6]; rw [hs6_regs, hs5_cs g hg]
      have hf17 : e.fetch s6 = some i17 := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s6 17 i17 (by rw [hs6_mem]; exact hload) hs6_rip rfl
          (by rw [bytes0_size]; decide)
      let s7 := X86.step i17 s6
      obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_df0, hs7_cf0, hs7_regs⟩ :=
        step_cmp_reg_mem i17 .rcx { base := some .rdi, disp := 0x78#64 } 4 rfl rfl s6 hs6_live
      have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 21 := by
        dsimp only [s7]; rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_mem : s7.mem = e.cpu.mem := by dsimp only [s7]; rw [hs7_mem0, hs6_mem]
      have hs7_df : s7.flags.df = false := by dsimp only [s7]; rw [hs7_df0, hs6_df]
      have hs7_rax : s7.regs.get .rax = 0#64 := by dsimp only [s7]; rw [hs7_regs, hs6_rax]
      have hs7_rdx : s7.regs.get .rdx = addr a.out := by dsimp only [s7]; rw [hs7_regs, hs6_rdx]
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s7]; rw [hs7_regs, hs6_rsp]
      have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
        intro g hg; dsimp only [s7]; rw [hs7_regs, hs6_cs g hg]
      have hs7_cf : s7.flags.cf = decide (u64At m a.epoch < u64At m (a.validator + 120)) := by
        dsimp only [s7]
        rw [hs7_cf0, hs6_rcx, hs6_mem]
        simp [Ea.addr, Ea.offset, hs6_rdi, h_ep, h_wit]
      have hf21 : e.fetch s7 = some i21 := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s7 21 i21 (by rw [hs7_mem]; exact hload) hs7_rip rfl
          (by rw [bytes0_size]; decide)
      let s8 := X86.step i21 s7
      obtain ⟨hs8_live, hs8_mem0, hs8_rip0, hs8_df0, hs8_rax0, hs8_regs⟩ := step_i21 s7 hs7_live hs7_rax
      have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 24 := by
        dsimp only [s8]; rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs8_mem : s8.mem = e.cpu.mem := by dsimp only [s8]; rw [hs8_mem0, hs7_mem]
      have hs8_df : s8.flags.df = false := by dsimp only [s8]; rw [hs8_df0, hs7_df]
      have hs8_rdx : s8.regs.get .rdx = addr a.out := by
        dsimp only [s8]; rw [hs8_regs .rdx (by decide), hs7_rdx]
      have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
        dsimp only [s8]; rw [hs8_regs .rsp (by decide), hs7_rsp]
      have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
        intro g hg; dsimp only [s8]; rw [hs8_regs g (by
          simp [sysvCalleeSaved] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs7_cs g hg]
      have href : ref m a = decide (u64At m a.epoch < u64At m (a.validator + 120)) := by
        rw [ref_eq]; simp [hsl0, hle]
      have hs8_rax : s8.regs.get .rax = (if ref m a then 1#64 else 0#64) := by
        dsimp only [s8]; rw [hs8_rax0, hs7_cf, href]
      obtain ⟨f, hrun24, hcl24, hok, hret, hfmem⟩ :=
        tail24 s8 hs8_live hs8_rip hs8_mem hs8_df hs8_rdx hs8_rsp hs8_cs hs8_rax
      have htr : runTrace e m a =
          [(e.base, i0), (e.base + 3#64, i3), (e.base + 5#64, i5), (e.base + 9#64, i9),
           (e.base + 11#64, i11), (e.base + 15#64, i15), (e.base + 17#64, i17), (e.base + 21#64, i21),
           (e.base + 24, i24), (e.base + 27, i27), (e.base + 29, i29)] := by
        unfold runTrace; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; rfl
      refine ⟨f, runTrace e m a, ?_, ?_, ?_, rfl, hok, hret, hfmem⟩
      · rw [← hrip0''] at hrun24
        rw [htr, ← hs1_rip, ← hs2_rip, ← hs3_rip, ← hs4_rip, ← hs5_rip, ← hs6_rip, ← hs7_rip, ← hrip0'']
        exact Run.step hlive hf0 (Run.step hs1_live hf3 (Run.step hs2_live hf5
          (Run.step hs3_live hf9 (Run.step hs4_live hf11 (Run.step hs5_live hf15
            (Run.step hs6_live hf17 (Run.step hs7_live hf21 hrun24)))))))
      · rw [htr]; simp [closes, isReturn, isCall, i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29]
      · intro ⟨pc, ins⟩ hp; rw [htr] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)

private def readsAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if u8At m (a.validator + 88) ≠ 0 then
    [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩]
  else if u64At m a.epoch < u64At m (a.validator + 104) then
    [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩,
     ⟨false, addr a.validator + 0x68#64, 8⟩]
  else
    [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩,
     ⟨false, addr a.validator + 0x68#64, 8⟩, ⟨false, addr a.validator + 0x78#64, 8⟩]

private theorem obs_properties (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let obs := observe e.cpu ((runTrace e m a).map Prod.snd)
    dataBytes e false obs =
      (((readsAccesses m a).flatMap DataAccess.addresses).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    dataBytes e true obs =
      ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e m a).length ≤ stepBound m a ∧
    (∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p) := by
  rcases hent with ⟨_, _, _, hfit_v, hfit_e, hfit_o, _, _⟩
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded; rw [hloaded] at hload
  have hlive := hadm.live
  have hdf := hadm.direction
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.validator := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.epoch := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := hadm.argValues 2 (by simp [argsList])
  have hcan24 : canonical (e.base + BitVec.ofNat 64 24) = true :=
    bytesLoaded_canonical_at hload 24 (by rw [bytes0_size]; decide)
  -- Common prefix step facts
  let s0 := e.cpu
  let s1 := X86.step i0 s0
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, _, hs1_regs⟩ := step_i0 s0 hlive
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    dsimp only [s1]; rw [hs1_rip0, hrip0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_rdi : s1.regs.get .rdi = addr a.validator := by
    dsimp only [s1]; rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by
    dsimp only [s1]; rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s1]; rw [hs1_regs .rsp (by decide)]
  let s2 := X86.step i3 s1
  obtain ⟨hs2_live, _, hs2_rip0, _, hs2_rax, hs2_regs⟩ := step_xor i3 2 rfl s1 hs1_live
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 5 := by
    dsimp only [s2]; rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rdi : s2.regs.get .rdi = addr a.validator := by
    dsimp only [s2]; rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by
    dsimp only [s2]; rw [hs2_regs .rdx (by decide), hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s2]; rw [hs2_regs .rsp (by decide), hs1_rsp]
  let s3 := X86.step i5 s2
  obtain ⟨hs3_live, _, hs3_rip0, _, _, hs3_regs⟩ := step_i5 s2 hs2_live
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 9 := by
    dsimp only [s3]; rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_rax : s3.regs.get .rax = 0#64 := by dsimp only [s3]; rw [hs3_regs .rax, hs2_rax]
  have hs3_rdi : s3.regs.get .rdi = addr a.validator := by dsimp only [s3]; rw [hs3_regs .rdi, hs2_rdi]
  have hs3_rdx : s3.regs.get .rdx = addr a.out := by dsimp only [s3]; rw [hs3_regs .rdx, hs2_rdx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s3]; rw [hs3_regs .rsp, hs2_rsp]
  -- Access lemmas
  have hacc0 : accessOf i0 s0 = [⟨false, addr a.epoch, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, s0, hrsi]
  have hacc3 : ∀ st, accessOf i3 st = [] := fun st => by
    simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc5 : accessOf i5 s2 = [⟨false, addr a.validator + 0x58#64, 1⟩] := by
    simp [accessOf, dataAccesses, i5, operandAccess, Ea.addr, Ea.offset, hs2_rdi]
  have hacc9 : ∀ st, accessOf i9 st = [] := fun st => by
    simp [accessOf, dataAccesses, i9]
  have hacc11 : ∀ st, st.regs.get .rdi = addr a.validator →
      accessOf i11 st = [⟨false, addr a.validator + 0x68#64, 8⟩] := fun st hr => by
    simp [accessOf, dataAccesses, i11, operandAccess, Ea.addr, Ea.offset, hr]
  have hacc15 : ∀ st, accessOf i15 st = [] := fun st => by
    simp [accessOf, dataAccesses, i15]
  have hacc17 : ∀ st, st.regs.get .rdi = addr a.validator →
      accessOf i17 st = [⟨false, addr a.validator + 0x78#64, 8⟩] := fun st hr => by
    simp [accessOf, dataAccesses, i17, operandAccess, Ea.addr, Ea.offset, hr]
  have hacc21 : ∀ st, accessOf i21 st = [] := fun st => by
    simp [accessOf, dataAccesses, i21, operandAccess]
  have hacc24 : ∀ st, st.regs.get .rdx = addr a.out →
      accessOf i24 st = [⟨true, addr a.out, 8⟩] := fun st hr => by
    simp [accessOf, dataAccesses, i24, operandAccess, Ea.addr, Ea.offset, hr]
  have hacc27 : ∀ st, accessOf i27 st = [] := fun st => by
    simp [accessOf, dataAccesses, i27, operandAccess]
  have hacc29 : ∀ st, st.regs.get .rsp = e.cpu.regs.get .rsp →
      accessOf i29 st = [⟨false, e.cpu.regs.get .rsp, 8⟩] := fun st hr => by
    simp [accessOf, dataAccesses, i29, hr]
  have hstk_sp : ∀ j, j < 8 → Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    unfold Contract.stack Contract.stackLow
    rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
    have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
      rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
    rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have hin_ep : ∀ p ∈ DataAccess.addresses ⟨false, addr a.epoch, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (within_of_add hfit_e hj)
  have hin_sl : ∀ p ∈ DataAccess.addresses ⟨false, addr a.validator + 0x58#64, 1⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [BitVec.add_zero, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl,
      addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
    left; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hin_act : ∀ p ∈ DataAccess.addresses ⟨false, addr a.validator + 0x68#64, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [show (0x68#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add,
      addr_add_nat a.validator (104 + j) (by unfold Fits at hfit_v; omega)]
    left; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hin_wit : ∀ p ∈ DataAccess.addresses ⟨false, addr a.validator + 0x78#64, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [show (0x78#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add,
      addr_add_nat a.validator (120 + j) (by unfold Fits at hfit_v; omega)]
    left; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hin_out : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_o hj
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  -- Branch split
  by_cases hsl : u8At m (a.validator + 88) ≠ 0
  · have htr : (runTrace e m a).map Prod.snd = [i0, i3, i5, i9, i24, i27, i29] := by
      unfold runTrace; simp [hsl]
    rw [htr]
    let s4 := X86.step i9 s3
    have hs4_prop : s4.ms = none ∧ s4.regs.get .rdx = addr a.out ∧ s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp only [s4]
      by_cases hc : Cc.ne.eval s3.flags = true
      · have hcan_j : canonical (s3.rip + BitVec.ofNat 64 2 + 0xd#64) = true := by
          have h24 : e.base + BitVec.ofNat 64 9 + BitVec.ofNat 64 2 + 0xd#64 = e.base + BitVec.ofNat 64 24 := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          rw [hs3_rip, h24]; exact hcan24
        obtain ⟨hl4, _, _, _, hr4⟩ := step_jcc_taken i9 .ne 0xd#64 2 rfl s3 hs3_live hc hcan_j
        exact ⟨hl4, by rw [hr4, hs3_rdx], by rw [hr4, hs3_rsp]⟩
      · have hcf : Cc.ne.eval s3.flags = false := Bool.eq_false_iff.mpr hc
        obtain ⟨hl4, _, _, _, hr4⟩ := step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcf
        exact ⟨hl4, by rw [hr4, hs3_rdx], by rw [hr4, hs3_rsp]⟩
    let s5 := X86.step i24 s4
    obtain ⟨hs5_live, _, _, _, hs5_regs⟩ := step_i24 s4 hs4_prop.1
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s5]; rw [hs5_regs, hs4_prop.2.2]
    let s6 := X86.step i27 s5
    obtain ⟨hs6_live, _, _, _, _, hs6_regs⟩ := step_xor i27 2 rfl s5 hs5_live
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp only [s6]; rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hr_acc : dataBytes e false (observe s0 [i0, i3, i5, i9, i24, i27, i29]) =
        (([⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩].flatMap DataAccess.addresses).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
        (accessOf i24 s4 ++ (accessOf i27 s5 ++ (accessOf i29 s6 ++ []))))))).filter
        (fun d : DataAccess => d.write == false)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc3, hacc5, hacc9, hacc24 s4 hs4_prop.2.1, hacc27, hacc29 s6 hs6_rsp]
      simp only [List.append_nil, List.nil_append, List.cons_append, List.filter_cons, List.filter_nil,
        beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.filter_append]
      have hsp_nil : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
          (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = [] := by
        simp only [List.filter_eq_nil_iff, DataAccess.addresses, List.mem_map, List.mem_range]
        rintro p ⟨j, hj, rfl⟩; simp [hstk_sp j hj]
      rw [hsp_nil, List.append_nil]
    have hw_eq : dataBytes e true (observe s0 [i0, i3, i5, i9, i24, i27, i29]) =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
        (accessOf i24 s4 ++ (accessOf i27 s5 ++ (accessOf i29 s6 ++ []))))))).filter
        (fun d : DataAccess => d.write == true)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc3, hacc5, hacc9, hacc24 s4 hs4_prop.2.1, hacc27, hacc29 s6 hs6_rsp]
      simp
    have hr_acc' : dataBytes e false (observe s0 [i0, i3, i5, i9, i24, i27, i29]) =
        (((readsAccesses m a).flatMap DataAccess.addresses).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      rw [hr_acc]; unfold readsAccesses; simp [hsl]
    refine ⟨hr_acc', hw_eq, ?_, ?_, ?_, ?_, ?_, hin_out⟩
    · intro p hp; rw [hr_acc] at hp
      simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp.1 with ⟨d, rfl | rfl, hdp⟩; exact hin_ep p hdp; exact hin_sl p hdp
    · intro p hp; rw [hw_eq] at hp; exact hin_out p (List.mem_filter.mp hp).1
    · simp [calls, observe, callName, i0, i3, i5, i9, i24, i27, i29]
    · unfold stackUse observe
      change (((((((0
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s0.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s6.regs.get .rsp).toNat) = 8
      rw [show s0.regs.get .rsp = e.cpu.regs.get .rsp from rfl,
        hs1_rsp, hs2_rsp, hs3_rsp, hs4_prop.2.2, hs5_rsp, hs6_rsp, h8]; decide
    · unfold runTrace stepBound; simp [hsl]
  · have hsl0 : u8At m (a.validator + 88) = 0 := Classical.not_not.mp hsl
    let s4 := X86.step i9 s3
    have hs4_prop : s4.ms = none ∧ s4.regs.get .rdi = addr a.validator ∧
        s4.regs.get .rdx = addr a.out ∧ s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
        s4.rip = e.base + BitVec.ofNat 64 11 ∨ Cc.ne.eval s3.flags = true := by
      dsimp only [s4]
      by_cases hc : Cc.ne.eval s3.flags = true
      · exact Or.inr hc
      · have hcf : Cc.ne.eval s3.flags = false := Bool.eq_false_iff.mpr hc
        obtain ⟨hl4, _, hrp4, _, hr4⟩ := step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcf
        exact Or.inl ⟨hl4, by rw [hr4, hs3_rdi], by rw [hr4, hs3_rdx], by rw [hr4, hs3_rsp],
          by rw [hrp4, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
    have hnot_cc9 : ¬(Cc.ne.eval s3.flags = true) := by
      have hzf : s3.flags.zf = true := by
        dsimp only [s3]
        have hzf0 := (step_i5 s2 hs2_live).2.2.2.2.1
        rw [hzf0, hs2_rdi, (step_xor i3 2 rfl s1 hs1_live).2.1, hs1_mem]
        rw [show (0x58#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl,
          addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
        simp only [u8At, byteAt, addr, Lantern.Reference.addr, UInt8.toNat] at hsl0
        rw [← hadm.memory (BitVec.ofNat 64 (a.validator + 88))] at hsl0
        have heq0 : s0.mem.read (addr (a.validator + 88)) = 0#8 := BitVec.eq_of_toNat_eq hsl0
        simp [heq0]
      simp [Cc.eval, hzf]
    have hs4' := hs4_prop.resolve_right hnot_cc9
    let s5 := X86.step i11 s4
    obtain ⟨hs5_live, _, hs5_rip0, _, _, hs5_regs⟩ :=
      step_cmp_reg_mem i11 .rcx { base := some .rdi, disp := 0x68#64 } 4 rfl rfl s4 hs4'.1
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 15 := by
      dsimp only [s5]; rw [hs5_rip0, hs4'.2.2.2.2, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_rdi : s5.regs.get .rdi = addr a.validator := by dsimp only [s5]; rw [hs5_regs, hs4'.2.1]
    have hs5_rdx : s5.regs.get .rdx = addr a.out := by dsimp only [s5]; rw [hs5_regs, hs4'.2.2.1]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s5]; rw [hs5_regs, hs4'.2.2.2.1]
    by_cases hact : u64At m a.epoch < u64At m (a.validator + 104)
    · have htr : (runTrace e m a).map Prod.snd = [i0, i3, i5, i9, i11, i15, i24, i27, i29] := by
        unfold runTrace; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; rfl
      rw [htr]
      let s6 := X86.step i15 s5
      have hs6_prop : s6.ms = none ∧ s6.regs.get .rdx = addr a.out ∧ s6.regs.get .rsp = e.cpu.regs.get .rsp := by
        dsimp only [s6]
        by_cases hc : Cc.b.eval s5.flags = true
        · have hcan_j : canonical (s5.rip + BitVec.ofNat 64 2 + 7#64) = true := by
            have h24 : e.base + BitVec.ofNat 64 15 + BitVec.ofNat 64 2 + 7#64 = e.base + BitVec.ofNat 64 24 := by
              rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            rw [hs5_rip, h24]; exact hcan24
          obtain ⟨hl6, _, _, _, hr6⟩ := step_jcc_taken i15 .b 7#64 2 rfl s5 hs5_live hc hcan_j
          exact ⟨hl6, by rw [hr6, hs5_rdx], by rw [hr6, hs5_rsp]⟩
        · have hcf : Cc.b.eval s5.flags = false := Bool.eq_false_iff.mpr hc
          obtain ⟨hl6, _, _, _, hr6⟩ := step_jcc_fall i15 .b 7#64 2 rfl s5 hs5_live hcf
          exact ⟨hl6, by rw [hr6, hs5_rdx], by rw [hr6, hs5_rsp]⟩
      let s7 := X86.step i24 s6
      obtain ⟨hs7_live, _, _, _, hs7_regs⟩ := step_i24 s6 hs6_prop.1
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s7]; rw [hs7_regs, hs6_prop.2.2]
      let s8 := X86.step i27 s7
      obtain ⟨_, _, _, _, _, hs8_regs⟩ := step_xor i27 2 rfl s7 hs7_live
      have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
        dsimp only [s8]; rw [hs8_regs .rsp (by decide), hs7_rsp]
      let accR : List DataAccess :=
        [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩,
         ⟨false, addr a.validator + 0x68#64, 8⟩]
      have hr_acc : dataBytes e false (observe s0 [i0, i3, i5, i9, i11, i15, i24, i27, i29]) =
          ((accR.flatMap DataAccess.addresses).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold dataBytes accessList observe
        change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
          (accessOf i11 s4 ++ (accessOf i15 s5 ++ (accessOf i24 s6 ++ (accessOf i27 s7 ++
          (accessOf i29 s8 ++ []))))))))).filter
          (fun d : DataAccess => d.write == false)).flatMap DataAccess.addresses).filter _ = _
        rw [hacc0, hacc3, hacc5, hacc9, hacc11 s4 hs4'.2.1, hacc15, hacc24 s6 hs6_prop.2.1, hacc27,
          hacc29 s8 hs8_rsp]
        simp only [List.append_nil, List.nil_append, List.cons_append, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, List.flatMap_nil, List.filter_append, accR]
        have hsp_nil : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
            (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = [] := by
          simp only [List.filter_eq_nil_iff, DataAccess.addresses, List.mem_map, List.mem_range]
          rintro p ⟨j, hj, rfl⟩; simp [hstk_sp j hj]
        rw [hsp_nil, List.append_nil]
      have hw_eq : dataBytes e true (observe s0 [i0, i3, i5, i9, i11, i15, i24, i27, i29]) =
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold dataBytes accessList observe
        change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
          (accessOf i11 s4 ++ (accessOf i15 s5 ++ (accessOf i24 s6 ++ (accessOf i27 s7 ++
          (accessOf i29 s8 ++ []))))))))).filter
          (fun d : DataAccess => d.write == true)).flatMap DataAccess.addresses).filter _ = _
        rw [hacc0, hacc3, hacc5, hacc9, hacc11 s4 hs4'.2.1, hacc15, hacc24 s6 hs6_prop.2.1, hacc27,
          hacc29 s8 hs8_rsp]
        simp
      have hr_acc' : dataBytes e false (observe s0 [i0, i3, i5, i9, i11, i15, i24, i27, i29]) =
          (((readsAccesses m a).flatMap DataAccess.addresses).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold readsAccesses; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; exact hr_acc
      refine ⟨hr_acc', hw_eq, ?_, ?_, ?_, ?_, ?_, hin_out⟩
      · intro p hp; rw [hr_acc] at hp
        simp only [List.mem_filter, List.mem_flatMap, accR, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp.1 with ⟨d, rfl | rfl | rfl, hdp⟩
        exact hin_ep p hdp; exact hin_sl p hdp; exact hin_act p hdp
      · intro p hp; rw [hw_eq] at hp; exact hin_out p (List.mem_filter.mp hp).1
      · simp [calls, observe, callName, i0, i3, i5, i9, i11, i15, i24, i27, i29]
      · unfold stackUse observe
        change (((((((((0
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s0.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s6.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s7.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s8.regs.get .rsp).toNat) = 8
        rw [show s0.regs.get .rsp = e.cpu.regs.get .rsp from rfl,
          hs1_rsp, hs2_rsp, hs3_rsp, hs4'.2.2.2.1, hs5_rsp, hs6_prop.2.2, hs7_rsp, hs8_rsp, h8]; decide
      · unfold runTrace stepBound; simp [hsl0, hact]
    · have h_ep : (e.cpu.mem.readSize .q (addr a.epoch)).toNat = u64At m a.epoch :=
        readSize_q_u64At e.cpu.mem m a.epoch hadm.memory hfit_e
      have h_act : (e.cpu.mem.readSize .q (addr a.validator + 0x68#64)).toNat =
          u64At m (a.validator + 104) := by
        rw [show (0x68#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
          addr_add_nat a.validator 104 (by unfold Fits at hfit_v; omega)]
        exact readSize_q_u64At e.cpu.mem m (a.validator + 104) hadm.memory (by unfold Fits at hfit_v ⊢; omega)
      have hs4_rcx : s4.regs.get .rcx = e.cpu.mem.readSize .q (addr a.epoch) := by
        dsimp only [s4]
        have hcf : Cc.ne.eval s3.flags = false := Bool.eq_false_iff.mpr hnot_cc9
        obtain ⟨_, _, _, _, hr4⟩ := step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcf
        rw [hr4]; dsimp only [s3]; rw [hs3_regs, hs2_regs .rcx (by decide)]
        dsimp only [s1]; rw [(step_i0 s0 hlive).2.2.2.2.1, hrsi]
      have hs4_rax : s4.regs.get .rax = 0#64 := by
        dsimp only [s4]
        have hcf : Cc.ne.eval s3.flags = false := Bool.eq_false_iff.mpr hnot_cc9
        obtain ⟨_, _, _, _, hr4⟩ := step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcf
        rw [hr4, hs3_rax]
      have hs4_mem : s4.mem = e.cpu.mem := by
        dsimp only [s4]
        have hcf : Cc.ne.eval s3.flags = false := Bool.eq_false_iff.mpr hnot_cc9
        obtain ⟨_, hm4, _, _, _⟩ := step_jcc_fall i9 .ne 0xd#64 2 rfl s3 hs3_live hcf
        rw [hm4]; dsimp only [s3]; rw [(step_i5 s2 hs2_live).2.1]
        dsimp only [s2]; rw [(step_xor i3 2 rfl s1 hs1_live).2.1, hs1_mem]
      have hs5_cf : s5.flags.cf = decide (u64At m a.epoch < u64At m (a.validator + 104)) := by
        dsimp only [s5]
        have hcf0 := (step_cmp_reg_mem i11 .rcx { base := some .rdi, disp := 0x68#64 } 4 rfl rfl s4 hs4'.1).2.2.2.2.1
        rw [hcf0, hs4_rcx, hs4_mem]
        simp [Ea.addr, Ea.offset, hs4'.2.1, h_ep, h_act]
      have hs5_rax : s5.regs.get .rax = 0#64 := by dsimp only [s5]; rw [hs5_regs, hs4_rax]
      have hnot_cc15 : ¬(Cc.b.eval s5.flags = true) := by simp [Cc.eval, hs5_cf, hact]
      have htr : (runTrace e m a).map Prod.snd = [i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29] := by
        unfold runTrace; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; rfl
      rw [htr]
      let s6 := X86.step i15 s5
      have hs6_prop : s6.ms = none ∧ s6.regs.get .rdi = addr a.validator ∧
          s6.regs.get .rdx = addr a.out ∧ s6.regs.get .rsp = e.cpu.regs.get .rsp ∧
          s6.regs.get .rax = 0#64 := by
        dsimp only [s6]
        have hcf : Cc.b.eval s5.flags = false := Bool.eq_false_iff.mpr hnot_cc15
        obtain ⟨hl6, _, _, _, hr6⟩ := step_jcc_fall i15 .b 7#64 2 rfl s5 hs5_live hcf
        exact ⟨hl6, by rw [hr6, hs5_rdi], by rw [hr6, hs5_rdx], by rw [hr6, hs5_rsp], by rw [hr6, hs5_rax]⟩
      let s7 := X86.step i17 s6
      obtain ⟨hs7_live, _, _, _, _, hs7_regs⟩ :=
        step_cmp_reg_mem i17 .rcx { base := some .rdi, disp := 0x78#64 } 4 rfl rfl s6 hs6_prop.1
      have hs7_rdx : s7.regs.get .rdx = addr a.out := by dsimp only [s7]; rw [hs7_regs, hs6_prop.2.2.1]
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s7]; rw [hs7_regs, hs6_prop.2.2.2.1]
      have hs7_rax : s7.regs.get .rax = 0#64 := by dsimp only [s7]; rw [hs7_regs, hs6_prop.2.2.2.2]
      let s8 := X86.step i21 s7
      obtain ⟨hs8_live, _, _, _, _, hs8_regs⟩ := step_i21 s7 hs7_live hs7_rax
      have hs8_rdx : s8.regs.get .rdx = addr a.out := by
        dsimp only [s8]; rw [hs8_regs .rdx (by decide), hs7_rdx]
      have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
        dsimp only [s8]; rw [hs8_regs .rsp (by decide), hs7_rsp]
      let s9 := X86.step i24 s8
      obtain ⟨hs9_live, _, _, _, hs9_regs⟩ := step_i24 s8 hs8_live
      have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by dsimp only [s9]; rw [hs9_regs, hs8_rsp]
      let s10 := X86.step i27 s9
      obtain ⟨_, _, _, _, _, hs10_regs⟩ := step_xor i27 2 rfl s9 hs9_live
      have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
        dsimp only [s10]; rw [hs10_regs .rsp (by decide), hs9_rsp]
      let accR : List DataAccess :=
        [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 0x58#64, 1⟩,
         ⟨false, addr a.validator + 0x68#64, 8⟩, ⟨false, addr a.validator + 0x78#64, 8⟩]
      have hr_acc : dataBytes e false (observe s0 [i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29]) =
          ((accR.flatMap DataAccess.addresses).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold dataBytes accessList observe
        change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
          (accessOf i11 s4 ++ (accessOf i15 s5 ++ (accessOf i17 s6 ++ (accessOf i21 s7 ++
          (accessOf i24 s8 ++ (accessOf i27 s9 ++ (accessOf i29 s10 ++ []))))))))))).filter
          (fun d : DataAccess => d.write == false)).flatMap DataAccess.addresses).filter _ = _
        rw [hacc0, hacc3, hacc5, hacc9, hacc11 s4 hs4'.2.1, hacc15, hacc17 s6 hs6_prop.2.1, hacc21,
          hacc24 s8 hs8_rdx, hacc27, hacc29 s10 hs10_rsp]
        simp only [List.append_nil, List.nil_append, List.cons_append, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, List.flatMap_nil, List.filter_append, accR]
        have hsp_nil : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
            (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = [] := by
          simp only [List.filter_eq_nil_iff, DataAccess.addresses, List.mem_map, List.mem_range]
          rintro p ⟨j, hj, rfl⟩; simp [hstk_sp j hj]
        rw [hsp_nil, List.append_nil]
      have hw_eq : dataBytes e true (observe s0 [i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29]) =
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold dataBytes accessList observe
        change (((accessOf i0 s0 ++ (accessOf i3 s1 ++ (accessOf i5 s2 ++ (accessOf i9 s3 ++
          (accessOf i11 s4 ++ (accessOf i15 s5 ++ (accessOf i17 s6 ++ (accessOf i21 s7 ++
          (accessOf i24 s8 ++ (accessOf i27 s9 ++ (accessOf i29 s10 ++ []))))))))))).filter
          (fun d : DataAccess => d.write == true)).flatMap DataAccess.addresses).filter _ = _
        rw [hacc0, hacc3, hacc5, hacc9, hacc11 s4 hs4'.2.1, hacc15, hacc17 s6 hs6_prop.2.1, hacc21,
          hacc24 s8 hs8_rdx, hacc27, hacc29 s10 hs10_rsp]
        simp
      have hr_acc' : dataBytes e false (observe s0 [i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29]) =
          (((readsAccesses m a).flatMap DataAccess.addresses).filter
            fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
        unfold readsAccesses; simp only [hsl0, ne_eq, not_true_eq_false, ↓reduceIte, hact]; exact hr_acc
      refine ⟨hr_acc', hw_eq, ?_, ?_, ?_, ?_, ?_, hin_out⟩
      · intro p hp; rw [hr_acc] at hp
        simp only [List.mem_filter, List.mem_flatMap, accR, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp.1 with ⟨d, rfl | rfl | rfl | rfl, hdp⟩
        exact hin_ep p hdp; exact hin_sl p hdp; exact hin_act p hdp; exact hin_wit p hdp
      · intro p hp; rw [hw_eq] at hp; exact hin_out p (List.mem_filter.mp hp).1
      · simp [calls, observe, callName, i0, i3, i5, i9, i11, i15, i17, i21, i24, i27, i29]
      · unfold stackUse observe
        change (((((((((((0
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s0.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s6.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s7.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s8.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s9.regs.get .rsp).toNat)
          |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s10.regs.get .rsp).toNat) = 8
        rw [show s0.regs.get .rsp = e.cpu.regs.get .rsp from rfl,
          hs1_rsp, hs2_rsp, hs3_rsp, hs4'.2.2.2.1, hs5_rsp, hs6_prop.2.2.2.1,
          hs7_rsp, hs8_rsp, hs9_rsp, hs10_rsp, h8]; decide
      · unfold runTrace stepBound; simp [hsl0, hact]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, tr, hrun, hcl, _hnc, htr_eq, hok, hret, hfmem⟩ :=
    eval_fn e m a hent hfix hadm hbound
  have hobs := obs_properties e m a hent hfix hadm hbound
  rcases hent with ⟨_, _, _, _, _, hfit_o, _, _⟩
  have hmem0 := hadm.memory
  refine ⟨⟨f, project e f tr, ⟨tr, hrun, hcl, rfl⟩⟩, ?_⟩
  rintro f' run' ⟨tr', hr', hc', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [htr_eq]
  refine ⟨?_, hret⟩
  refine
    { result := ?_
      writes := fun p hp => Or.inl (hobs.2.2.2.1 p hp)
      reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
      unchanged := fun p hnw _ _ => ?_
      rollback := fun hst _ _ => absurd hok hst
      noFailedEffects := fun hst => absurd hok hst
      calls := fun c hc => by dsimp [project] at hc; rw [hobs.2.2.2.2.1] at hc; simp at hc
      stack := by dsimp [project]; rw [hobs.2.2.2.2.2.1]; exact Nat.le_refl 8
      steps := hobs.2.2.2.2.2.2.1
      effects := rfl }
  · refine ⟨hok, ?_⟩
    dsimp [project]
    rw [hfmem]
    unfold HoldsU64 u64At
    refine ⟨by cases ref m a <;> decide, ?_⟩
    have hwr := readLE_write8 e.cpu.mem a.out (if ref m a then 1#64 else 0#64) hfit_o
    change readLE (e.cpu.mem.writeN (addr a.out) (if ref m a then 1#64 else 0#64) 8).read a.out 8 = _
    rw [hwr]
    cases ref m a <;> rfl
  · dsimp [project]
    rw [hfmem, ← hmem0 p]
    exact writeSize_q_read_outside e.cpu.mem a.out _ p hfit_o hnw

private theorem filter_pred_eq (e₁ e₂ : Contract.Env)
    (hbase : e₁.base = e₂.base) (htext : e₁.textSize = e₂.textSize)
    (hrsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) (hbound : e₁.bound = e₂.bound) :
    (fun p => !(decide (Contract.stack e₁ p)) && !(decide (Contract.code e₁ p))) =
    (fun p => !(decide (Contract.stack e₂ p)) && !(decide (Contract.code e₂ p))) := by
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack Contract.stackLow; rw [hrsp, hbound]
  have hc : decide (Contract.code e₁ p) = decide (Contract.code e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.code; rw [hbase, htext]
  rw [hs, hc]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hagree hex1 hex2
  obtain ⟨f1', tr1, hrun1, hcl1, _, htr1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', tr2, hrun2, hcl2, _, htr2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  have hobs1 := obs_properties e₁ m₁ a hent1 hfix1 hadm1 hb1
  have hobs2 := obs_properties e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  obtain ⟨hbase, htext, _heoff, hbound_eq, _hrip_eq, hrsp_eq, _hdf_eq, _harg_eq⟩ := hpub
  have hpred_eq := filter_pred_eq e₁ e₂ hbase htext hrsp_eq hbound_eq
  rcases hent1 with ⟨_, _, _, hfit_v1, hfit_e1, _, _, _⟩
  have hu8_sl : u8At m₁ (a.validator + 88) = u8At m₂ (a.validator + 88) := by
    simp only [u8At, byteAt]
    have hw : spec.readable m₁ a (addr (a.validator + 88)) := by
      left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v1; omega)]; omega
    have hm_sl : m₁ (addr (a.validator + 88)) = m₂ (addr (a.validator + 88)) := hagree _ hw (by intro h; exact h)
    rw [hm_sl]
  have hu64_eq : ∀ k, (∀ j, j < 8 → spec.readable m₁ a (addr (k + j))) → u64At m₁ k = u64At m₂ k := by
    intro k hsp
    have hm0 : m₁ (addr k) = m₂ (addr k) := by simpa using hagree _ (hsp 0 (by omega)) (by intro h; exact h)
    have hm1 : m₁ (addr (k + 1)) = m₂ (addr (k + 1)) := hagree _ (hsp 1 (by omega)) (by intro h; exact h)
    have hm2 : m₁ (addr (k + 2)) = m₂ (addr (k + 2)) := hagree _ (hsp 2 (by omega)) (by intro h; exact h)
    have hm3 : m₁ (addr (k + 3)) = m₂ (addr (k + 3)) := hagree _ (hsp 3 (by omega)) (by intro h; exact h)
    have hm4 : m₁ (addr (k + 4)) = m₂ (addr (k + 4)) := hagree _ (hsp 4 (by omega)) (by intro h; exact h)
    have hm5 : m₁ (addr (k + 5)) = m₂ (addr (k + 5)) := hagree _ (hsp 5 (by omega)) (by intro h; exact h)
    have hm6 : m₁ (addr (k + 6)) = m₂ (addr (k + 6)) := hagree _ (hsp 6 (by omega)) (by intro h; exact h)
    have hm7 : m₁ (addr (k + 7)) = m₂ (addr (k + 7)) := hagree _ (hsp 7 (by omega)) (by intro h; exact h)
    simp only [u64At, readLE, byteAt]
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 3 + 1 = k + 4 from rfl, show k + 4 + 1 = k + 5 from rfl,
      show k + 5 + 1 = k + 6 from rfl, show k + 6 + 1 = k + 7 from rfl,
      hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
  have hu64_ep : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    apply hu64_eq a.epoch; intro j hj; right; unfold Within; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e1; omega)]; omega
  have hu64_act : u64At m₁ (a.validator + 104) = u64At m₂ (a.validator + 104) := by
    apply hu64_eq (a.validator + 104); intro j hj; left; unfold Within; dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v1; omega)]; omega
  have hreads_acc_eq : readsAccesses m₁ a = readsAccesses m₂ a := by
    unfold readsAccesses; rw [hu8_sl, hu64_ep, hu64_act]
  rw [htr1, htr2]
  dsimp [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs1.1, hobs2.1, hreads_acc_eq, hpred_eq]
  · rw [hobs1.2.1, hobs2.2.1, hpred_eq]
  · rw [hobs1.2.2.2.2.1, hobs2.2.2.2.2.1]
  · unfold runTrace
    rw [hu8_sl, hu64_ep, hu64_act]
    by_cases hsl : u8At m₂ (a.validator + 88) ≠ 0
    · simp [hsl]
    · by_cases hact : u64At m₂ a.epoch < u64At m₂ (a.validator + 104) <;> simp [hsl, hact]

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
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.validator)).set .rsi (addr a.epoch)).set .rdx (addr a.out))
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
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  refine ⟨e, mem.read, a, ⟨by decide, by decide, by decide,
    by unfold Fits; decide, by unfold Fits; decide, by unfold Fits; decide,
    by unfold Apart; dsimp [a]; omega, by unfold Apart; dsimp [a]; omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := ⟨by decide, bytes0_mem_read_all⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 30; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [a] at h1 h2 <;> omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 30
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_is_slashable_validator

namespace Lantern.X86_64.lantern_is_slashable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsSlashableValidator.Args :=
  Lantern.Proofs.X86_64.lantern_is_slashable_validator.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsSlashableValidator.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_slashable_validator.stepBound

theorem equal : Lantern.Reference.IsSlashableValidator.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_slashable_validator.equal

theorem publicTrace : Lantern.Reference.IsSlashableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_slashable_validator.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsSlashableValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_slashable_validator.nonVacuity

end Lantern.X86_64.lantern_is_slashable_validator
