import LanternReference.IsEligibleForActivationQueue
import LanternModels.X86_64.lantern_is_eligible_for_activation_queueImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_eligible_for_activation_queue` on x86-64 (`x86-64-v1`),
across all 8 forks (`phase0`..`gloas`), both presets (`mainnet`, `minimal`), and all 3 OSes
(`linux`, `windows`, `macos`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_eligible_for_activation_queue
open Lantern.Reference
open Lantern.Reference.IsEligibleForActivationQueue
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.IsEligibleForActivationQueue.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def variantBytes (v : Variant) : ByteArray :=
  if v.imageIdx = 0 then bytes0 else bytes1

def forkBytes (fk : Fork) : ByteArray :=
  if 5 ≤ fk.number then bytes1 else bytes0

theorem variantBytes_eq_forkBytes {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantBytes v = forkBytes fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> rfl

def i0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
def i2 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x60#64 }) (.imm 0xffffffffffffffff#64), 5⟩
def i7 : Instr := ⟨.jcc .ne 0x15#64, 2⟩
def i9 : Instr := ⟨.mov .q (.reg .rcx false) (.imm 0x773594000#64), 10⟩
def i19 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x50#64 }) (.reg .rcx false), 4⟩
def i23 (isElectra : Bool) : Instr := ⟨.jcc (if isElectra then .b else .ne) 5#64, 2⟩
def i25 : Instr := ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩
def i30 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
def i33 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
def i35 : Instr := ⟨.ret, 1⟩

def instrAt (isElectra : Bool) : Nat → Option Instr
  | 0  => some i0
  | 2  => some i2
  | 7  => some i7
  | 9  => some i9
  | 19 => some i19
  | 23 => some (i23 isElectra)
  | 25 => some i25
  | 30 => some i30
  | 33 => some i33
  | 35 => some i35
  | _  => none

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  let isElectra := v.imageIdx ≠ 0
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt isElectra) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Contract.Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem forkBytes_size (fk : Fork) : (forkBytes fk).size = 36 := by
  unfold forkBytes; split <;> decide

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) :
    (v.imageIdx ≠ 0) = decide (5 ≤ fk.number) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> decide

/-! ## Memory & Arithmetic Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem readLE_lt (m : Lantern.Reference.Memory) (a : Nat) : ∀ n, readLE m a n < 256 ^ n
  | 0 => by simp [readLE]
  | n + 1 => by
    have ih := readLE_lt m (a + 1) n
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

private theorem readN_toNat_eq (mem : Mem) (m : Lantern.Reference.Memory) (hm : ∀ p, mem.read p = m p) :
    ∀ (n : Nat) (_h : n ≤ 8) (a : Nat),
      (mem.readN (addr a) n).toNat = readLE m a n
  | 0, _, _ => by simp [Mem.readN, readLE]
  | n + 1, hn, a => by
    have ih := readN_toNat_eq mem m hm n (by omega) (a + 1)
    have hlt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 2 ^ 56 := by
      have : n ≤ 7 := by omega
      calc 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        _ ≤ 2 ^ (8 * 7) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 56 := by decide
    have hByte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      rw [hm (addr a)]; rfl
    have hAddr : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hShift : ((mem.readN (addr (a + 1)) n) <<< 8).toNat = 256 * readLE m (a + 1) n := by
      simp only [BitVec.toNat_shiftLeft, ih, Nat.shiftLeft_eq]
      rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hOr : (((mem.readN (addr (a + 1)) n) <<< 8) ||| (mem.read (addr a)).setWidth 64).toNat =
        ((mem.readN (addr (a + 1)) n) <<< 8).toNat + (mem.read (addr a)).toNat := by
      have hByteLt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
      have hSW : ((mem.read (addr a)).setWidth 64).toNat = (mem.read (addr a)).toNat := by
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (mem.read (addr a)).toNat < 2 ^ 64)]
      have hLoZero : ∀ i < 8, ((mem.readN (addr (a + 1)) n) <<< 8).getLsbD i = false := by
        intro i hi
        simp [BitVec.getLsbD_shiftLeft, hi]
      have hHiZero : ∀ i ≥ 8, ((mem.read (addr a)).setWidth 64).getLsbD i = false := by
        intro i hi
        have h1 : (mem.read (addr a)).getLsbD i = false :=
          BitVec.getLsbD_of_ge (mem.read (addr a)) i hi
        by_cases h64 : i < 64
        · simp [h64, h1]
        · exact BitVec.getLsbD_of_ge _ i (by omega)
      have hAnd0 : ((mem.readN (addr (a + 1)) n) <<< 8) &&& ((mem.read (addr a)).setWidth 64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hi : i < 8
        · simp [hLoZero i hi]
        · simp [hHiZero i (by omega)]
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0, BitVec.toNat_add, hShift, hSW,
        Nat.mod_eq_of_lt (by omega)]
    change ((mem.readN (addr a + 1) n <<< 8) ||| (mem.read (addr a)).setWidth 64).toNat = _
    rw [hAddr, hOr, hShift, hByte, readLE, Nat.add_comm]

private theorem readSize_q_toNat_eq (mem : Mem) (m : Lantern.Reference.Memory) (hm : ∀ p, mem.read p = m p)
    (a : Nat) : (mem.readSize .q (addr a)).toNat = u64At m a :=
  readN_toNat_eq mem m hm 8 (by omega) a

private theorem writeN_read_outside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (p : Lantern.Reference.Address), ¬Within a n p →
      (mem.writeN (addr a) v n).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | n + 1, a, h, p, hp => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hp1 : ¬Within (a + 1) n p := by
      intro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
    have hNe : p ≠ addr a := by
      intro heq
      apply hp
      rw [heq, addr]
      change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + (n + 1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_refl _, by omega⟩
    rw [Mem.writeN, hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) p hp1,
      Mem.read_write_ne _ _ _ _ hNe]

private theorem writeN_read_inside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (i : Nat) (_hi : i < n),
      (mem.writeN (addr a) v n).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8)
  | 0, _, _, i, hi => by omega
  | n + 1, a, h, 0, _ => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hp : ¬Within (a + 1) n (addr a) := by
      intro ⟨h1, _⟩
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    change ((mem.write (addr a) (v.setWidth 8)).writeN (addr a + 1) (v >>> 8) n).read (addr a) =
      (v >>> 0).setWidth 8
    rw [hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) _ hp, Mem.read_write_same, BitVec.ushiftRight_zero]
  | n + 1, a, h, i + 1, hi => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hIdx : a + (i + 1) = (a + 1) + i := by omega
    rw [Mem.writeN, hAdd, hIdx, writeN_read_inside _ (v >>> 8) n (a + 1) (by omega) i (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem readLE_writeN (mem : Mem) (v : Val) (a : Nat) (ha : a + 8 ≤ 2 ^ 64) :
    readLE (fun p => (mem.writeN (addr a) v 8).read p) a 8 = v.toNat := by
  have b (i : Nat) (hi : i < 8) :
      (byteAt (fun p => (mem.writeN (addr a) v 8).read p) (a + i)).toNat =
        (v.toNat / 256 ^ i) % 256 := by
    have hr := writeN_read_inside mem v 8 a ha i hi
    show ((mem.writeN (addr a) v 8).read (addr (a + i))).toNat = _
    rw [hr, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ (8 * i) : Nat) = 256 ^ i by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := b 0 (by omega); have b1 := b 1 (by omega)
  have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega)
  have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

/-! ## Single-Instruction Step Lemmas -/

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem isZero_q_sub_eq (a b : Val) :
    Value.isZero .q (Flags.subResult .q a b) = decide (a = b) := by
  simp only [Flags.subResult, Value.isZero, trunc_q, BEq.beq, decide_eq_decide]
  bv_omega

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_xor_eax_end (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i33 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) :=
  step_xor_eax s hlive

private theorem step_cmp_elig (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2 s
    let lhs := s.mem.readSize .q (s.regs.get .rdi + 0x60#64)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (lhs = 0xffffffffffffffff#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i2 s =
      (s.setFlags (Flags.sub .q
        (s.mem.readSize .q (s.regs.get .rdi + 0x60#64))
        0xffffffffffffffff#64 s.flags)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult]
  exact isZero_q_sub_eq _ _

private theorem step_jcc_ne_21_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false)
    (hcan : canonical (s.rip + 2#64 + 0x15#64) = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x15#64 ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcc : Cc.ne.eval s.flags = true := by simp [Cc.eval, hzf]
  have heq : X86.step i7 s = { s with rip := s.rip + 2#64 + 0x15#64 } := by
    simp [X86.step, hstop, i7, Op.lockIllegal, hcc, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_ne_21_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcc : Cc.ne.eval s.flags = false := by simp [Cc.eval, hzf]
  have heq : X86.step i7 s = s.setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, hcc]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_rcx_const (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i9 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 10#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 0x773594000#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i9 s = (s.setReg .q .rcx (0x773594000#64)).setRip (s.rip + 10#64) := by
    simp [X86.step, hstop, i9, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_cmp_bal (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    let lhs := s.mem.readSize .q (s.regs.get .rdi + 0x50#64)
    let rhs := s.regs.get .rcx
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (lhs = rhs) ∧
    s'.flags.cf = decide (lhs.toNat < rhs.toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      (s.setFlags (Flags.sub .q
        (s.mem.readSize .q (s.regs.get .rdi + 0x50#64))
        (s.regs.get .rcx) s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult]
    exact isZero_q_sub_eq _ _
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF, uval_q]

private theorem step_jcc_bal_taken (isElectra : Bool) (s : Cpu) (hlive : s.ms = none)
    (hcond : (if isElectra then s.flags.cf else !s.flags.zf) = true)
    (hcan : canonical (s.rip + 2#64 + 5#64) = true) :
    let s' := X86.step (i23 isElectra) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 5#64 ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  cases isElectra
  · have hcc : Cc.ne.eval s.flags = true := by simpa [Cc.eval] using hcond
    have heq : X86.step (i23 false) s = { s with rip := s.rip + 2#64 + 5#64 } := by
      simp [X86.step, hstop, i23, Op.lockIllegal, hcc, Cpu.setRipChecked, hcan]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcc : Cc.b.eval s.flags = true := by simpa [Cc.eval] using hcond
    have heq : X86.step (i23 true) s = { s with rip := s.rip + 2#64 + 5#64 } := by
      simp [X86.step, hstop, i23, Op.lockIllegal, hcc, Cpu.setRipChecked, hcan]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_bal_fall (isElectra : Bool) (s : Cpu) (hlive : s.ms = none)
    (hcond : (if isElectra then s.flags.cf else !s.flags.zf) = false) :
    let s' := X86.step (i23 isElectra) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  cases isElectra
  · have hcc : Cc.ne.eval s.flags = false := by simpa [Cc.eval] using hcond
    have heq : X86.step (i23 false) s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i23, Op.lockIllegal, hcc]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcc : Cc.b.eval s.flags = false := by simpa [Cc.eval] using hcond
    have heq : X86.step (i23 true) s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i23, Op.lockIllegal, hcc]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_eax_1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have h1 : Value.trunc .d 1#64 = 1#64 := by decide
  have heq : X86.step i25 s = (s.setReg .d .rax 1#64).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i25, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, h1]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_store_out (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i30 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i30 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i30, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i35 s
    s'.ms = none ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i35 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i35, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

/-! ## Filter Helpers for Trace Projection -/

private def nonStackCodeFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Contract.stack e p)) && !(decide (Contract.code e p))

private theorem nonStackCodeFilter_eq (e₁ e₂ : Contract.Env)
    (hbase : e₁.base = e₂.base) (hsz : e₁.textSize = e₂.textSize)
    (hbnd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    nonStackCodeFilter e₁ = nonStackCodeFilter e₂ := by
  funext p
  simp only [nonStackCodeFilter]
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, Contract.stackLow, hbnd, hrsp]
  have hc : Contract.code e₁ p ↔ Contract.code e₂ p := by
    simp [Contract.code, hbase, hsz]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hc]

private theorem rsp_diff_le_8 (r : Val) : (r + 8 - r).toNat ≤ 8 := by bv_omega

private theorem dataBytes_eq_filter (e : Contract.Env) (obs : List (Cpu × Instr)) :
    Contract.dataBytes e false obs =
      (((accessList obs).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (nonStackCodeFilter e) := rfl

/-! ## Symbolic Execution & Trace Projection -/

private theorem tail_from_30 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hout_fit : Fits a.out 8)
    (hbound : e.bound = 8)
    (bs : ByteArray) (hbs_sz : bs.size = 36) (htext_sz : e.textSize = 36) (isElectra : Bool)
    (hfetch' : e.fetch = fetchAt bs (instrAt isElectra) e.base)
    (hpc_add : ∀ k n : Nat, (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n))
    (st : Cpu) (vOut : Val)
    (hst_live : st.ms = none)
    (hst_load : bytesLoaded bs e.base st.mem)
    (hst_mem : ∀ p, st.mem.read p = m p)
    (hst_rip : st.rip = e.base + BitVec.ofNat 64 30)
    (hst_rsi : st.regs.get .rsi = addr a.out)
    (hst_rax : st.regs.get .rax = vOut)
    (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp)
    (hst_cs : ∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g)
    (hst_df : st.flags.df = false) :
    ∃ f tr_tail, Run e.fetch st tr_tail f ∧
      closes 0 tr_tail = true ∧
      tr_tail.length = 3 ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out vOut.toNat ∧
      (∀ p, ¬spec.writable m a p → f.mem.read p = m p) ∧
      Returned e f ∧
      (Contract.dataBytes e false (Contract.observe st (tr_tail.map Prod.snd)) = [] ∧
       Contract.dataBytes e true (Contract.observe st (tr_tail.map Prod.snd)) =
         ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) ∧
       Contract.calls e (Contract.observe st (tr_tail.map Prod.snd)) = [] ∧
       ∀ x ∈ Contract.observe st (tr_tail.map Prod.snd),
         (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) := by
  have hfa : e.fetch st = some i30 := by
    rw [hfetch']
    exact fetchAt_of_loaded bs (instrAt isElectra) e.base st 30 i30 hst_load hst_rip rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨sa, hsa_eq⟩ : ∃ sa, sa = X86.step i30 st := ⟨_, rfl⟩
  obtain ⟨hlive_a, hmem_a, hrip_a, hdf_a, hregs_a⟩ := step_store_out st hst_live
  rw [← hsa_eq] at hlive_a hmem_a hrip_a hdf_a hregs_a
  have hrip_a' : sa.rip = e.base + BitVec.ofNat 64 33 := by rw [hrip_a, hst_rip, hpc_add]
  have hmem_a_eq : ∀ p, sa.mem.read p =
      (if Within a.out 8 p then (st.mem.writeSize .q (addr a.out) vOut).read p else m p) := by
    intro p
    have hm_eq : sa.mem = st.mem.writeSize .q (addr a.out) vOut := by rw [hmem_a, hst_rsi, hst_rax]
    rw [hm_eq]
    by_cases hw : Within a.out 8 p
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have hout := writeN_read_outside st.mem vOut 8 a.out hout_fit p hw
      change (st.mem.writeN (addr a.out) vOut 8).read p = m p
      rw [hout, hst_mem p]
  have hload_a : bytesLoaded bs e.base sa.mem := by
    refine ⟨hst_load.1, fun k => ?_⟩
    refine ⟨(hst_load.2 k).1, ?_⟩
    have hnc : ¬spec.writable m a (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart _ hw
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hk36 : k.val < 36 := Nat.lt_of_lt_of_eq k.isLt hbs_sz
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), htext_sz]
      exact hk36
    change ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) at hnc
    have hite : (if Within a.out 8 (e.base + BitVec.ofNat 64 k.val) then (st.mem.writeSize .q (addr a.out) vOut).read (e.base + BitVec.ofNat 64 k.val) else m (e.base + BitVec.ofNat 64 k.val)) = m (e.base + BitVec.ofNat 64 k.val) := by simp only [hnc, ↓reduceIte]
    rw [hmem_a_eq, hite, ← hst_mem, (hst_load.2 k).2]
  have hfb : e.fetch sa = some i33 := by
    rw [hfetch']
    exact fetchAt_of_loaded bs (instrAt isElectra) e.base sa 33 i33 hload_a hrip_a' rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨sb, hsb_eq⟩ : ∃ sb, sb = X86.step i33 sa := ⟨_, rfl⟩
  obtain ⟨hlive_b, hmem_b, hrip_b, hdf_b, hrax_b, hregs_b⟩ :=
    step_xor_eax_end sa hlive_a
  rw [← hsb_eq] at hlive_b hmem_b hrip_b hdf_b hrax_b hregs_b
  have hrip_b' : sb.rip = e.base + BitVec.ofNat 64 35 := by rw [hrip_b, hrip_a', hpc_add]
  have hload_b : bytesLoaded bs e.base sb.mem := by rw [hmem_b]; exact hload_a
  have hrsp_sb : sb.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hregs_b .rsp (by decide), hregs_a, hst_rsp]
  have hnstk : ∀ j < 8, ¬spec.writable m a (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow
      rw [hbound]
      have hsub : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat = j := by
        have : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
        rw [this, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; exact hj
    exact (hadm.stackApart _ hstk).2.2 hw
  have hmem_rsp : ∀ j < 8, sb.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
      e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    have hnw : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := hnstk j hj
    have hite : (if Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) then (st.mem.writeSize .q (addr a.out) vOut).read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) else m (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) = m (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by simp only [hnw, ↓reduceIte]
    rw [hmem_b, hmem_a_eq _, hite]
    exact (hadm.memory _).symm
  have hrs_eq : sb.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply BitVec.eq_of_toNat_eq
    have hsb_u : (sb.mem.readSize .q (addr (e.cpu.regs.get .rsp).toNat)).toNat =
        u64At (fun p => sb.mem.read p) (e.cpu.regs.get .rsp).toNat :=
      readSize_q_toNat_eq sb.mem _ (fun _ => rfl) _
    have he_u : (e.cpu.mem.readSize .q (addr (e.cpu.regs.get .rsp).toNat)).toNat =
        u64At (fun p => e.cpu.mem.read p) (e.cpu.regs.get .rsp).toNat :=
      readSize_q_toNat_eq e.cpu.mem _ (fun _ => rfl) _
    have haddr_rsp : addr (e.cpu.regs.get .rsp).toNat = e.cpu.regs.get .rsp :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← haddr_rsp, hsb_u, he_u]
    have hsb_eq_e : ∀ j < 8, byteAt (fun p => sb.mem.read p) ((e.cpu.regs.get .rsp).toNat + j) =
        byteAt (fun p => e.cpu.mem.read p) ((e.cpu.regs.get .rsp).toNat + j) := by
      intro j hj
      have had : addr ((e.cpu.regs.get .rsp).toNat + j) = e.cpu.regs.get .rsp + BitVec.ofNat 64 j := by
        rw [← addr_add_nat, haddr_rsp]
      simp only [byteAt, had]
      exact congrArg (fun b => (⟨b⟩ : UInt8)) (hmem_rsp j hj)
    have b0 := hsb_eq_e 0 (by omega); have b1 := hsb_eq_e 1 (by omega)
    have b2 := hsb_eq_e 2 (by omega); have b3 := hsb_eq_e 3 (by omega)
    have b4 := hsb_eq_e 4 (by omega); have b5 := hsb_eq_e 5 (by omega)
    have b6 := hsb_eq_e 6 (by omega); have b7 := hsb_eq_e 7 (by omega)
    simp only [Nat.add_zero] at b0
    simp only [u64At, readLE, Nat.add_assoc]
    rw [b0, b1, b2, b3, b4, b5, b6, b7]
  have hret_can : canonical (sb.mem.readSize .q (sb.regs.get .rsp)) = true := by
    rw [hrsp_sb, hrs_eq]; exact hadm.returnCanonical
  have hfc : e.fetch sb = some i35 := by
    rw [hfetch']
    exact fetchAt_of_loaded bs (instrAt isElectra) e.base sb 35 i35 hload_b hrip_b' rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨sc, hsc_eq⟩ : ∃ sc, sc = X86.step i35 sb := ⟨_, rfl⟩
  obtain ⟨hlive_c, hrip_c, hrsp_c, hregs_c, hmem_c, hdf_c⟩ := step_ret sb hlive_b hret_can
  rw [← hsc_eq] at hlive_c hrip_c hrsp_c hregs_c hmem_c hdf_c
  have hrun_tail : Run e.fetch st [(st.rip, i30), (sa.rip, i33), (sb.rip, i35)] sc := by
    refine .step hst_live hfa ?_; rw [← hsa_eq]
    refine .step hlive_a hfb ?_; rw [← hsb_eq]
    refine .step hlive_b hfc ?_; rw [← hsc_eq]
    exact .nil sc
  have hclo_tail : closes 0 [(st.rip, i30), (sa.rip, i33), (sb.rip, i35)] = true := by
    simp [closes, isReturn, isCall, i30, i33, i35]
  have hmem_sc : ∀ p, sc.mem.read p = sa.mem.read p := by intro p; rw [hmem_c, hmem_b]
  have hhold : HoldsU64 sc.mem.read a.out vOut.toNat := by
    refine ⟨vOut.isLt, ?_⟩
    change u64At (fun p => sc.mem.read p) a.out = vOut.toNat
    have heq_mem : (fun p => sc.mem.read p) = fun p => (st.mem.writeN (addr a.out) vOut 8).read p := by
      funext p; rw [hmem_sc p, hmem_a, hst_rsi, hst_rax]; rfl
    rw [heq_mem]
    exact readLE_writeN st.mem vOut a.out hout_fit
  have hinch : ∀ p, ¬spec.writable m a p → sc.mem.read p = m p := by
    intro p hnw
    have hnw' : ¬Within a.out 8 p := hnw
    have hite : (if Within a.out 8 p then (st.mem.writeSize .q (addr a.out) vOut).read p else m p) = m p := by simp only [hnw', ↓reduceIte]
    rw [hmem_sc p, hmem_a_eq p, hite]
  have hret_cond : Returned e sc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrip_c, hrsp_sb, hrs_eq]
    · rw [hrsp_c, hrsp_sb]
    · intro g hg
      have hg_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hregs_c g hg_rsp, hregs_b g hg_rax, hregs_a, hst_cs g hg]
    · rw [hdf_c, hdf_b, hdf_a, hst_df]
  have hrax_c : (sc.regs.get .rax).toNat = Status.OK := by
    rw [hregs_c .rax (by decide), hrax_b]; rfl
  have hobs_tail : Contract.observe st [i30, i33, i35] = [(st, i30), (sa, i33), (sb, i35)] := by
    simp [Contract.observe, hsa_eq, hsb_eq]
  have hreads_tail : Contract.dataBytes e false (Contract.observe st [i30, i33, i35]) = [] := by
    rw [hobs_tail]
    have ha0 : (accessOf i30 st).filter (·.write == false) = [] := by
      simp [accessOf, dataAccesses, i30, operandAccess]
    have hb0 : (accessOf i33 sa).filter (·.write == false) = [] := by
      simp [accessOf, dataAccesses, i33, operandAccess]
    have hret := (ret_accesses_filtered e sb i35 rfl (by omega) (by rw [hbound]; decide) hrsp_sb).1
    unfold Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [ha0, hb0]
    simpa using hret
  have hwrites_tail : Contract.dataBytes e true (Contract.observe st [i30, i33, i35]) =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) := by
    rw [hobs_tail]
    have ha0 : (accessOf i30 st).filter (·.write == true) = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i30, operandAccess, Ea.addr, Ea.offset, hst_rsi]
    have hb0 : (accessOf i33 sa).filter (·.write == true) = [] := by
      simp [accessOf, dataAccesses, i33, operandAccess]
    have hret := (ret_accesses_filtered e sb i35 rfl (by omega) (by rw [hbound]; decide) hrsp_sb).2
    unfold Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [ha0, hb0]
    simp only [List.nil_append]
    have hout_filt : ∀ p ∈ ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j),
        (!(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = true := by
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hwin : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
        change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
        rw [addr_add_nat]
        unfold Within
        have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      have hnstk : ¬Contract.stack e (addr a.out + BitVec.ofNat 64 j) :=
        fun hs => (hadm.stackApart _ hs).2.2 hwin
      have hncode : ¬Contract.code e (addr a.out + BitVec.ofNat 64 j) :=
        hadm.dataApart _ hwin
      simp [hnstk, hncode]
    have hc0 : (List.filter (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p)))
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j)) =
        (List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j :=
      List.filter_eq_self.mpr hout_filt
    have hc_ret : (accessOf i35 sb).filter (·.write == true) = [] := by
      simp [accessOf, dataAccesses, i35]
    rw [hc_ret]
    simpa [DataAccess.addresses] using hc0
  have hcalls_tail : Contract.calls e (Contract.observe st [i30, i33, i35]) = [] := by
    rw [hobs_tail]
    exact calls_eq_nil_of_no_call e _ (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl)
  have hstk_tail : ∀ x ∈ Contract.observe st ([(st.rip, i30), (sa.rip, i33), (sb.rip, i35)].map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 := by
    rw [show ([(st.rip, i30), (sa.rip, i33), (sb.rip, i35)].map Prod.snd) = [i30, i33, i35] from rfl]
    rw [hobs_tail]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hst_rsp]; exact rsp_diff_le_8 _
    · rw [hregs_a, hst_rsp]; exact rsp_diff_le_8 _
    · rw [hrsp_sb]; exact rsp_diff_le_8 _
  exact ⟨sc, [(st.rip, i30), (sa.rip, i33), (sb.rip, i35)], hrun_tail, hclo_tail, rfl,
    hrax_c, hhold, hinch, hret_cond, hreads_tail, hwrites_tail, hcalls_tail, hstk_tail⟩


set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hb : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset a.fork)
    (hent : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      (Contract.project e f tr).status = Status.OK ∧
      HoldsU64 (Contract.project e f tr).after a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬Contract.stack e p →
        (Contract.project e f tr).after p = m p) ∧
      (∀ p ∈ (Contract.project e f tr).writes, spec.writable m a p) ∧
      (∀ p ∈ (Contract.project e f tr).reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (Contract.project e f tr).calls = [] ∧
      (Contract.project e f tr).stack ≤ spec.stackBound .x86_64 m a ∧
      tr.length ≤ stepBound m a ∧
      Returned e f ∧
      (let elig := u64At m (a.validator + 96) = 2 ^ 64 - 1
       let bal := if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                  else u64At m (a.validator + 80) = 32000000000
       (Contract.project e f tr).reads =
         (if elig then
           (((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j) ++
            ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j)).filter
              (nonStackCodeFilter e)
          else
           ((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j).filter
              (nonStackCodeFilter e)) ∧
       (Contract.project e f tr).writes =
         ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) ∧
       (Contract.project e f tr).calls = [] ∧
       (Contract.project e f tr).effects = [] ∧
       (Contract.project e f tr).steps = if !elig then 6 else if !bal then 9 else 10) := by
  obtain ⟨v, hv, _hvp, hvfk, hsz, hentry, hfetch, hload_fn, _hvalid⟩ := hvm
  let bs := forkBytes a.fork
  let isElectra := decide (5 ≤ a.fork.number)
  have hbs_eq : variantBytes v = bs := variantBytes_eq_forkBytes hv a.fork hvfk
  have hisElec : (v.imageIdx ≠ 0) ↔ (isElectra = true) := by
    have := variant_imageIdx_eq hv hvfk
    simp [isElectra, ← this]
  have hfetch' : e.fetch = fetchAt bs (instrAt isElectra) e.base := by
    rw [hfetch, hbs_eq]
    congr 1
    funext off
    cases h : isElectra
    · have hne : ¬(v.imageIdx ≠ 0) := by simp [hisElec, h]
      simp [instrAt, hne]
    · have hne : v.imageIdx ≠ 0 := by simp [hisElec, h]
      simp [instrAt, hne]
  have hload : bytesLoaded bs e.base e.cpu.mem := by
    rw [← hbs_eq, ← hload_fn]
    exact hadm.loaded
  have hbs_sz : bs.size = 36 := forkBytes_size a.fork
  have hsz : e.textSize = 36 := by rw [hsz, hbs_eq]; exact hbs_sz
  have hbound : e.bound = 8 := by rw [hb]; rfl
  obtain ⟨_hval_al, hval_fit, _hout_al, hout_fit, _hapart⟩ := hent
  have hrdi : e.cpu.regs.get .rdi = addr a.validator := by
    have h0 := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h0
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    have h1 := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h1
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    simpa [hentry] using hadm.pc
  have hcan30 : canonical (e.base + BitVec.ofNat 64 30) = true :=
    bytesLoaded_canonical_at hload 30 (by rw [hbs_sz]; decide)
  have hpc_add (k n : Nat) :
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- Step 0 (off 0): xor eax, eax
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch']
    exact fetchAt_of_loaded bs (instrAt isElectra) e.base e.cpu 0 i0 hload hrip0 rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hregs1⟩ := step_xor_eax e.cpu hadm.live
  rw [← hs1_eq] at hlive1 hmem1 hrip1 hdf1 hrax1 hregs1
  have hrip1' : s1.rip = e.base + BitVec.ofNat 64 2 := by rw [hrip1, hrip0, hpc_add]
  have hload1 : bytesLoaded bs e.base s1.mem := by rw [hmem1]; exact hload
  have hrdi1 : s1.regs.get .rdi = addr a.validator := by rw [hregs1 .rdi (by decide), hrdi]
  have hrsi1 : s1.regs.get .rsi = addr a.out := by rw [hregs1 .rsi (by decide), hrsi]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := hregs1 .rsp (by decide)
  have hmem_s1 : ∀ p, s1.mem.read p = m p := by intro p; rw [hmem1]; exact hadm.memory p
  -- Step 1 (off 2): cmpq $-1, 0x60(%rdi)
  have hf1 : e.fetch s1 = some i2 := by
    rw [hfetch']
    exact fetchAt_of_loaded bs (instrAt isElectra) e.base s1 2 i2 hload1 hrip1' rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i2 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hzf2, hregs2⟩ := step_cmp_elig s1 hlive1
  rw [← hs2_eq] at hlive2 hmem2 hrip2 hdf2 hzf2 hregs2
  have hrip2' : s2.rip = e.base + BitVec.ofNat 64 7 := by rw [hrip2, hrip1', hpc_add]
  have hload2 : bytesLoaded bs e.base s2.mem := by rw [hmem2]; exact hload1
  have haddr96 : s1.regs.get .rdi + 0x60#64 = addr (a.validator + 96) := by
    rw [hrdi1]; exact addr_add_nat a.validator 96
  have helig_read : (s1.mem.readSize .q (s1.regs.get .rdi + 0x60#64)).toNat = u64At m (a.validator + 96) := by
    rw [haddr96]; exact readSize_q_toNat_eq s1.mem m hmem_s1 _
  have hzf2' : s2.flags.zf = decide (u64At m (a.validator + 96) = 2 ^ 64 - 1) := by
    rw [hzf2]
    simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [helig_read] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [helig_read, h]; rfl
  have hrax2 : s2.regs.get .rax = 0#64 := by rw [hregs2]; exact hrax1
  have hrdi2 : s2.regs.get .rdi = addr a.validator := by rw [hregs2]; exact hrdi1
  have hrsi2 : s2.regs.get .rsi = addr a.out := by rw [hregs2]; exact hrsi1
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs2]; exact hrsp1
  have hmem_s2 : ∀ p, s2.mem.read p = m p := by intro p; rw [hmem2]; exact hmem_s1 p
  have hdf2' : s2.flags.df = false := by rw [hdf2, hdf1]; exact hadm.direction
  have hcs_s2 : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hregs2, hregs1 g hg_rax]
  have hreadable_within : ∀ off (hoff : off + 8 ≤ 128) (j : Nat) (_hj : j < 8),
      spec.readable m a (addr (a.validator + off) + BitVec.ofNat 64 j) := by
    intro off hoff j hj
    change Within a.validator 128 (addr (a.validator + off) + BitVec.ofNat 64 j)
    rw [addr_add_nat]
    unfold Within
    have hlt : a.validator + off + j < 2 ^ 64 := by unfold Fits at hval_fit; omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  -- Case split on `u64At m (a.validator + 96) = 2 ^ 64 - 1`
  by_cases helig : u64At m (a.validator + 96) = 2 ^ 64 - 1
  · have hzf_true : s2.flags.zf = true := by rw [hzf2', helig]; decide
    have hf2 : e.fetch s2 = some i7 := by
      rw [hfetch']
      exact fetchAt_of_loaded bs (instrAt isElectra) e.base s2 7 i7 hload2 hrip2' rfl
        (by rw [hbs_sz]; decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    obtain ⟨hlive3, hmem3, hrip3, hfl3, hregs3⟩ := step_jcc_ne_21_fall s2 hlive2 hzf_true
    rw [← hs3_eq] at hlive3 hmem3 hrip3 hfl3 hregs3
    have hrip3' : s3.rip = e.base + BitVec.ofNat 64 9 := by rw [hrip3, hrip2', hpc_add]
    have hload3 : bytesLoaded bs e.base s3.mem := by rw [hmem3]; exact hload2
    have hrax3 : s3.regs.get .rax = 0#64 := by rw [hregs3]; exact hrax2
    have hrdi3 : s3.regs.get .rdi = addr a.validator := by rw [hregs3]; exact hrdi2
    have hrsi3 : s3.regs.get .rsi = addr a.out := by rw [hregs3]; exact hrsi2
    have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs3]; exact hrsp2
    have hdf3' : s3.flags.df = false := by rw [hfl3]; exact hdf2'
    have hmem_s3 : ∀ p, s3.mem.read p = m p := by intro p; rw [hmem3]; exact hmem_s2 p
    have hcs_s3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hregs3]; exact hcs_s2 g hg
    -- Step 3 (off 9): movabs rcx, 0x773594000
    have hf3 : e.fetch s3 = some i9 := by
      rw [hfetch']
      exact fetchAt_of_loaded bs (instrAt isElectra) e.base s3 9 i9 hload3 hrip3' rfl
        (by rw [hbs_sz]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    obtain ⟨hlive4, hmem4, hrip4, hdf4, hrcx4, hregs4⟩ := step_mov_rcx_const s3 hlive3
    rw [← hs4_eq] at hlive4 hmem4 hrip4 hdf4 hrcx4 hregs4
    have hrip4' : s4.rip = e.base + BitVec.ofNat 64 19 := by rw [hrip4, hrip3', hpc_add]
    have hload4 : bytesLoaded bs e.base s4.mem := by rw [hmem4]; exact hload3
    have hrax4 : s4.regs.get .rax = 0#64 := by rw [hregs4 .rax (by decide)]; exact hrax3
    have hrdi4 : s4.regs.get .rdi = addr a.validator := by rw [hregs4 .rdi (by decide)]; exact hrdi3
    have hrsi4 : s4.regs.get .rsi = addr a.out := by rw [hregs4 .rsi (by decide)]; exact hrsi3
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs4 .rsp (by decide)]; exact hrsp3
    have hdf4' : s4.flags.df = false := by rw [hdf4]; exact hdf3'
    have hmem_s4 : ∀ p, s4.mem.read p = m p := by intro p; rw [hmem4]; exact hmem_s3 p
    -- Step 4 (off 19): cmp [rdi + 0x50], rcx
    have hf4 : e.fetch s4 = some i19 := by
      rw [hfetch']
      exact fetchAt_of_loaded bs (instrAt isElectra) e.base s4 19 i19 hload4 hrip4' rfl
        (by rw [hbs_sz]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    obtain ⟨hlive5, hmem5, hrip5, hdf5, hzf5, hcf5, hregs5⟩ := step_cmp_bal s4 hlive4
    rw [← hs5_eq] at hlive5 hmem5 hrip5 hdf5 hzf5 hcf5 hregs5
    have hrip5' : s5.rip = e.base + BitVec.ofNat 64 23 := by rw [hrip5, hrip4', hpc_add]
    have hload5 : bytesLoaded bs e.base s5.mem := by rw [hmem5]; exact hload4
    have haddr80 : s4.regs.get .rdi + 0x50#64 = addr (a.validator + 80) := by
      rw [hrdi4]; exact addr_add_nat a.validator 80
    have hbal_read : (s4.mem.readSize .q (s4.regs.get .rdi + 0x50#64)).toNat = u64At m (a.validator + 80) := by
      rw [haddr80]; exact readSize_q_toNat_eq s4.mem m hmem_s4 _
    have hzf5' : s5.flags.zf = decide (u64At m (a.validator + 80) = 32000000000) := by
      rw [hzf5, hrcx4]
      simp only [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rw [hbal_read] at this; exact this
      · intro h; apply BitVec.eq_of_toNat_eq; rw [hbal_read, h]; rfl
    have hcf5' : s5.flags.cf = decide (u64At m (a.validator + 80) < 32000000000) := by
      rw [hcf5, hrcx4, hbal_read]; rfl
    have hrax5 : s5.regs.get .rax = 0#64 := by rw [hregs5]; exact hrax4
    have hrsi5 : s5.regs.get .rsi = addr a.out := by rw [hregs5]; exact hrsi4
    have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs5]; exact hrsp4
    have hdf5' : s5.flags.df = false := by rw [hdf5]; exact hdf4'
    have hmem_s5 : ∀ p, s5.mem.read p = m p := by intro p; rw [hmem5]; exact hmem_s4 p
    have hcs_s5 : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hg_rcx : g ≠ .rcx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hregs5, hregs4 g hg_rcx]; exact hcs_s3 g hg
    let bal : Prop := if 5 ≤ a.fork.number then 32000000000 ≤ u64At m (a.validator + 80)
                      else u64At m (a.validator + 80) = 32000000000
    have hcond_eq : (if isElectra then s5.flags.cf else !s5.flags.zf) = !decide bal := by
      by_cases hfk : 5 ≤ a.fork.number
      · have his : isElectra = true := by simp [isElectra, hfk]
        simp only [his, ↓reduceIte, hcf5', bal, hfk]
        cases hlt : decide (u64At m (a.validator + 80) < 32000000000) <;>
          simp_all [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
      · have his : isElectra = false := by simp [isElectra, hfk]
        simp only [his, Bool.false_eq_true, ↓reduceIte, hzf5', bal, hfk]
    have hprefix_obs :
        Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra] =
          [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9), (s4, i19), (s5, i23 isElectra)] := by
      simp [Contract.observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
    have hreads_prefix :
        Contract.dataBytes e false (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]) =
          (((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j)).filter
             (nonStackCodeFilter e) := by
      rw [hprefix_obs, dataBytes_eq_filter]
      have ha0 : (accessOf i0 e.cpu).filter (·.write == false) = [] := by
        simp [accessOf, dataAccesses, i0, operandAccess]
      have ha1 : (accessOf i2 s1).filter (·.write == false) = [⟨false, addr (a.validator + 96), 8⟩] := by
        simp [accessOf, dataAccesses, i2, operandAccess, Ea.addr, Ea.offset, haddr96]
      have ha2 : (accessOf i7 s2).filter (·.write == false) = [] := by
        simp [accessOf, dataAccesses, i7]
      have ha3 : (accessOf i9 s3).filter (·.write == false) = [] := by
        simp [accessOf, dataAccesses, i9, operandAccess]
      have ha4 : (accessOf i19 s4).filter (·.write == false) = [⟨false, addr (a.validator + 80), 8⟩] := by
        simp [accessOf, dataAccesses, i19, operandAccess, Ea.addr, Ea.offset, haddr80]
      have ha5 : (accessOf (i23 isElectra) s5).filter (·.write == false) = [] := by
        cases isElectra <;> simp [accessOf, dataAccesses, i23]
      unfold accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [ha0, ha1, ha2, ha3, ha4, ha5]
      simp [DataAccess.addresses]
    have hwrites_prefix :
        Contract.dataBytes e true (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]) = [] := by
      rw [hprefix_obs]
      have ha0 : (accessOf i0 e.cpu).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i0, operandAccess]
      have ha1 : (accessOf i2 s1).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i2, operandAccess]
      have ha2 : (accessOf i7 s2).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i7]
      have ha3 : (accessOf i9 s3).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i9, operandAccess]
      have ha4 : (accessOf i19 s4).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i19, operandAccess]
      have ha5 : (accessOf (i23 isElectra) s5).filter (·.write == true) = [] := by
        cases isElectra <;> simp [accessOf, dataAccesses, i23]
      unfold Contract.dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [ha0, ha1, ha2, ha3, ha4, ha5]
      rfl
    have hcalls_prefix :
        Contract.calls e (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]) = [] := by
      rw [hprefix_obs]
      exact calls_eq_nil_of_no_call e _ (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hreads_in_prefix :
        ∀ p ∈ Contract.dataBytes e false (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]),
          spec.readable m a p ∨ spec.writable m a p := by
      intro p hp
      rw [hreads_prefix] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl (hreadable_within 96 (by omega) j hj)
      · exact Or.inl (hreadable_within 80 (by omega) j hj)
    have hf5 : e.fetch s5 = some (i23 isElectra) := by
      rw [hfetch']
      exact fetchAt_of_loaded bs (instrAt isElectra) e.base s5 23 (i23 isElectra) hload5 hrip5' rfl
        (by rw [hbs_sz]; cases isElectra <;> decide)
    by_cases hbal : bal
    · have hcond_false : (if isElectra then s5.flags.cf else !s5.flags.zf) = false := by
        rw [hcond_eq, decide_eq_true hbal]; rfl
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step (i23 isElectra) s5 := ⟨_, rfl⟩
      obtain ⟨hlive6, hmem6, hrip6, hfl6, hregs6⟩ := step_jcc_bal_fall isElectra s5 hlive5 hcond_false
      rw [← hs6_eq] at hlive6 hmem6 hrip6 hfl6 hregs6
      have hrip6' : s6.rip = e.base + BitVec.ofNat 64 25 := by rw [hrip6, hrip5', hpc_add]
      have hload6 : bytesLoaded bs e.base s6.mem := by rw [hmem6]; exact hload5
      have hrsi6 : s6.regs.get .rsi = addr a.out := by rw [hregs6]; exact hrsi5
      have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs6]; exact hrsp5
      have hdf6' : s6.flags.df = false := by rw [hfl6]; exact hdf5'
      have hmem_s6 : ∀ p, s6.mem.read p = m p := by intro p; rw [hmem6]; exact hmem_s5 p
      have hcs_s6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
        intro g hg; rw [hregs6]; exact hcs_s5 g hg
      have hf6 : e.fetch s6 = some i25 := by
        rw [hfetch']
        exact fetchAt_of_loaded bs (instrAt isElectra) e.base s6 25 i25 hload6 hrip6' rfl
          (by rw [hbs_sz]; decide)
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i25 s6 := ⟨_, rfl⟩
      obtain ⟨hlive7, hmem7, hrip7, hdf7, hrax7, hregs7⟩ := step_mov_eax_1 s6 hlive6
      rw [← hs7_eq] at hlive7 hmem7 hrip7 hdf7 hrax7 hregs7
      have hrip7' : s7.rip = e.base + BitVec.ofNat 64 30 := by rw [hrip7, hrip6', hpc_add]
      have hload7 : bytesLoaded bs e.base s7.mem := by rw [hmem7]; exact hload6
      have hmem_s7 : ∀ p, s7.mem.read p = m p := by intro p; rw [hmem7]; exact hmem_s6 p
      have hrsi7 : s7.regs.get .rsi = addr a.out := by rw [hregs7 .rsi (by decide)]; exact hrsi6
      have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs7 .rsp (by decide)]; exact hrsp6
      have hdf7' : s7.flags.df = false := by rw [hdf7]; exact hdf6'
      have hcs_s7 : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hregs7 g hg_rax]; exact hcs_s6 g hg
      obtain ⟨f, tr_tail, hrun_t, hclo_t, hlen_t, hrax_f, hhold_f, hinch_f, hret_f,
          hreads_t, hwrites_t, hcalls_t, hstk_t⟩ :=
        tail_from_30 e m a hadm hout_fit hbound bs hbs_sz hsz isElectra hfetch' hpc_add s7 1#64 hlive7 hload7 hmem_s7 hrip7' hrsi7 hrax7 hrsp7 hcs_s7 hdf7'
      let tr_pre : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7), (s3.rip, i9),
         (s4.rip, i19), (s5.rip, i23 isElectra), (s6.rip, i25)]
      have hrun_pre : Run e.fetch e.cpu tr_pre s7 := by
        refine .step hadm.live hf0 ?_; rw [← hs1_eq]
        refine .step hlive1 hf1 ?_; rw [← hs2_eq]
        refine .step hlive2 hf2 ?_; rw [← hs3_eq]
        refine .step hlive3 hf3 ?_; rw [← hs4_eq]
        refine .step hlive4 hf4 ?_; rw [← hs5_eq]
        refine .step hlive5 hf5 ?_; rw [← hs6_eq]
        refine .step hlive6 hf6 ?_; rw [← hs7_eq]
        exact .nil s7
      have hrun := hrun_pre.append hrun_t
      have hclo : closes 0 (tr_pre ++ tr_tail) = true := by
        simpa [tr_pre, closes, isReturn, isCall, i0, i2, i7, i9, i19, i23, i25] using hclo_t
      have hobs_all : Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd) =
          Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra] ++
          [(s6, i25)] ++ Contract.observe s7 (tr_tail.map Prod.snd) := by
        simp [tr_pre, Contract.observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq]
      have hreads_s6 : Contract.dataBytes e false [(s6, i25)] = [] := by
        unfold Contract.dataBytes accessList; simp [accessOf, dataAccesses, i25, operandAccess]
      have hwrites_s6 : Contract.dataBytes e true [(s6, i25)] = [] := by
        unfold Contract.dataBytes accessList; simp [accessOf, dataAccesses, i25, operandAccess]
      have hcalls_s6 : Contract.calls e [(s6, i25)] = [] := rfl
      have hreads_all : (Contract.project e f (tr_pre ++ tr_tail)).reads =
          (((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j)).filter
            (nonStackCodeFilter e) := by
        dsimp only [Contract.project]
        rw [hobs_all, dataBytes_append, dataBytes_append, hreads_prefix, hreads_s6, hreads_t, List.append_nil, List.append_nil]
      have hwrites_all : (Contract.project e f (tr_pre ++ tr_tail)).writes =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) := by
        dsimp only [Contract.project]
        rw [hobs_all, dataBytes_append, dataBytes_append, hwrites_prefix, hwrites_s6, hwrites_t, List.nil_append, List.nil_append]
      have hcalls_all : (Contract.project e f (tr_pre ++ tr_tail)).calls = [] := by
        dsimp only [Contract.project]
        rw [hobs_all, calls_append, calls_append, hcalls_prefix, hcalls_s6, hcalls_t, List.append_nil, List.append_nil]
      have hstk_all : (Contract.project e f (tr_pre ++ tr_tail)).stack ≤ spec.stackBound .x86_64 m a := by
        dsimp only [Contract.project]; show Contract.stackUse e (Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd)) ≤ 8
        rw [hobs_all]
        apply stackUse_le_of_all
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · rw [hprefix_obs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact rsp_diff_le_8 _
          · rw [hrsp1]; exact rsp_diff_le_8 _
          · rw [hrsp2]; exact rsp_diff_le_8 _
          · rw [hrsp3]; exact rsp_diff_le_8 _
          · rw [hrsp4]; exact rsp_diff_le_8 _
          · rw [hrsp5]; exact rsp_diff_le_8 _
        · simp only [List.mem_singleton] at hx; subst hx; rw [hrsp6]; exact rsp_diff_le_8 _
        · exact hstk_t x hx
      have hlen_all : (tr_pre ++ tr_tail).length = 10 := by
        rw [List.length_append, hlen_t]; rfl
      have heligBool : eligibleBool m a = true := by
        rw [eligibleBool_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq, helig, true_and]
        by_cases hfk : 5 ≤ a.fork.number
        · simp only [hfk, ↓reduceIte, bal] at hbal ⊢; exact decide_eq_true hbal
        · simp only [hfk, ↓reduceIte, bal] at hbal ⊢; exact decide_eq_true hbal
      refine ⟨f, tr_pre ++ tr_tail, hrun, hclo, hrax_f, ?_, ?_, ?_, ?_, hcalls_all, hstk_all,
        by change (tr_pre ++ tr_tail).length ≤ 10; rw [hlen_all]; omega, hret_f, ?_⟩
      · change HoldsU64 f.mem.read a.out (if eligibleBool m a then 1 else 0)
        rw [heligBool]; simpa using hhold_f
      · intro p hnw _; exact hinch_f p hnw
      · intro p hp; rw [hwrites_all] at hp
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
        rw [addr_add_nat]; unfold Within
        have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      · intro p hp
        have hp' : p ∈ Contract.dataBytes e false (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]) := by
          change p ∈ (Contract.project e f (tr_pre ++ tr_tail)).reads at hp
          rw [hreads_all, ← hreads_prefix] at hp; exact hp
        exact hreads_in_prefix p hp'
      · refine ⟨?_, hwrites_all, hcalls_all, rfl, ?_⟩
        · simpa [helig] using hreads_all
        · change (tr_pre ++ tr_tail).length = _
          rw [hlen_all]
          simp [helig, bal, hbal]
    · have hcond_true : (if isElectra then s5.flags.cf else !s5.flags.zf) = true := by
        rw [hcond_eq, decide_eq_false hbal]; rfl
      have hcan_target : canonical (s5.rip + 2#64 + 5#64) = true := by
        rw [hrip5', hpc_add, hpc_add]; exact hcan30
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step (i23 isElectra) s5 := ⟨_, rfl⟩
      obtain ⟨hlive6, hmem6, hrip6, hfl6, hregs6⟩ :=
        step_jcc_bal_taken isElectra s5 hlive5 hcond_true hcan_target
      rw [← hs6_eq] at hlive6 hmem6 hrip6 hfl6 hregs6
      have hrip6' : s6.rip = e.base + BitVec.ofNat 64 30 := by
        rw [hrip6, hrip5', hpc_add, hpc_add]
      have hload6 : bytesLoaded bs e.base s6.mem := by rw [hmem6]; exact hload5
      have hrax6 : s6.regs.get .rax = 0#64 := by rw [hregs6]; exact hrax5
      have hrsi6 : s6.regs.get .rsi = addr a.out := by rw [hregs6]; exact hrsi5
      have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs6]; exact hrsp5
      have hdf6' : s6.flags.df = false := by rw [hfl6]; exact hdf5'
      have hmem_s6 : ∀ p, s6.mem.read p = m p := by intro p; rw [hmem6]; exact hmem_s5 p
      have hcs_s6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
        intro g hg; rw [hregs6]; exact hcs_s5 g hg
      obtain ⟨f, tr_tail, hrun_t, hclo_t, hlen_t, hrax_f, hhold_f, hinch_f, hret_f,
          hreads_t, hwrites_t, hcalls_t, hstk_t⟩ :=
        tail_from_30 e m a hadm hout_fit hbound bs hbs_sz hsz isElectra hfetch' hpc_add s6 0#64 hlive6 hload6 hmem_s6 hrip6' hrsi6 hrax6 hrsp6 hcs_s6 hdf6'
      let tr_pre : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7), (s3.rip, i9),
         (s4.rip, i19), (s5.rip, i23 isElectra)]
      have hrun_pre : Run e.fetch e.cpu tr_pre s6 := by
        refine .step hadm.live hf0 ?_; rw [← hs1_eq]
        refine .step hlive1 hf1 ?_; rw [← hs2_eq]
        refine .step hlive2 hf2 ?_; rw [← hs3_eq]
        refine .step hlive3 hf3 ?_; rw [← hs4_eq]
        refine .step hlive4 hf4 ?_; rw [← hs5_eq]
        refine .step hlive5 hf5 ?_; rw [← hs6_eq]
        exact .nil s6
      have hrun := hrun_pre.append hrun_t
      have hclo : closes 0 (tr_pre ++ tr_tail) = true := by
        simpa [tr_pre, closes, isReturn, isCall, i0, i2, i7, i9, i19, i23] using hclo_t
      have hobs_all : Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd) =
          Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra] ++
          Contract.observe s6 (tr_tail.map Prod.snd) := by
        simp [tr_pre, Contract.observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
      have hreads_all : (Contract.project e f (tr_pre ++ tr_tail)).reads =
          (((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j)).filter
            (nonStackCodeFilter e) := by
        dsimp only [Contract.project]
        rw [hobs_all, dataBytes_append, hreads_prefix, hreads_t, List.append_nil]
      have hwrites_all : (Contract.project e f (tr_pre ++ tr_tail)).writes =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) := by
        dsimp only [Contract.project]
        rw [hobs_all, dataBytes_append, hwrites_prefix, hwrites_t, List.nil_append]
      have hcalls_all : (Contract.project e f (tr_pre ++ tr_tail)).calls = [] := by
        dsimp only [Contract.project]
        rw [hobs_all, calls_append, hcalls_prefix, hcalls_t, List.nil_append]
      have hstk_all : (Contract.project e f (tr_pre ++ tr_tail)).stack ≤ spec.stackBound .x86_64 m a := by
        dsimp only [Contract.project]; show Contract.stackUse e (Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd)) ≤ 8
        rw [hobs_all]
        apply stackUse_le_of_all
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hprefix_obs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact rsp_diff_le_8 _
          · rw [hrsp1]; exact rsp_diff_le_8 _
          · rw [hrsp2]; exact rsp_diff_le_8 _
          · rw [hrsp3]; exact rsp_diff_le_8 _
          · rw [hrsp4]; exact rsp_diff_le_8 _
          · rw [hrsp5]; exact rsp_diff_le_8 _
        · exact hstk_t x hx
      have hlen_all : (tr_pre ++ tr_tail).length = 9 := by
        rw [List.length_append, hlen_t]; rfl
      have heligBool : eligibleBool m a = false := by
        rw [eligibleBool_eq]
        simp only [Bool.and_eq_false_iff]
        right
        by_cases hfk : 5 ≤ a.fork.number
        · simp only [hfk, ↓reduceIte, bal] at hbal ⊢; exact decide_eq_false hbal
        · simp only [hfk, ↓reduceIte, bal] at hbal ⊢; exact decide_eq_false hbal
      refine ⟨f, tr_pre ++ tr_tail, hrun, hclo, hrax_f, ?_, ?_, ?_, ?_, hcalls_all, hstk_all,
        by change (tr_pre ++ tr_tail).length ≤ 10; rw [hlen_all]; omega, hret_f, ?_⟩
      · change HoldsU64 f.mem.read a.out (if eligibleBool m a then 1 else 0)
        rw [heligBool]; simpa using hhold_f
      · intro p hnw _; exact hinch_f p hnw
      · intro p hp; rw [hwrites_all] at hp
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
        rw [addr_add_nat]; unfold Within
        have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      · intro p hp
        have hp' : p ∈ Contract.dataBytes e false (Contract.observe e.cpu [i0, i2, i7, i9, i19, i23 isElectra]) := by
          change p ∈ (Contract.project e f (tr_pre ++ tr_tail)).reads at hp
          rw [hreads_all, ← hreads_prefix] at hp; exact hp
        exact hreads_in_prefix p hp'
      · refine ⟨?_, hwrites_all, hcalls_all, rfl, ?_⟩
        · simpa [helig] using hreads_all
        · change (tr_pre ++ tr_tail).length = _
          rw [hlen_all]
          simp [helig, bal, hbal]
  · have hzf_false : s2.flags.zf = false := by rw [hzf2']; exact decide_eq_false helig
    have hf2 : e.fetch s2 = some i7 := by
      rw [hfetch']
      exact fetchAt_of_loaded bs (instrAt isElectra) e.base s2 7 i7 hload2 hrip2' rfl
        (by rw [hbs_sz]; decide)
    have hcan_target : canonical (s2.rip + 2#64 + 0x15#64) = true := by
      rw [hrip2', hpc_add, hpc_add]; exact hcan30
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    obtain ⟨hlive3, hmem3, hrip3, hfl3, hregs3⟩ := step_jcc_ne_21_taken s2 hlive2 hzf_false hcan_target
    rw [← hs3_eq] at hlive3 hmem3 hrip3 hfl3 hregs3
    have hrip3' : s3.rip = e.base + BitVec.ofNat 64 30 := by rw [hrip3, hrip2', hpc_add, hpc_add]
    have hload3 : bytesLoaded bs e.base s3.mem := by rw [hmem3]; exact hload2
    have hrax3 : s3.regs.get .rax = 0#64 := by rw [hregs3]; exact hrax2
    have hrsi3 : s3.regs.get .rsi = addr a.out := by rw [hregs3]; exact hrsi2
    have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregs3]; exact hrsp2
    have hdf3' : s3.flags.df = false := by rw [hfl3]; exact hdf2'
    have hmem_s3 : ∀ p, s3.mem.read p = m p := by intro p; rw [hmem3]; exact hmem_s2 p
    have hcs_s3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hregs3]; exact hcs_s2 g hg
    obtain ⟨f, tr_tail, hrun_t, hclo_t, hlen_t, hrax_f, hhold_f, hinch_f, hret_f,
        hreads_t, hwrites_t, hcalls_t, hstk_t⟩ :=
      tail_from_30 e m a hadm hout_fit hbound bs hbs_sz hsz isElectra hfetch' hpc_add s3 0#64 hlive3 hload3 hmem_s3 hrip3' hrsi3 hrax3 hrsp3 hcs_s3 hdf3'
    let tr_pre : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7)]
    have hrun_pre : Run e.fetch e.cpu tr_pre s3 := by
      refine .step hadm.live hf0 ?_; rw [← hs1_eq]
      refine .step hlive1 hf1 ?_; rw [← hs2_eq]
      refine .step hlive2 hf2 ?_; rw [← hs3_eq]
      exact .nil s3
    have hrun := hrun_pre.append hrun_t
    have hclo : closes 0 (tr_pre ++ tr_tail) = true := by
      simpa [tr_pre, closes, isReturn, isCall, i0, i2, i7] using hclo_t
    have hobs_pre : Contract.observe e.cpu [i0, i2, i7] = [(e.cpu, i0), (s1, i2), (s2, i7)] := by
      simp [Contract.observe, hs1_eq, hs2_eq]
    have hobs_all : Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd) =
        Contract.observe e.cpu [i0, i2, i7] ++ Contract.observe s3 (tr_tail.map Prod.snd) := by
      simp [tr_pre, Contract.observe, hs1_eq, hs2_eq, hs3_eq]
    have hreads_prefix : Contract.dataBytes e false (Contract.observe e.cpu [i0, i2, i7]) =
        ((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j).filter
          (nonStackCodeFilter e) := by
      rw [hobs_pre, dataBytes_eq_filter]
      have ha0 : (accessOf i0 e.cpu).filter (·.write == false) = [] := by
        simp [accessOf, dataAccesses, i0, operandAccess]
      have ha1 : (accessOf i2 s1).filter (·.write == false) = [⟨false, addr (a.validator + 96), 8⟩] := by
        simp [accessOf, dataAccesses, i2, operandAccess, Ea.addr, Ea.offset, haddr96]
      have ha2 : (accessOf i7 s2).filter (·.write == false) = [] := by
        simp [accessOf, dataAccesses, i7]
      unfold accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [ha0, ha1, ha2]
      simp [DataAccess.addresses]
    have hwrites_prefix : Contract.dataBytes e true (Contract.observe e.cpu [i0, i2, i7]) = [] := by
      rw [hobs_pre]
      have ha0 : (accessOf i0 e.cpu).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i0, operandAccess]
      have ha1 : (accessOf i2 s1).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i2, operandAccess]
      have ha2 : (accessOf i7 s2).filter (·.write == true) = [] := by
        simp [accessOf, dataAccesses, i7]
      unfold Contract.dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [ha0, ha1, ha2]
      rfl
    have hcalls_prefix : Contract.calls e (Contract.observe e.cpu [i0, i2, i7]) = [] := by
      rw [hobs_pre]
      exact calls_eq_nil_of_no_call e _ (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl)
    have hreads_all : (Contract.project e f (tr_pre ++ tr_tail)).reads =
        ((List.range 8).map fun j => addr (a.validator + 96) + BitVec.ofNat 64 j).filter
          (nonStackCodeFilter e) := by
      dsimp only [Contract.project]
      rw [hobs_all, dataBytes_append, hreads_prefix, hreads_t, List.append_nil]
    have hwrites_all : (Contract.project e f (tr_pre ++ tr_tail)).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j) := by
      dsimp only [Contract.project]
      rw [hobs_all, dataBytes_append, hwrites_prefix, hwrites_t, List.nil_append]
    have hcalls_all : (Contract.project e f (tr_pre ++ tr_tail)).calls = [] := by
      dsimp only [Contract.project]
      rw [hobs_all, calls_append, hcalls_prefix, hcalls_t, List.nil_append]
    have hstk_all : (Contract.project e f (tr_pre ++ tr_tail)).stack ≤ spec.stackBound .x86_64 m a := by
      dsimp only [Contract.project]; show Contract.stackUse e (Contract.observe e.cpu ((tr_pre ++ tr_tail).map Prod.snd)) ≤ 8
      rw [hobs_all]
      apply stackUse_le_of_all
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hobs_pre] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact rsp_diff_le_8 _
        · rw [hrsp1]; exact rsp_diff_le_8 _
        · rw [hrsp2]; exact rsp_diff_le_8 _
      · exact hstk_t x hx
    have hlen_all : (tr_pre ++ tr_tail).length = 6 := by
      rw [List.length_append, hlen_t]; rfl
    have heligBool : eligibleBool m a = false := by
      rw [eligibleBool_eq]
      simp [helig]
    refine ⟨f, tr_pre ++ tr_tail, hrun, hclo, hrax_f, ?_, ?_, ?_, ?_, hcalls_all, hstk_all,
      by change (tr_pre ++ tr_tail).length ≤ 10; rw [hlen_all]; omega, hret_f, ?_⟩
    · change HoldsU64 f.mem.read a.out (if eligibleBool m a then 1 else 0)
      rw [heligBool]; simpa using hhold_f
    · intro p hnw _; exact hinch_f p hnw
    · intro p hp; rw [hwrites_all] at hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      rw [addr_add_nat]; unfold Within
      have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · intro p hp
      rw [hreads_all] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact Or.inl (hreadable_within 96 (by omega) j hj)
    · refine ⟨?_, hwrites_all, hcalls_all, rfl, ?_⟩
      · simpa [helig] using hreads_all
      · change (tr_pre ++ tr_tail).length = _
        rw [hlen_all]; simp [helig]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_hfix, hadm, hb⟩, hvm⟩
  obtain ⟨f, tr, hrun, hclo, hstat, hres, hinch, hwr, hrd, hcl, hstk, hlen, hret, _⟩ :=
    eval_fn e m a hadm hb hvm hent
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclo, rfl⟩⟩, ?_⟩
  rintro f' run ⟨tr', hrun', hclo', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclo hrun' hclo'
  refine ⟨?_, hret⟩
  refine
    { result := ⟨hstat, hres⟩
      writes := fun p hp => Or.inl (hwr p hp)
      reads := fun p hp =>
        match hrd p hp with
        | Or.inl h => Or.inl h
        | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hns => hinch p hnw hns
      rollback := fun hnz p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcl] at hc; cases hc
      stack := hstk
      steps := hlen
      effects := rfl }

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (off : Nat) (hoff : off + 8 ≤ 128) :
    u64At m₁ (a.validator + off) = u64At m₂ (a.validator + off) := by
  have hbyte : ∀ j < 8, byteAt m₁ (a.validator + off + j) = byteAt m₂ (a.validator + off + j) := by
    intro j hj
    have hrd : spec.readable m₁ a (addr (a.validator + off + j)) := by
      change Within a.validator 128 (addr (a.validator + off + j))
      unfold Within
      have hfit : Fits a.validator 128 := hent.2.1
      have hlt : a.validator + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    have heq := hm (addr (a.validator + off + j)) hrd (fun h => h)
    simp only [byteAt]
    exact congrArg (fun b => (⟨b⟩ : UInt8)) heq
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨_hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨_hfix2, hadm2, hb2⟩, hvm2⟩
    hpub hmem hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclo1, _, _, _, _, _, _, _, _, _, htr1⟩ :=
    eval_fn e₁ m₁ a hadm1 hb1 hvm1 hent1
  obtain ⟨f2', tr2, hrun2, hclo2, _, _, _, _, _, _, _, _, _, htr2⟩ :=
    eval_fn e₂ m₂ a hadm2 hb2 hvm2 hent2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclo1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclo2 hr2' hc2'
  rcases htr1 with ⟨hrd1, hwr1, hcl1, heff1, hst1⟩
  rcases htr2 with ⟨hrd2, hwr2, hcl2, heff2, hst2⟩
  have he96 : u64At m₁ (a.validator + 96) = u64At m₂ (a.validator + 96) :=
    u64At_eq_of_readable_eq hent1 hmem 96 (by omega)
  have he80 : u64At m₁ (a.validator + 80) = u64At m₂ (a.validator + 80) :=
    u64At_eq_of_readable_eq hent1 hmem 80 (by omega)
  have hfilt : nonStackCodeFilter e₁ = nonStackCodeFilter e₂ :=
    nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  refine ⟨?_, ?_, hcl1.trans hcl2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrd1, hrd2, he96, hfilt]
  · rw [hwr1, hwr2]
  · rw [hst1, hst2, he96, he80]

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
  let a : Args := ⟨.mainnet, .phase0, 0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let cpu : Cpu :=
    { regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.validator)).set .rsi (addr a.out)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt false) base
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
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, himg0⟩, ?_, rfl⟩,
    ⟨⟨none, .mainnet, some .phase0, 0⟩, hv0, rfl, rfl, himg0⟩⟩
  · refine ⟨by decide, by unfold Fits; simp [a], by decide, by unfold Fits; simp [a], ?_⟩
    unfold Apart; simp [a]
  · refine
      { valid := trivial
        loaded := ⟨by decide, bytes0_mem_read_all⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := ⟨by decide, by decide⟩
        returnCanonical := by decide
        stackApart := fun p hp => by
          have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
            simpa [Contract.stack, Contract.stackLow, e, cpu, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x1000#64).toNat < 36
            bv_omega
          · change ¬Within 0x20000 128 p
            unfold Within
            bv_omega
          · change ¬Within 0x30000 8 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within 0x30000 8 p at hp
          change ¬(p - 0x1000#64).toNat < 36
          unfold Within at hp
          bv_omega
        codePerm := fun p hp => ⟨trivial, hp⟩
        stackPerm := fun p hp => ⟨trivial, Or.inr hp⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hp => ⟨trivial, Or.inl hp⟩ }

end Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue

namespace Lantern.X86_64.lantern_is_eligible_for_activation_queue

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsEligibleForActivationQueue.Args :=
  Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsEligibleForActivationQueue.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue.stepBound

theorem equal :
    Lantern.Reference.IsEligibleForActivationQueue.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue.equal

theorem publicTrace :
    Lantern.Reference.IsEligibleForActivationQueue.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsEligibleForActivationQueue.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_eligible_for_activation_queue.nonVacuity

end Lantern.X86_64.lantern_is_eligible_for_activation_queue
