import LanternReference.ComputeActivationExitEpoch
import LanternModels.X86_64.lantern_compute_activation_exit_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_activation_exit_epoch` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_activation_exit_epoch
open Lantern.Reference
open Lantern.Reference.ComputeActivationExitEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.bin .add .q (.reg .rax) (.imm 5#64), 4⟩
private def i7  : Instr := ⟨.jcc .b 6#64, 2⟩
private def i9  : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i12 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i14 : Instr := ⟨.ret, 1⟩
private def i15 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i20 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 7  => some i7
  | 9  => some i9
  | 12 => some i12
  | 14 => some i14
  | 15 => some i15
  | 20 => some i20
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 21 := by decide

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

private theorem readSize_q_eq_ofNat (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]
  exact readN_toNat_eq_readLE mem m a 8 hm hfit (by decide)

private theorem writeN_read_outside (mem : Mem) (a v : Val) (p : Lantern.Reference.Address) (n : Nat)
    (hn : n ≤ 8) (houtside : ∀ j, j < n → p ≠ a + BitVec.ofNat 64 j) :
    (mem.writeN a v n).read p = mem.read p := by
  induction n generalizing mem a v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih (mem.write a (v.truncate 8)) (a + 1) (v >>> 8) (by omega)]
    · have hne0 : p ≠ a := by simpa using houtside 0 (by omega)
      exact Mem.read_write_ne mem a p _ hne0
    · intro j hj
      have h1 : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      rw [h1]
      exact houtside (j + 1) (by omega)

private theorem writeSize_q_read_outside (mem : Mem) (a : Nat) (v : Val) (p : Lantern.Reference.Address)
    (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 8).read p = mem.read p
  apply writeN_read_outside _ _ _ _ _ (by omega)
  intro j hj heq
  apply hnw
  rw [heq]
  exact within_of_add hfit hj

private theorem writeN_in (mem : Mem) (n : Nat) (a v : Val) :
    ∀ j, j < n → n ≤ 8 →
      (mem.writeN a v n).read (a + BitVec.ofNat 64 j) = ((v >>> (8 * j)).truncate 8) := by
  induction n generalizing mem a v with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hn
    unfold Mem.writeN
    cases j with
    | zero =>
      have h0 : a + BitVec.ofNat 64 0 = a := by simp
      rw [h0]
      have hout : (mem.write a (v.truncate 8)).read a = v.truncate 8 := Mem.read_write_same mem a _
      have hr := writeN_read_outside (mem.write a (v.truncate 8)) (a + 1) (v >>> 8) a n (by omega) (by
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
      rw [hadd, ih (mem.write a (v.truncate 8)) (a + 1) (v >>> 8) j (by omega) (by omega)]
      have hsh : v >>> 8 >>> (8 * j) = v >>> (8 * (j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hsh]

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
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide : 21 < 2 ^ 64))]
    exact k.isLt

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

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
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + 5) ∧
    s'.regs.get .rax = s.regs.get .rax + 5#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) 5#64 s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) 5#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, Flags.add, Flags.addResult, Flags.addCF, trunc_q, uval_q,
    show (5#64 : Val).toNat = 5 from rfl]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i7 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i7 s = s.setRip (s.rip + 2#64 + 6#64) := by
      simp [X86.step, hstop, i7, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i7 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i7, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i9 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i9 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i9 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i9, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i12 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i12 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i15 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i15, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]
    decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i14 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i14 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i14, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

private theorem step_i20 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i20 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) :=
  step_i14 s hlive hcan

private def runTrace (e : Contract.Env) (noOv : Bool) : List (Val × Instr) :=
  if noOv then
    [ (e.base, i0)
    , (e.base + 3#64, i3)
    , (e.base + 7#64, i7)
    , (e.base + 9#64, i9)
    , (e.base + 12#64, i12)
    , (e.base + 14#64, i14) ]
  else
    [ (e.base, i0)
    , (e.base + 3#64, i3)
    , (e.base + 7#64, i7)
    , (e.base + 15#64, i15)
    , (e.base + 20#64, i20) ]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hno_spec : if noOv = true then u64At m a.epoch + 5 < 2 ^ 64 else ¬(u64At m a.epoch + 5 < 2 ^ 64))
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace = runTrace e noOv ∧
      (f.regs.get .rax).toNat = (if noOv = true then Status.OK else Status.INVALID_OVERFLOW) ∧
      Contract.Returned e f ∧
      (noOv = true →
        f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5))) ∧
      (noOv = false → f.mem = e.cpu.mem) := by
  rcases hent with ⟨_, _, hfit_e, hfit_o, _⟩
  rcases hfix with ⟨htext, hentry, hfetch_eq, hload_eq, _⟩
  have hload := hadm.loaded; rw [hload_eq] at hload
  have hlive := hadm.live
  have hrip0 := hadm.pc
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.epoch := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0' : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hrip0
  have hrip0'' : e.cpu.rip = e.base := by simpa using hrip0'
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hrip0' rfl
      (by rw [bytes0_size]; decide)
  -- Step 0: mov rax, [rdi]
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0'']
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat e.cpu.mem m a.epoch hmem0 hfit_e
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg =>
    hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (by rw [hs1_mem]; exact hload) hs1_rip rfl
      (by rw [bytes0_size]; decide)
  -- Step 1: add rax, 5
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_i3 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 7#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) + 5#64 := by
    rw [hs2_rax0, hs1_rax]
  have hs2_cf : s2.flags.cf = decide (2 ^ 64 ≤ u64At m a.epoch + 5) := by
    rw [hs2_cf0, hs1_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs1_cs g hg]
  have hf7 : e.fetch s2 = some i7 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 7 i7 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip rfl
      (by rw [bytes0_size]; decide)
  have hcan15 : canonical (s2.rip + 2#64 + 6#64) = true := by
    have h15 : s2.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 15 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h15]
    exact bytesLoaded_canonical_at hload 15 (by decide)
  -- Step 2: jb +6
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i7 s2 := ⟨_, rfl⟩
  have hst3 := step_i7 s2 hs2_live (fun _ => hcan15)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := by
    rw [hs3_mem, hs2_mem, hs1_mem]; exact hload
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) + 5#64 := by rw [hs3_regs, hs2_rax]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]
  cases noOv
  · simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hcf_true : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true (by omega)
    have hs3_rip : s3.rip = e.base + 15#64 := by
      rw [hs3_rip0, hcf_true, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf15 : e.fetch s3 = some i15 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 15 i15 hs3_load hs3_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i15 s3 := ⟨_, rfl⟩
    have hst4 := step_i15 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 20#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem]
    have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem ▸ hload
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hf20 : e.fetch s4 = some i20 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 20 i20 hs4_load hs4_rip rfl (by rw [bytes0_size]; decide)
    have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_rsp, hs4_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i20 s4 := ⟨_, rfl⟩
    have hstf := step_i20 s4 hs4_live hs4_can
    rw [← hf_eq] at hstf
    obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i15), (s4.rip, i20)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf3
          (hs2_eq ▸ .step hs2_live hf7
            (hs3_eq ▸ .step hs3_live hf15
              (hs4_eq ▸ .step hs4_live hf20 (hf_eq ▸ .nil f)))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i15), (s4.rip, i20)] =
        runTrace e false := by
      unfold runTrace
      rw [ite_eq_right (by decide), hrip0'', hs1_rip, hs2_rip, hs3_rip, hs4_rip]
    refine ⟨f, runTrace e false, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i3, i7, i15, i20]
    · simp only [Bool.false_eq_true, ↓reduceIte, Status.INVALID_OVERFLOW]
      rw [hf_regs .rax (by decide), hs4_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs4_rsp, hs4_mem]
      · rw [hf_rsp, hs4_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs4_cs g hg]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro hneg; simp at hneg
    · intro _; rw [hf_mem, hs4_mem]
  · simp only [↓reduceIte] at hno_spec
    have hcf_false : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + 9#64 := by
      rw [hs3_rip0, hcf_false, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf9 : e.fetch s3 = some i9 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 9 i9 hs3_load hs3_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    have hst4 := step_i9 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 12#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hval_eq : BitVec.ofNat 64 (u64At m a.epoch) + 5#64 = BitVec.ofNat 64 (u64At m a.epoch + 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.epoch), Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64),
        Nat.mod_eq_of_lt hno_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno_spec]
    have hs4_mem : s4.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) := by
      rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem, hs3_rsi, hs3_rax, hval_eq]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
      intro q hq hc
      exact hadm.dataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
    have hs4_load : bytesLoaded bytes0 e.base s4.mem := by
      rw [hs4_mem]
      exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out _ hfit_o hload hapart_code
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs4_regs, hs3_cs g hg]
    have hf12 : e.fetch s4 = some i12 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 12 i12 hs4_load hs4_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_rax, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 14#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s4.mem := hs5_mem0
    have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem ▸ hs4_load
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg', hs4_cs g hg]
    have hf14 : e.fetch s5 = some i14 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 14 i14 hs5_load hs5_rip rfl (by rw [bytes0_size]; decide)
    have hret_mem : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs5_rsp, hs5_mem, hs4_mem]
      have hnw : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        have hst : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold Contract.stack Contract.stackLow
          rw [hbound]
          change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
          rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
            BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
          exact hj
        exact (hadm.stackApart _ hst).2.2 hw
      unfold Mem.readSize Size.bytes
      have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a.out 8 (p + BitVec.ofNat 64 j)) →
          (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5))).readN p k =
          e.cpu.mem.readN p k := by
        intro k
        induction k with
        | zero => intro p _; rfl
        | succ k ih =>
          intro p hp
          unfold Mem.readN
          have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
          have hread0 := writeSize_q_read_outside e.cpu.mem a.out (BitVec.ofNat 64 (u64At m a.epoch + 5)) p hfit_o h0
          have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
            intro j hj
            have := hp (j + 1) (by omega)
            have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
            rwa [← heq]
          rw [hread0, ih (p + 1) hk]
      exact hfn 8 (e.cpu.regs.get .rsp) hnw
    have hs5_can : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hret_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i14 s5 := ⟨_, rfl⟩
    have hstf := step_i14 s5 hs5_live hs5_can
    rw [← hf_eq] at hstf
    obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i9), (s4.rip, i12), (s5.rip, i14)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf3
          (hs2_eq ▸ .step hs2_live hf7
            (hs3_eq ▸ .step hs3_live hf9
              (hs4_eq ▸ .step hs4_live hf12
                (hs5_eq ▸ .step hs5_live hf14 (hf_eq ▸ .nil f))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i9), (s4.rip, i12), (s5.rip, i14)] =
        runTrace e true := by
      unfold runTrace
      rw [ite_eq_left rfl, hrip0'', hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip]
    refine ⟨f, runTrace e true, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i3, i7, i9, i12, i14]
    · simp only [↓reduceIte, Status.OK]
      rw [hf_regs .rax (by decide), hs5_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hret_mem]
      · rw [hf_rsp, hs5_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs5_cs g hg]
      · rw [hf_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro _; rw [hf_mem, hs5_mem, hs4_mem]
    · intro hneg; simp at hneg

private theorem obs_properties (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let obs := observe e.cpu ((runTrace e noOv).map Prod.snd)
    dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    dataBytes e true obs =
      (if noOv = true then
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p)))
       else []) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e noOv).length ≤ stepBound m a := by
  rcases hent with ⟨_, _, hfit_e, hfit_o, _⟩
  rcases hfix with ⟨_, hentry, _, hload_eq, _⟩
  have hload := hadm.loaded; rw [hload_eq] at hload
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hrdi : e.cpu.regs.get .rdi = addr a.epoch := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, _, hs1_rip0, _, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat e.cpu.mem m a.epoch hmem0 hfit_e
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_i3 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, _, hs2_rip0, _, _, _, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 7#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hcan15 : canonical (s2.rip + 2#64 + 6#64) = true := by
    have h15 : s2.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 15 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h15]
    exact bytesLoaded_canonical_at hload 15 (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i7 s2 := ⟨_, rfl⟩
  have hst3 := step_i7 s2 hs2_live (fun _ => hcan15)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, _, _, _, hs3_regs⟩ := hst3
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.epoch, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi]
  have hacc3 : accessOf i3 s1 = [] := by simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc7 : accessOf i7 s2 = [] := by simp [accessOf, dataAccesses, i7]
  have hin_e : ∀ p ∈ DataAccess.addresses ⟨false, addr a.epoch, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_e hj
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_o hj
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  cases noOv
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i15 s3 := ⟨_, rfl⟩
    have hst4 := step_i15 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨_, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hacc15 : accessOf i15 s3 = [] := by simp [accessOf, dataAccesses, i15, operandAccess]
    have hacc20 : accessOf i20 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i20, hs4_rsp]
    have hret_filt := ret_accesses_filtered e s4 i20 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs4_rsp
    have hmap : (runTrace e false).map Prod.snd = [i0, i3, i7, i15, i20] := rfl
    have hobs : observe e.cpu [i0, i3, i7, i15, i20] =
        [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i15), (s4, i20)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i15), (s4, i20)] =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      have hsp := hret_filt.1
      rw [hacc20] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7, hacc15, hacc20]
      simp [hsp]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i15), (s4, i20)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7, hacc15, hacc20]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq,
      fun p hp => by rw [hread_eq, List.mem_filter] at hp; exact hin_e p hp.1,
      fun p hp => by rw [hwrite_eq] at hp; simp at hp, ?_, ?_, ?_⟩
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
      · simp
    · simp [runTrace, stepBound]
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    have hst4 := step_i9 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨_, _, _, _, _, hs5_regs⟩ := hst5
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hacc9 : accessOf i9 s3 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i9, operandAccess, Ea.addr, Ea.offset, hs3_rsi]
    have hacc12 : accessOf i12 s4 = [] := by simp [accessOf, dataAccesses, i12, operandAccess]
    have hacc14 : accessOf i14 s5 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i14, hs5_rsp]
    have hret_filt := ret_accesses_filtered e s5 i14 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs5_rsp
    have hmap : (runTrace e true).map Prod.snd = [i0, i3, i7, i9, i12, i14] := rfl
    have hobs : observe e.cpu [i0, i3, i7, i9, i12, i14] =
        [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i9), (s4, i12), (s5, i14)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i9), (s4, i12), (s5, i14)] =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      have hsp := hret_filt.1
      rw [hacc14] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7, hacc9, hacc12, hacc14]
      simp [hsp]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i9), (s4, i12), (s5, i14)] =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7, hacc9, hacc12, hacc14]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq,
      fun p hp => by rw [hread_eq, List.mem_filter] at hp; exact hin_e p hp.1,
      fun p hp => by rw [hwrite_eq, List.mem_filter] at hp; exact hin_o p hp.1, ?_, ?_, ?_⟩
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
      · simp
    · simp [runTrace, stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro (e : Contract.Env) m a hent hadm
  rcases hadm with ⟨hfix, hadm', hbound⟩
  by_cases hno : u64At m a.epoch + 5 < 2 ^ 64
  · obtain ⟨f, tr, hrun, hcl, htr, hstatus, hret, hmem_ok, _⟩ :=
      eval_fn e m a true (by simp [hno]) hent hfix hadm' hbound
    refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
    intro f' run' ⟨tr', hrun', hcl', hproj⟩
    obtain ⟨htr_eq, hf_eq⟩ := closes_unique hrun hcl hrun' hcl'
    subst htr_eq; subst hf_eq
    rw [hproj, htr]
    have hobs := obs_properties e m a true hent hfix hadm' hbound
    have hsb_eq : spec.stackBound .x86_64 m a = 8 := rfl
    rcases hent with ⟨_, _, _, hfit_o, _⟩
    dsimp only [project]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_no_overflow hno]
          refine ⟨by simpa using hstatus, hno, ?_⟩
          change readLE f.mem.read a.out 8 = u64At m a.epoch + 5
          rw [hmem_ok rfl]
          change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) 8).read a.out 8 = _
          rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (u64At m a.epoch + 5)) hfit_o,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno]
        writes := fun p hp => Or.inl (hobs.2.2.2.1 p hp)
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := by
          intro p hnw _ _
          change f.mem.read p = m p
          rw [hmem_ok rfl, writeSize_q_read_outside e.cpu.mem a.out (BitVec.ofNat 64 (u64At m a.epoch + 5)) p hfit_o hnw, hadm'.memory p]
        rollback := fun _ p hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := by intro c hc; rw [hobs.2.2.2.2.1] at hc; simp at hc
        stack := by rw [hobs.2.2.2.2.2.1, hsb_eq]; exact Nat.le_refl 8
        steps := hobs.2.2.2.2.2.2
        effects := rfl }
  · obtain ⟨f, tr, hrun, hcl, htr, hstatus, hret, _, hmem_ov⟩ :=
      eval_fn e m a false (by simp [hno]) hent hfix hadm' hbound
    refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
    intro f' run' ⟨tr', hrun', hcl', hproj⟩
    obtain ⟨htr_eq, hf_eq⟩ := closes_unique hrun hcl hrun' hcl'
    subst htr_eq; subst hf_eq
    rw [hproj, htr]
    have hobs := obs_properties e m a false hent hfix hadm' hbound
    have hsb_eq : spec.stackBound .x86_64 m a = 8 := rfl
    dsimp only [project]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_overflow (by omega)]
          simpa using hstatus
        writes := by
          intro p hp
          rw [hobs.2.1] at hp; simp at hp
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := by
          intro p _ _ _
          change f.mem.read p = m p
          rw [hmem_ov rfl, hadm'.memory p]
        rollback := fun _ p hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := by intro c hc; rw [hobs.2.2.2.2.1] at hc; simp at hc
        stack := by rw [hobs.2.2.2.2.2.1, hsb_eq]; exact Nat.le_refl 8
        steps := hobs.2.2.2.2.2.2
        effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hpub hagree hex₁ hex₂
  rcases hadm₁ with ⟨hfix₁, hadm₁', hbound₁⟩
  rcases hadm₂ with ⟨hfix₂, hadm₂', hbound₂⟩
  rcases hex₁ with ⟨tr₁, hrun₁, hcl₁, rfl⟩
  rcases hex₂ with ⟨tr₂, hrun₂, hcl₂, rfl⟩
  have hfit_e : Fits a.epoch 8 := hent₁.2.2.1
  unfold Fits at hfit_e
  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    have hm : ∀ i < 8, m₁ (addr (a.epoch + i)) = m₂ (addr (a.epoch + i)) := by
      intro i hi
      have hr : spec.readable m₁ a (addr (a.epoch + i)) := by
        simp [spec, readable, Within, addr, Nat.mod_eq_of_lt (by omega : a.epoch + i < 2 ^ 64)]
        omega
      exact hagree _ hr (fun h => h)
    have hm0 : m₁ (addr a.epoch) = m₂ (addr a.epoch) := by simpa using hm 0 (by omega)
    simp only [u64At, readLE, byteAt]
    rw [show a.epoch + 1 + 1 = a.epoch + 2 from rfl,
      show a.epoch + 2 + 1 = a.epoch + 3 from rfl,
      show a.epoch + 3 + 1 = a.epoch + 4 from rfl,
      show a.epoch + 4 + 1 = a.epoch + 5 from rfl,
      show a.epoch + 5 + 1 = a.epoch + 6 from rfl,
      show a.epoch + 6 + 1 = a.epoch + 7 from rfl,
      hm0, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega)]
  rcases hpub with ⟨hbase, htext, _, hbound_eq, _, hrsp, _, _⟩
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p; simp only [Contract.stack, Contract.stackLow, hrsp, hbound_eq]
  have hcode_eq : ∀ p, Contract.code e₁ p ↔ Contract.code e₂ p := by
    intro p; simp only [Contract.code, hbase, htext]
  have hfilt_eq : ∀ p,
      (!(decide (Contract.stack e₁ p)) && !(decide (Contract.code e₁ p))) =
      (!(decide (Contract.stack e₂ p)) && !(decide (Contract.code e₂ p))) := by
    intro p
    by_cases hs : Contract.stack e₁ p <;> by_cases hc : Contract.code e₁ p
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hc2 : Contract.code e₂ p := (hcode_eq p).mp hc
      simp [hs, hc, hs2, hc2]
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hc2 : ¬Contract.code e₂ p := fun h => hc ((hcode_eq p).mpr h)
      simp [hs, hc, hs2, hc2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hc2 : Contract.code e₂ p := (hcode_eq p).mp hc
      simp [hs, hc, hs2, hc2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hc2 : ¬Contract.code e₂ p := fun h => hc ((hcode_eq p).mpr h)
      simp [hs, hc, hs2, hc2]
  by_cases hno : u64At m₁ a.epoch + 5 < 2 ^ 64
  · have hno₂ : u64At m₂ a.epoch + 5 < 2 ^ 64 := by rw [← heq_ep]; exact hno
    obtain ⟨f₁', tr₁', hrun₁', hcl₁', htr₁, _, _, _, _⟩ :=
      eval_fn e₁ m₁ a true (by simp [hno]) hent₁ hfix₁ hadm₁' hbound₁
    obtain ⟨f₂', tr₂', hrun₂', hcl₂', htr₂, _, _, _, _⟩ :=
      eval_fn e₂ m₂ a true (by simp [hno₂]) hent₂ hfix₂ hadm₂' hbound₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a true hent₁ hfix₁ hadm₁' hbound₁
    have hobs₂ := obs_properties e₂ m₂ a true hent₂ hfix₂ hadm₂' hbound₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · have hno₂ : ¬(u64At m₂ a.epoch + 5 < 2 ^ 64) := by rw [← heq_ep]; exact hno
    obtain ⟨f₁', tr₁', hrun₁', hcl₁', htr₁, _, _, _, _⟩ :=
      eval_fn e₁ m₁ a false (by simp [hno]) hent₁ hfix₁ hadm₁' hbound₁
    obtain ⟨f₂', tr₂', hrun₂', hcl₂', htr₂, _, _, _, _⟩ :=
      eval_fn e₂ m₂ a false (by simp [hno₂]) hent₂ hfix₂ hadm₂' hbound₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a false hent₁ hfix₁ hadm₁' hbound₁
    have hobs₂ := obs_properties e₂ m₂ a false hent₂ hfix₂ hadm₂' hbound₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; simp
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]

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
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  refine ⟨e, mem.read, a, ⟨by decide, by decide,
    by unfold Fits; decide, by unfold Fits; decide,
    by unfold Apart; dsimp [a]; omega⟩,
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
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 21; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 21
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch

namespace Lantern.X86_64.lantern_compute_activation_exit_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeActivationExitEpoch.Args :=
  Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeActivationExitEpoch.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch.stepBound

theorem equal : Lantern.Reference.ComputeActivationExitEpoch.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeActivationExitEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeActivationExitEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_activation_exit_epoch.nonVacuity

end Lantern.X86_64.lantern_compute_activation_exit_epoch
