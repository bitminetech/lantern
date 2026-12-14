import LanternReference.IsBuilderIndex
import LanternModels.X86_64.lantern_is_builder_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_builder_index` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_is_builder_index

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_builder_index
open Lantern.Reference
open Lantern.Reference.IsBuilderIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.IsBuilderIndex.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 40#8), 4⟩
private def i7  : Instr := ⟨.bin .and .d (.reg .rax) (.imm 1#64), 3⟩
private def i10 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i13 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i15 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 7  => some i7
  | 10 => some i10
  | 13 => some i13
  | 15 => some i15
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 16 := by decide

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

private theorem readSize_q_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  unfold Mem.readSize Size.bytes u64At
  exact readN_toNat_eq_readLE mem m a 8 hm hfit (by omega)

private theorem readSize_q_eq_ofNat_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At mem m a hm hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (u64At_lt m a)]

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

private theorem writeSize_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 8).read p = mem.read p
  apply writeN_read_outside
  intro j hj heq
  apply hnw
  rw [heq]
  exact within_of_add hfit hj

private theorem readLE_writeN (mem : Mem) (a n : Nat) (v : Val)
    (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    readLE (mem.writeN (addr a) v n).read a n = v.toNat % 256 ^ n := by
  induction n generalizing mem a v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    cases n with
    | zero =>
      unfold Mem.writeN readLE byteAt
      change (((mem.write (addr a) (v.setWidth 8)).read (addr a)).toNat + 256 * 0) = v.toNat % 256 ^ 1
      rw [Mem.read_write_same, BitVec.toNat_setWidth]
      simp
    | succ k =>
      have hfit1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
      have hadd : addr a + 1 = addr (a + 1) := by simpa using addr_add_nat a 1 (by omega)
      unfold Mem.writeN readLE
      have hlow : (byteAt ((mem.write (addr a) (v.setWidth 8)).writeN (addr (a + 1)) (v >>> 8) (k + 1)).read a).toNat =
          v.toNat % 256 := by
        unfold byteAt
        have hnot : ∀ i, i < k + 1 → addr a ≠ addr (a + 1) + BitVec.ofNat 64 i := by
          intro i hi heq
          have h1 := congrArg BitVec.toNat heq
          simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : a + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : a + 1 + i < 2 ^ 64)] at h1
          omega
        rw [writeN_read_outside _ _ _ _ _ hnot, Mem.read_write_same]
        simp [BitVec.toNat_setWidth]
      rw [hadd, ih (mem.write (addr a) (v.setWidth 8)) (a + 1) (v >>> 8) hfit1 (by omega), hlow]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 by decide]
      let P := 256 ^ (k + 1)
      have hPpos : 0 < P := Nat.pow_pos (by decide)
      have hdiv1 := Nat.div_add_mod v.toNat 256
      have hdiv2 := Nat.div_add_mod (v.toNat / 256) P
      have hlt1 : v.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      have hlt2 : (v.toNat / 256) % P < P := Nat.mod_lt _ hPpos
      have hsum_lt : v.toNat % 256 + 256 * ((v.toNat / 256) % P) < 256 * P := by
        have hle : 256 * ((v.toNat / 256) % P + 1) ≤ 256 * P := Nat.mul_le_mul_left 256 hlt2
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      have hv_eq : v.toNat = (256 * P) * ((v.toNat / 256) / P) +
          (v.toNat % 256 + 256 * ((v.toNat / 256) % P)) := by
        have h1 : v.toNat = 256 * (P * ((v.toNat / 256) / P) + (v.toNat / 256) % P) + v.toNat % 256 := by
          rw [hdiv2]; exact hdiv1.symm
        rw [Nat.mul_add, ← Nat.mul_assoc] at h1
        omega
      have hrhs : v.toNat % (256 * P) = v.toNat % 256 + 256 * ((v.toNat / 256) % P) := by
        calc v.toNat % (256 * P)
            = ((256 * P) * ((v.toNat / 256) / P) +
                (v.toNat % 256 + 256 * ((v.toNat / 256) % P))) % (256 * P) := congrArg (· % (256 * P)) hv_eq
          _ = v.toNat % 256 + 256 * ((v.toNat / 256) % P) := by
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hsum_lt]
      simpa [P, Nat.pow_succ'] using hrhs.symm

private theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (mem.writeN (addr a) v 8).read a 8 = v.toNat := by
  rw [readLE_writeN mem a 8 v hfit (by omega), show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
    Nat.mod_eq_of_lt v.isLt]

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

private theorem regs_set_same (regs : Regs) (g : GPR) (v : Val) :
    (regs.set g v).get g = v := by
  cases g <;> simp [Regs.get, Regs.set]

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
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
    s'.regs.get .rax = (s.regs.get .rax) >>> 40 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q 40#8 = 40 := by decide
  have heq : X86.step i3 s =
      ((s.undefBit.2.undefBit.2.undefBit.2.setFlags
        (Flags.shiftFlags .shr .q (s.regs.get .rax) ((s.regs.get .rax) >>> 40) 40
          s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rax ((s.regs.get .rax) >>> 40)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, getReg_q, hcnt]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (s.regs.get .rax) &&& 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have h1_0 : (1#64 : Val).getLsbD 0 = true := by decide
  have hmask_0 : (4294967295#64 : Val).getLsbD 0 = true := by decide
  have h1_ne : ∀ k : Nat, k ≠ 0 → (1#64 : Val).getLsbD k = false := by
    intro k hk
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    have hgt : 1 < 2 ^ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) this
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.div_eq_of_lt hgt]
    omega
  have hres : Value.trunc .d ((s.getReg .d .rax) &&& Value.trunc .d 1#64) =
      (s.regs.get .rax) &&& 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [Value.trunc, Size.mask, Cpu.getReg, BitVec.getLsbD_and]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · simp [h1_ne k hk0]
  have heq : X86.step i7 s =
      ((s.undefBit.2.setFlags (Flags.logic .d ((s.regs.get .rax) &&& 1#64)
        s.undefBit.1 s.flags)).setReg .d .rax ((s.regs.get .rax) &&& 1#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, regs_set_same, Value.writeView, Value.trunc, Size.mask]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [h1_ne k hk0]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i10 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i10, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i13, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i15 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i15 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i15, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

private def runTrace (e : Contract.Env) : List (Val × Instr) :=
  let b := e.base
  [(b, i0), (b + 3#64, i3), (b + 7#64, i7), (b + 10#64, i10), (b + 13#64, i13), (b + 15#64, i15)]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f,
      Run e.fetch e.cpu (runTrace e) f ∧
      closes 0 (runTrace e) = true ∧
      (∀ p ∈ runTrace e, isCall p.2 = false) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
  rcases hent with ⟨_, _, hfit_v, hfit_o, _⟩
  rcases hfix with ⟨_, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded; rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.validator_index := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  let s0 := e.cpu
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s0 0 i0 hload hrip0 rfl (by rw [bytes0_size]; decide)
  let s1 := X86.step i0 s0
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := step_i0 s0 hlive
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    dsimp only [s1]; rw [hs1_rip0, hrip0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.validator_index) := by
    dsimp only [s1]; rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.validator_index hmem0 hfit_v
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by
    dsimp only [s1]; rw [hs1_regs .rsi (by decide), hrsi]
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
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rax0, hs2_regs⟩ := step_i3 s1 hs1_live
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 7 := by
    dsimp only [s2]; rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.validator_index) >>> 40 := by
    dsimp only [s2]; rw [hs2_rax0, hs1_rax]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    dsimp only [s2]; rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s2]; rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s2]; rw [hs2_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs1_cs g hg]
  have hf7 : e.fetch s2 = some i7 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 7 i7 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip rfl
      (by rw [bytes0_size]; decide)
  let s3 := X86.step i7 s2
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rax0, hs3_regs⟩ := step_i7 s2 hs2_live
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 10 := by
    dsimp only [s3]; rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_rax : s3.regs.get .rax = (if ref m a then 1#64 else 0#64) := by
    dsimp only [s3]; rw [hs3_rax0, hs2_rax, ← ref_if_eq_shr_and]
  have hs3_mem' : s3.mem = e.cpu.mem := by dsimp only [s3]; rw [hs3_mem, hs2_mem, hs1_mem]
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by
    dsimp only [s3]; rw [hs3_regs .rsi (by decide), hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s3]; rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s3]; rw [hs3_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs2_cs g hg]
  have hf10 : e.fetch s3 = some i10 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 10 i10 (by rw [hs3_mem']; exact hload) hs3_rip rfl
      (by rw [bytes0_size]; decide)
  let s4 := X86.step i10 s3
  obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_regs⟩ := step_i10 s3 hs3_live
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 13 := by
    dsimp only [s4]; rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
    dsimp only [s4]; rw [hs4_mem0, hs3_mem', hs3_rsi, hs3_rax]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s4]; rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s4]; rw [hs4_regs, hs3_cs g hg]
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := by
    obtain ⟨hb_fit, hbytes⟩ := hload
    refine ⟨hb_fit, fun k => ?_⟩
    refine ⟨(hbytes k).1, ?_⟩
    rw [hs4_mem]
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      have hcode : Contract.code e (e.base + BitVec.ofNat 64 k.val) := by
        unfold Contract.code
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := k.isLt; omega)]
        rw [‹e.textSize = bytes0.size›]
        exact k.isLt
      exact hadm.dataApart _ hw hcode
    rw [writeSize_q_unchanged e.cpu.mem a.out _ hfit_o _ hnw]
    exact (hbytes k).2
  have hf13 : e.fetch s4 = some i13 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 13 i13 hs4_load hs4_rip rfl
      (by rw [bytes0_size]; decide)
  let s5 := X86.step i13 s4
  obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_rax, hs5_regs⟩ := step_i13 s4 hs4_live
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 15 := by
    dsimp only [s5]; rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = s4.mem := by dsimp only [s5]; exact hs5_mem0
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s5]; rw [hs5_regs .rsp (by decide), hs4_rsp]
  have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s5]; rw [hs5_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs4_cs g hg]
  have hs5_ret_mem : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs5_mem, hs5_rsp, hs4_mem]
    unfold Mem.readSize Size.bytes Mem.writeSize
    have hbyte_eq : ∀ j : Nat, j < 8 →
        (e.cpu.mem.writeN (addr a.out) (if ref m a then 1#64 else 0#64) 8).read
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      apply writeN_read_outside
      intro i hi heq
      have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Contract.stack Contract.stackLow
        rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
        have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
          rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
        rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact hj
      apply (hadm.stackApart _ hstk).2.2
      rw [heq]
      exact within_of_add hfit_o hi
    have hreadN : ∀ (k : Nat) (hk : k ≤ 8) (off : Nat) (hoff : off + k ≤ 8),
        (e.cpu.mem.writeN (addr a.out) (if ref m a then 1#64 else 0#64) 8).readN
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) k =
        e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) k := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro hk off hoff
        have hb := hbyte_eq off (by omega)
        have hadd : e.cpu.regs.get .rsp + BitVec.ofNat 64 off + 1 =
            e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + 1) := by bv_omega
        have ih' := ih (by omega) (off + 1) (by omega)
        unfold Mem.readN
        rw [hb, hadd, ih']
    simpa using hreadN 8 (by omega) 0 (by omega)
  have hs5_can : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hs5_ret_mem]; exact hretcan
  have hf15 : e.fetch s5 = some i15 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 15 i15 (by rw [hs5_mem]; exact hs4_load) hs5_rip rfl
      (by rw [bytes0_size]; decide)
  let s6 := X86.step i15 s5
  obtain ⟨hs6_mem0, hs6_rip, hs6_rsp, hs6_df, hs6_regs⟩ := step_i15 s5 hs5_live hs5_can
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrip0'' : s0.rip = e.base := by simpa [s0] using hrip0
    have htr_eq : runTrace e =
        [(s0.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i10), (s4.rip, i13), (s5.rip, i15)] := by
      unfold runTrace
      rw [hrip0'', hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip]
    rw [htr_eq]
    exact Run.step hlive hf0 (Run.step hs1_live hf3 (Run.step hs2_live hf7
      (Run.step hs3_live hf10 (Run.step hs4_live hf13 (Run.step hs5_live hf15 (Run.nil s6))))))
  · unfold runTrace; simp [closes, isReturn, isCall, i0, i3, i7, i10, i13, i15]
  · intro ⟨pc, ins⟩ hp
    unfold runTrace at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h <;> (rw [h]; rfl)
  · dsimp only [s6]; rw [hs6_regs .rax (by decide), hs5_rax]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [s6]; rw [hs6_rip, hs5_ret_mem]
    · dsimp only [s6]; rw [hs6_rsp, hs5_rsp]; rfl
    · intro g hg
      have hgr : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      dsimp only [s6]; rw [hs6_regs g hgr, hs5_cs g hg]
    · dsimp only [s6]; rw [hs6_df]; dsimp only [s5]; rw [hs5_df]; dsimp only [s4]; rw [hs4_df]
      dsimp only [s3]; rw [hs3_df]; dsimp only [s2]; rw [hs2_df]; dsimp only [s1]; rw [hs1_df, hdf]
  · dsimp only [s6]; rw [hs6_mem0, hs5_mem, hs4_mem]

private theorem obs_properties (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let obs := observe e.cpu ((runTrace e).map Prod.snd)
    dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr a.validator_index, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    dataBytes e true obs =
      ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e).length ≤ stepBound m a := by
  rcases hent with ⟨_, _, hfit_v, hfit_o, _⟩
  have hlive := hadm.live
  have hrdi : e.cpu.regs.get .rdi = addr a.validator_index := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  let s0 := e.cpu
  let s1 := X86.step i0 s0
  obtain ⟨hs1_live, _, _, _, _, hs1_regs⟩ := step_i0 s0 hlive
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by
    dsimp only [s1]; rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s1]; rw [hs1_regs .rsp (by decide)]
  let s2 := X86.step i3 s1
  obtain ⟨hs2_live, _, _, _, _, hs2_regs⟩ := step_i3 s1 hs1_live
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    dsimp only [s2]; rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s2]; rw [hs2_regs .rsp (by decide), hs1_rsp]
  let s3 := X86.step i7 s2
  obtain ⟨hs3_live, _, _, _, _, hs3_regs⟩ := step_i7 s2 hs2_live
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by
    dsimp only [s3]; rw [hs3_regs .rsi (by decide), hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s3]; rw [hs3_regs .rsp (by decide), hs2_rsp]
  let s4 := X86.step i10 s3
  obtain ⟨hs4_live, _, _, _, hs4_regs⟩ := step_i10 s3 hs3_live
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s4]; rw [hs4_regs, hs3_rsp]
  let s5 := X86.step i13 s4
  obtain ⟨_, _, _, _, _, hs5_regs⟩ := step_i13 s4 hs4_live
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s5]; rw [hs5_regs .rsp (by decide), hs4_rsp]
  have hobs : observe e.cpu ((runTrace e).map Prod.snd) =
      [(s0, i0), (s1, i3), (s2, i7), (s3, i10), (s4, i13), (s5, i15)] := rfl
  have hacc0 : accessOf i0 s0 = [⟨false, addr a.validator_index, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, s0, hrdi]
  have hacc3 : accessOf i3 s1 = [] := by simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc7 : accessOf i7 s2 = [] := by simp [accessOf, dataAccesses, i7, operandAccess]
  have hacc10 : accessOf i10 s3 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, i10, operandAccess, Ea.addr, Ea.offset, hs3_rsi]
  have hacc13 : accessOf i13 s4 = [] := by simp [accessOf, dataAccesses, i13, operandAccess]
  have hret_filt := ret_accesses_filtered e s5 i15 rfl
    (by rw [hbound]; dsimp [spec, stackBound]; decide)
    (by rw [hbound]; dsimp [spec, stackBound]; decide) hs5_rsp
  have hdb_false :
      dataBytes e false (observe e.cpu ((runTrace e).map Prod.snd)) =
        ((DataAccess.addresses ⟨false, addr a.validator_index, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    rw [hobs]
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7,
      hacc10, hacc13, List.nil_append]
    rw [List.filter_append, List.flatMap_append, List.filter_append]
    have hf10 : ((([⟨true, addr a.out, 8⟩] : List DataAccess).filter (·.write == false)).flatMap
        DataAccess.addresses) = [] := by simp
    rw [List.filter_append, List.flatMap_append, List.filter_append, hf10, List.filter_nil,
      List.nil_append, hret_filt.1, List.append_nil]
    simp
  have hdb_true :
      dataBytes e true (observe e.cpu ((runTrace e).map Prod.snd)) =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    rw [hobs]
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc7,
      hacc10, hacc13, List.nil_append]
    rw [List.filter_append, List.flatMap_append, List.filter_append]
    have hf0 : ((([⟨false, addr a.validator_index, 8⟩] : List DataAccess).filter (·.write == true)).flatMap
        DataAccess.addresses) = [] := by simp
    rw [hf0, List.filter_nil, List.nil_append, List.filter_append, List.flatMap_append,
      List.filter_append, hret_filt.2, List.append_nil]
    simp
  refine ⟨hdb_false, hdb_true, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hdb_false] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range, DataAccess.addresses] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    exact within_of_add hfit_v hj
  · intro p hp
    rw [hdb_true] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range, DataAccess.addresses] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    exact within_of_add hfit_o hj
  · rw [hobs]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  · rw [hobs]
    apply stackUse_eq_of_const e _ 8
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [s0]; bv_omega
      · rw [hs1_rsp]; bv_omega
      · rw [hs2_rsp]; bv_omega
      · rw [hs3_rsp]; bv_omega
      · rw [hs4_rsp]; bv_omega
      · rw [hs5_rsp]; bv_omega
    · simp
  · simp [runTrace, stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, hrun, hcl, _, hok, hret, hfmem⟩ := eval_fn e m a hent hfix hadm hbound
  have hobs := obs_properties e m a hent hfix hadm hbound
  rcases hent with ⟨_, _, _, hfit_o, _⟩
  refine ⟨⟨f, project e f (runTrace e), ⟨runTrace e, hrun, hcl, rfl⟩⟩, ?_⟩
  rintro f' run' ⟨tr', hr', hc', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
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
      steps := hobs.2.2.2.2.2.2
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
    rw [hfmem, writeSize_q_unchanged e.cpu.mem a.out _ hfit_o p hnw]
    exact hadm.memory p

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
    hpub _hagree hex1 hex2
  obtain ⟨f1', hrun1, hcl1, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', hrun2, hcl2, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  have hobs1 := obs_properties e₁ m₁ a hent1 hfix1 hadm1 hb1
  have hobs2 := obs_properties e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  obtain ⟨hbase, htext, _heoff, hbound_eq, _hrip_eq, hrsp_eq, _hdf_eq, _harg_eq⟩ := hpub
  have hpred_eq := filter_pred_eq e₁ e₂ hbase htext hrsp_eq hbound_eq
  dsimp [project]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · rw [hobs1.1, hobs2.1, hpred_eq]
  · rw [hobs1.2.1, hobs2.2.1, hpred_eq]
  · rw [hobs1.2.2.2.2.1, hobs2.2.2.2.2.1]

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
  let a : Args := ⟨0x20000, 0x20100⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let regs : Regs :=
    ((({} : Regs).set .rsp rsp).set .rdi (addr a.validator_index)).set .rsi (addr a.out)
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
        · change ¬(p - 0x1000#64).toNat < 16; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 16
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_is_builder_index

namespace Lantern.X86_64.lantern_is_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsBuilderIndex.Args :=
  Lantern.Proofs.X86_64.lantern_is_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsBuilderIndex.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_builder_index.stepBound

theorem equal : Lantern.Reference.IsBuilderIndex.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_builder_index.equal

theorem publicTrace : Lantern.Reference.IsBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_builder_index.nonVacuity

end Lantern.X86_64.lantern_is_builder_index
