import LanternReference.ConvertBuilderIndexToValidatorIndex
import LanternModels.X86_64.lantern_convert_builder_index_to_validator_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_convert_builder_index_to_validator_index` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_convert_builder_index_to_validator_index
open Lantern.Reference
open Lantern.Reference.ConvertBuilderIndexToValidatorIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 5

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.bit .bts .q (.reg .rax) (.imm 40#64), 5⟩
private def i8  : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i11 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i13 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 8  => some i8
  | 11 => some i11
  | 13 => some i13
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 14 := by decide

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
  simpa [Mem.readSize, u64At] using
    readN_toNat_eq_readLE mem m a 8 hm (by unfold Fits at hfit; exact hfit) (by decide)

private theorem readSize_q_eq_ofNat (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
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
      have hr := writeN_read_outside (mem.write a (v.truncate 8)) (a + 1) (v >>> 8) a n (by
        intro i hi heq
        have hi8 : i < 8 := by omega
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
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide : 14 < 2 ^ 64))]
    exact k.isLt

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

private theorem regs_set_same (regs : Regs) (g : GPR) (v : Val) :
    (regs.set g v).get g = v := by
  cases g <;> simp [Regs.get, Regs.set]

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
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (s.regs.get .rax ||| 0x0000010000000000#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hsh : (BitVec.ofNat 64 1 <<< ((40#64 : Val).toNat % 64) : Val) = 0x0000010000000000#64 := by
    decide
  have htr : Value.trunc .q (s.regs.get .rax ||| 0x0000010000000000#64) =
      s.regs.get .rax ||| 0x0000010000000000#64 := trunc_q _
  have heq : X86.step i3 s =
      let a := s.getReg .q .rax
      let n := (40#64 : Val).toNat % 64
      let bit := a.getLsbD n
      let res := Value.trunc .q (a ||| (BitVec.ofNat 64 1 <<< n))
      let (pfU, s1) := s.undefBit
      let (afU, s2) := s1.undefBit
      let (sfU, s3) := s2.undefBit
      let (ofU, s4) := s3.undefBit
      let s5 := s4.setFlags { s4.flags with cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
      (s5.setReg .q .rax res).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, hsh, htr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlive
  · rfl
  · rfl
  · rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i11 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i11 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i11, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i13 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i13 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i13, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

private def runTrace (e : Contract.Env) : List (Val × Instr) :=
  let b := e.base
  [(b, i0), (b + BitVec.ofNat 64 3, i3), (b + BitVec.ofNat 64 8, i8),
   (b + BitVec.ofNat 64 11, i11), (b + BitVec.ofNat 64 13, i13)]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace = runTrace e ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Contract.Returned e f ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref m a)) := by
  rcases hent with ⟨_, _, hfit_b, hfit_o, _⟩
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded; rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 := hadm.pc
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.builderIndex := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0' : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hrip0
  have hrip0'' : e.cpu.rip = e.base := by simpa using hrip0'
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hrip0' rfl
      (by rw [bytes0_size]; decide)
  let s1 := X86.step i0 e.cpu
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := step_i0 e.cpu hlive
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    dsimp only [s1]; rw [hs1_rip0, hrip0'']
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.builderIndex) := by
    dsimp only [s1]; rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat e.cpu.mem m a.builderIndex hmem0 hfit_b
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
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 8 := by
    dsimp only [s2]; rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (ref m a) := by
    dsimp only [s2]; rw [hs2_rax0, hs1_rax, ← bitVec_ref m a]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    dsimp only [s2]; rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s2]; rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; dsimp only [s2]; rw [hs2_regs g (by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hs1_cs g hg]
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 8 i8 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip rfl
      (by rw [bytes0_size]; decide)
  let s3 := X86.step i8 s2
  obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df, hs3_regs⟩ := step_i8 s2 hs2_live
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 11 := by
    dsimp only [s3]; rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref m a)) := by
    dsimp only [s3]; rw [hs3_mem0, hs2_mem, hs1_mem, hs2_rsi, hs2_rax]
  have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
    intro q hq hc
    have hda := hadm.dataApart q hq
    apply hda
    change (q - e.base).toNat < e.textSize
    rw [htext]
    exact hc
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := by
    rw [hs3_mem]
    exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out _ hfit_o hload hapart_code
  have hf11 : e.fetch s3 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 11 i11 hs3_load hs3_rip rfl
      (by rw [bytes0_size]; decide)
  let s4 := X86.step i11 s3
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := step_i11 s3 hs3_live
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 13 := by
    dsimp only [s4]; rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hs3_load
  have hf13 : e.fetch s4 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s4 13 i13 hs4_load hs4_rip rfl
      (by rw [bytes0_size]; decide)
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s4]; rw [hs4_regs .rsp (by decide), hs3_regs, hs2_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    dsimp only [s4]
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs4_regs g hg', hs3_regs g, hs2_cs g hg]
  have hret_mem : s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs4_rsp, hs4_mem, hs3_mem]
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
        (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (ref m a))).readN p k =
        e.cpu.mem.readN p k := by
      intro k
      induction k with
      | zero => intro p _; rfl
      | succ k ih =>
        intro p hp
        unfold Mem.readN
        have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
        have hread0 := writeSize_q_read_outside e.cpu.mem a.out (BitVec.ofNat 64 (ref m a)) p hfit_o h0
        have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
          intro j hj
          have := hp (j + 1) (by omega)
          have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rwa [← heq]
        rw [hread0, ih (p + 1) hk]
    exact hfn 8 (e.cpu.regs.get .rsp) hnw
  have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hret_mem]; exact hretcan
  let f := X86.step i13 s4
  obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_regs⟩ := step_i13 s4 hs4_live hs4_can
  have hrun_tr : Run e.fetch e.cpu
      [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i8), (s3.rip, i11), (s4.rip, i13)] f :=
    .step hlive hf0 (.step hs1_live hf3 (.step hs2_live hf8
      (.step hs3_live hf11 (.step hs4_live hf13 (.nil f)))))
  have htr_eq : [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i8), (s3.rip, i11), (s4.rip, i13)] =
      runTrace e := by
    unfold runTrace
    rw [hrip0'', hs1_rip, hs2_rip, hs3_rip, hs4_rip]
  refine ⟨f, runTrace e, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [← htr_eq]; exact hrun_tr
  · simp [runTrace, closes, isReturn, isCall, i0, i3, i8, i11, i13]
  · dsimp only [f]
    rw [hf_regs .rax (by decide), hs4_rax]
    rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [f]; rw [hf_rip, hret_mem]
    · dsimp only [f]; rw [hf_rsp, hs4_rsp]; rfl
    · intro g hg
      have hg' : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      dsimp only [f]; rw [hf_regs g hg', hs4_cs g hg]
    · dsimp only [f]; rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  · dsimp only [f]; rw [hf_mem, hs4_mem, hs3_mem]

private theorem obs_properties (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let obs := observe e.cpu ((runTrace e).map Prod.snd)
    dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr a.builderIndex, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    dataBytes e true obs =
      ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e).length ≤ stepBound m a := by
  rcases hent with ⟨_, _, hfit_b, hfit_o, _⟩
  have hlive := hadm.live
  have hrdi : e.cpu.regs.get .rdi = addr a.builderIndex := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  let s1 := X86.step i0 e.cpu
  obtain ⟨hs1_live, _, _, _, _, hs1_regs⟩ := step_i0 e.cpu hlive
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
  let s3 := X86.step i8 s2
  obtain ⟨hs3_live, _, _, _, hs3_regs⟩ := step_i8 s2 hs2_live
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s3]; rw [hs3_regs .rsp, hs2_rsp]
  let s4 := X86.step i11 s3
  obtain ⟨hs4_live, _, _, _, _, hs4_regs⟩ := step_i11 s3 hs3_live
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp only [s4]; rw [hs4_regs .rsp (by decide), hs3_rsp]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.builderIndex, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi]
  have hacc3 : accessOf i3 s1 = [] := by
    simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc8 : accessOf i8 s2 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, i8, operandAccess, Ea.addr, Ea.offset, hs2_rsi]
  have hacc11 : accessOf i11 s3 = [] := by
    simp [accessOf, dataAccesses, i11, operandAccess]
  have hacc13 : accessOf i13 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, i13, hs4_rsp]
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have hret_filt := ret_accesses_filtered e s4 i13 rfl (by rw [hbound, hsb]; decide)
    (by rw [hbound, hsb]; decide) hs4_rsp
  have hin_b : ∀ p ∈ DataAccess.addresses ⟨false, addr a.builderIndex, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_b hj
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_o hj
  have hmap : (runTrace e).map Prod.snd = [i0, i3, i8, i11, i13] := rfl
  have hobs : observe e.cpu [i0, i3, i8, i11, i13] =
      [(e.cpu, i0), (s1, i3), (s2, i8), (s3, i11), (s4, i13)] := rfl
  rw [hmap, hobs]
  have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i3), (s2, i8), (s3, i11), (s4, i13)] =
      ((DataAccess.addresses ⟨false, addr a.builderIndex, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    have hsp := hret_filt.1
    rw [hacc13] at hsp
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc8, hacc11, hacc13]
    simp [hsp]
  have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i8), (s3, i11), (s4, i13)] =
      ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc3, hacc8, hacc11, hacc13]
    simp
  refine ⟨hread_eq, hwrite_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hread_eq, List.mem_filter] at hp
    exact hin_b p hp.1
  · intro p hp
    rw [hwrite_eq, List.mem_filter] at hp
    exact hin_o p hp.1
  · apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply stackUse_eq_of_const e _ 8
    · intro x hx
      have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h8
      · dsimp only; rw [hs1_rsp]; exact h8
      · dsimp only; rw [hs2_rsp]; exact h8
      · dsimp only; rw [hs3_rsp]; exact h8
      · dsimp only; rw [hs4_rsp]; exact h8
    · simp
  · change [(e.base, i0), (e.base + BitVec.ofNat 64 3, i3), (e.base + BitVec.ofNat 64 8, i8),
      (e.base + BitVec.ofNat 64 11, i11), (e.base + BitVec.ofNat 64 13, i13)].length ≤ 5
    simp

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro (e : Contract.Env) m a hent hadm
  rcases hadm with ⟨hfix, hadm', hbound⟩
  obtain ⟨f, tr, hrun, hcl, htr, hok, hret, hfmem⟩ := eval_fn e m a hent hfix hadm' hbound
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hcl', hproj⟩
  obtain ⟨htr_eq, hf_eq⟩ := closes_unique hrun hcl hrun' hcl'
  subst htr_eq; subst hf_eq
  rw [hproj, htr]
  have hobs := obs_properties e m a hent hadm' hbound
  have hsb_eq : spec.stackBound .x86_64 m a = 8 := rfl
  dsimp only [project]
  refine ⟨⟨⟨hok, ref_lt m a, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret⟩
  · change readLE f.mem.read a.out 8 = ref m a
    rw [hfmem]
    change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (ref m a)) 8).read a.out 8 = ref m a
    rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (ref m a)) hent.2.2.2.1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a)]
  · intro p hp; exact Or.inl (hobs.2.2.2.1 p hp)
  · intro p hp; exact Or.inl (hobs.2.2.1 p hp)
  · intro p hnw _ _
    change f.mem.read p = m p
    rw [hfmem, writeSize_q_read_outside e.cpu.mem a.out _ p hent.2.2.2.1 hnw]
    exact hadm'.memory p
  · intro hne; exact absurd hok hne
  · intro hne; exact absurd hok hne
  · intro c hc; rw [hobs.2.2.2.2.1] at hc; contradiction
  · rw [hobs.2.2.2.2.2.1, hsb_eq]; exact Nat.le_refl 8
  · exact hobs.2.2.2.2.2.2

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hpub _ hex₁ hex₂
  rcases hadm₁ with ⟨hfix₁, hadm₁', hbound₁⟩
  rcases hadm₂ with ⟨hfix₂, hadm₂', hbound₂⟩
  rcases hex₁ with ⟨tr₁, hrun₁, hcl₁, rfl⟩
  rcases hex₂ with ⟨tr₂, hrun₂, hcl₂, rfl⟩
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', htr₁, _, _, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁' hbound₁
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', htr₂, _, _, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂' hbound₂
  obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
  obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
  subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
  rw [htr₁, htr₂]
  have hobs₁ := obs_properties e₁ m₁ a hent₁ hadm₁' hbound₁
  have hobs₂ := obs_properties e₂ m₂ a hent₂ hadm₂' hbound₂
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
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
  · rw [hobs₁.2.1, hobs₂.2.1]; simp only [hfilt_eq]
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
  let a : Args := ⟨0x20000, 0x20100⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.builderIndex)).set .rsi (addr a.out))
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
        · change ¬(p - 0x1000#64).toNat < 14; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 14
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index

namespace Lantern.X86_64.lantern_convert_builder_index_to_validator_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ConvertBuilderIndexToValidatorIndex.Args :=
  Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ConvertBuilderIndexToValidatorIndex.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index.stepBound

theorem equal : Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index.equal

theorem publicTrace : Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_convert_builder_index_to_validator_index.nonVacuity

end Lantern.X86_64.lantern_convert_builder_index_to_validator_index
