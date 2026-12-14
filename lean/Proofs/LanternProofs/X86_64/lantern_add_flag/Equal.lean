import LanternReference.AddFlag
import LanternModels.X86_64.lantern_add_flagImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence, public-trace
non-interference, and non-vacuity proofs for `lantern_add_flag` (`altair`..`gloas` ×
`mainnet`/`minimal`, 23 bytes).
-/
namespace Lantern.Proofs.X86_64.lantern_add_flag

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_add_flag
open Lantern.Reference
open Lantern.Reference.AddFlag
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.AddFlag.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private def i0  : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i6  : Instr := ⟨.mov .d (.reg .r8) (.imm 1#64), 6⟩
private def i12 : Instr := ⟨.shift .shl .d (.reg .r8) .cl, 3⟩
private def i15 : Instr := ⟨.bin .or .d (.reg .rax) (.reg .r8), 3⟩
private def i18 : Instr := ⟨.mov .b (.mem { base := some .rdx }) (.reg .rax), 2⟩
private def i20 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i22 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 6  => some i6
  | 12 => some i12
  | 15 => some i15
  | 18 => some i18
  | 20 => some i20
  | 22 => some i22
  | _  => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 23 := by decide

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem readN_write_ne (mem : Mem) (a p : Val) (v : BitVec 8) (n : Nat)
    (hne : ∀ j < n, p + BitVec.ofNat 64 j ≠ a) :
    (mem.write a v).readN p n = mem.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold Mem.readN
    have h0 : p ≠ a := by simpa using hne 0 (by omega)
    have hr0 : (mem.write a v).read p = mem.read p := Mem.read_write_ne mem a p v h0
    have hrest : (mem.write a v).readN (p + 1) k = mem.readN (p + 1) k :=
      ih (p + 1) (fun j hj => by
        rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hne (1 + j) (by omega))
    rw [hr0, hrest]

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    let b := s.mem.read (s.regs.get .rdi)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = b.setWidth 64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.get .rdi)))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  have hval : Value.trunc .d (Value.zext .b (s.mem.readSize .b (s.regs.get .rdi))) =
      (s.mem.read (s.regs.get .rdi)).setWidth 64 := by
    simp only [Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.trunc, Size.mask]
    apply BitVec.eq_of_toNat_eq
    have hlt : (s.mem.read (s.regs.get .rdi)).toNat < 256 := (s.mem.read (s.regs.get .rdi)).isLt
    simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
      show BitVec.toNat (255 : Val) = 2 ^ 8 - 1 from rfl,
      show BitVec.toNat (4294967295 : Val) = 2 ^ 32 - 1 from rfl,
      Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or,
      Nat.mod_eq_of_lt (by omega : (s.mem.read (s.regs.get .rdi)).toNat < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val, hval]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    let v := s.mem.readSize .q (s.regs.get .rsi)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = v ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i6 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i6 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 6#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = 1#64 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d 1#64 = 1#64 := by decide
  have heq : X86.step i6 s =
      (s.setReg .d .r8 1#64).setRip (s.rip + 6#64) := by
    simp [X86.step, hstop, i6, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i12 (s : Cpu) (hlive : s.ms = none) (hr8 : s.regs.get .r8 = 1#64)
    (k : Nat) (hk : k < 8) (hrcx : (s.regs.get .rcx).toNat = k) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = 1#64 <<< k ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .d ((s.getReg .b .rcx).setWidth 8) = k := by
    simp only [Flags.shiftCount, Cpu.getReg, Value.trunc, Size.mask]
    change (BitVec.setWidth 8 (s.regs.get .rcx &&& 255#64)).toNat % 32 = k
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, hrcx]
    change (k &&& 255) % 256 % 32 = k
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 8), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hr8_d : s.readOperand .d (s.rip + 3#64) (.reg .r8) = 1#64 := by
    simp [Cpu.readOperand, Cpu.getReg, hr8, Value.trunc, Size.mask]
  have hres : Value.trunc .d (1#64 <<< k) = 1#64 <<< k := by
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hexec : X86.step i12 s =
      if k = 0 then (s.setReg .d .r8 (1#64 <<< k)).setRip (s.rip + 3#64)
      else
        let s1 := s.undefBit.2.undefBit.2.undefBit.2
        ((s1.setFlags (Flags.shiftFlags .shl .d 1#64 (1#64 <<< k) k
            s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setReg
          .d .r8 (1#64 <<< k)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, hcnt, hr8_d, hres, Cpu.writeOperand]
  rw [hexec]
  split
  · refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · rw [Cpu.setRip_regs, setReg_d_val, hres]
    · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]
  · refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · rw [Cpu.setRip_regs, setReg_d_val, hres]
    · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i15 (s : Cpu) (hlive : s.ms = none)
    (b : BitVec 8) (hrax : s.regs.get .rax = b.setWidth 64)
    (k : Nat) (hk : k < 8) (hr8 : s.regs.get .r8 = 1#64 <<< k) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (b ||| (1#8 <<< k)).setWidth 64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have ha : s.readOperand .d (s.rip + 3#64) (.reg .rax) = b.setWidth 64 := by
    simp only [Cpu.readOperand, Cpu.getReg, hrax, Value.trunc, Size.mask]
    apply BitVec.eq_of_toNat_eq
    have hlt : b.toNat < 256 := b.isLt
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
    change b.toNat &&& (2 ^ 32 - 1) = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hb : s.readOperand .d (s.rip + 3#64) (.reg .r8) = 1#64 <<< k := by
    simp only [Cpu.readOperand, Cpu.getReg, hr8, Value.trunc, Size.mask]
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hres : Value.trunc .d (b.setWidth 64 ||| (1#64 <<< k)) = (b ||| (1#8 <<< k)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : b.toNat < 2 ^ 8 := b.isLt
    have hshift : (1#8 <<< k).toNat = (1#64 <<< k).toNat := by
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlt_k : (1#64 <<< k).toNat < 2 ^ 8 := by
      rw [← hshift]; exact (1#8 <<< k).isLt
    have hlt_or : (b.toNat ||| (1#64 <<< k).toNat) < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.or_lt_two_pow hlt hlt_k) (by decide)
    simp only [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      show (b.toNat ||| (1#8 <<< k).toNat) = (b.toNat ||| (1#64 <<< k).toNat) by rw [hshift],
      show (BitVec.toNat (4294967295 : Val)) = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_or,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt_or (by decide))]
  have heq : X86.step i15 s =
      let res := (b ||| (1#8 <<< k)).setWidth 64
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i15, Op.lockIllegal, wellFormed2, Operand.isMem,
      ha, hb, hres, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]
    have hlt : (b ||| (1#8 <<< k)).toNat < 256 := (b ||| (1#8 <<< k)).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc, Size.mask, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : (b ||| (1#8 <<< k)).toNat < 2 ^ 64)]
    change (b ||| (1#8 <<< k)).toNat &&& (2 ^ 32 - 1) = (b ||| (1#8 <<< k)).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i18 (s : Cpu) (hlive : s.ms = none)
    (v : BitVec 8) (hrax : s.regs.get .rax = v.setWidth 64) :
    let s' := X86.step i18 s
    s'.ms = none ∧
    s'.mem = s.mem.write (s.regs.get .rdx) v ∧
    s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hval : s.readOperand .b (s.rip + 2#64) (.reg .rax) = v.setWidth 64 := by
    simp only [Cpu.readOperand, Cpu.getReg, hrax, Value.trunc, Size.mask]
    apply BitVec.eq_of_toNat_eq
    have hlt : v.toNat < 256 := v.isLt
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
    change v.toNat &&& (2 ^ 8 - 1) = v.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  have hw : s.mem.writeSize .b (s.regs.get .rdx) (v.setWidth 64) =
      s.mem.write (s.regs.get .rdx) v := by
    simp only [Mem.writeSize, Mem.writeN, Size.bytes]
    have hvw : (v.setWidth 64).setWidth 8 = v := by
      apply BitVec.eq_of_toNat_eq
      have hlt : v.toNat < 256 := v.isLt
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
    rw [hvw]
  have heq : X86.step i18 s =
      (s.writeMem .b (s.regs.get .rdx) (v.setWidth 64)).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i18, Op.lockIllegal, wellFormed2, Operand.isMem,
      hval, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, ?_, rfl, rfl, rfl⟩
  simp [Cpu.setRip, Cpu.writeMem, hw]

private theorem step_i20 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i20 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i20 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, i20, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i22 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i22 s
    s'.ms = none ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i22 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i22, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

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

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ trace f, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      ((project e f trace).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
          (nonStackCodeFilter e) ∧
       (project e f trace).writes = [addr a.out] ∧
       (project e f trace).calls = [] ∧
       (project e f trace).effects = [] ∧
       (project e f trace).steps = 8) := by
  rcases hfix with ⟨htext_sz, hfetch, hload, hentry, _⟩
  rw [bytes0_size] at htext_sz
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.flags := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.flag_index := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList])
  rcases hent with ⟨hFlagsFit, _hIdxAlign, hIdxFit, hIdxLt, hOutFit, _hOutApartFlags, _hOutApartIdx⟩
  -- Step 0: i0
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hreg1⟩ := step_i0 e.cpu hadm.live
  let s1 := X86.step i0 e.cpu
  have hrip1' : s1.rip = e.base + BitVec.ofNat 64 3 := by rw [hrip1, hpc0, hpc_add]
  have hmem1_eq : s1.mem = e.cpu.mem := hmem1
  have hrax1' : s1.regs.get .rax = (m (addr a.flags)).setWidth 64 := by
    rw [hrax1, hrdi0, hadm.memory]
  have hrsi1 : s1.regs.get .rsi = addr a.flag_index := by rw [hreg1 .rsi (by decide), hrsi0]
  have hrdx1 : s1.regs.get .rdx = addr a.out := by rw [hreg1 .rdx (by decide), hrdx0]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := hreg1 .rsp (by decide)
  -- Step 1: i3
  have hf1 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (hmem1_eq ▸ hload0) hrip1' rfl (by decide)
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hrcx2, hreg2⟩ := step_i3 s1 hlive1
  let s2 := X86.step i3 s1
  have hrip2' : s2.rip = e.base + BitVec.ofNat 64 6 := by rw [hrip2, hrip1', hpc_add]
  have hmem2_eq : s2.mem = e.cpu.mem := hmem2.trans hmem1_eq
  have hrcx2_toNat : (s2.regs.get .rcx).toNat = u64At m a.flag_index := by
    rw [hrcx2, hrsi1, hmem1_eq]
    exact readSize_q_u64At e.cpu.mem m a.flag_index hadm.memory hIdxFit
  have hrax2 : s2.regs.get .rax = (m (addr a.flags)).setWidth 64 := by rw [hreg2 .rax (by decide), hrax1']
  have hrdx2 : s2.regs.get .rdx = addr a.out := by rw [hreg2 .rdx (by decide), hrdx1]
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg2 .rsp (by decide), hrsp1]
  -- Step 2: i6
  have hf2 : e.fetch s2 = some i6 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 6 i6 (hmem2_eq ▸ hload0) hrip2' rfl (by decide)
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hr8_3, hreg3⟩ := step_i6 s2 hlive2
  let s3 := X86.step i6 s2
  have hrip3' : s3.rip = e.base + BitVec.ofNat 64 12 := by rw [hrip3, hrip2', hpc_add]
  have hmem3_eq : s3.mem = e.cpu.mem := hmem3.trans hmem2_eq
  have hrcx3_toNat : (s3.regs.get .rcx).toNat = u64At m a.flag_index := by
    rw [hreg3 .rcx (by decide), hrcx2_toNat]
  have hrax3 : s3.regs.get .rax = (m (addr a.flags)).setWidth 64 := by rw [hreg3 .rax (by decide), hrax2]
  have hrdx3 : s3.regs.get .rdx = addr a.out := by rw [hreg3 .rdx (by decide), hrdx2]
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg3 .rsp (by decide), hrsp2]
  -- Step 3: i12
  have hf3 : e.fetch s3 = some i12 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 12 i12 (hmem3_eq ▸ hload0) hrip3' rfl (by decide)
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hr8_4, hreg4⟩ :=
    step_i12 s3 hlive3 hr8_3 (u64At m a.flag_index) hIdxLt hrcx3_toNat
  let s4 := X86.step i12 s3
  have hrip4' : s4.rip = e.base + BitVec.ofNat 64 15 := by rw [hrip4, hrip3', hpc_add]
  have hmem4_eq : s4.mem = e.cpu.mem := hmem4.trans hmem3_eq
  have hrax4 : s4.regs.get .rax = (m (addr a.flags)).setWidth 64 := by rw [hreg4 .rax (by decide), hrax3]
  have hrdx4 : s4.regs.get .rdx = addr a.out := by rw [hreg4 .rdx (by decide), hrdx3]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg4 .rsp (by decide), hrsp3]
  -- Step 4: i15
  have hf4 : e.fetch s4 = some i15 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 15 i15 (hmem4_eq ▸ hload0) hrip4' rfl (by decide)
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrax5, hreg5⟩ :=
    step_i15 s4 hlive4 (m (addr a.flags)) hrax4 (u64At m a.flag_index) hIdxLt hr8_4
  let s5 := X86.step i15 s4
  have hrip5' : s5.rip = e.base + BitVec.ofNat 64 18 := by rw [hrip5, hrip4', hpc_add]
  have hmem5_eq : s5.mem = e.cpu.mem := hmem5.trans hmem4_eq
  have hrdx5 : s5.regs.get .rdx = addr a.out := by rw [hreg5 .rdx (by decide), hrdx4]
  have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg5 .rsp (by decide), hrsp4]
  -- Step 5: i18
  have hf5 : e.fetch s5 = some i18 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 18 i18 (hmem5_eq ▸ hload0) hrip5' rfl (by decide)
  let expByte : BitVec 8 := m (addr a.flags) ||| (1#8 <<< u64At m a.flag_index)
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hreg6⟩ := step_i18 s5 hlive5 expByte hrax5
  let s6 := X86.step i18 s5
  have hrip6' : s6.rip = e.base + BitVec.ofNat 64 20 := by rw [hrip6, hrip5', hpc_add]
  have hmem6_eq : s6.mem = e.cpu.mem.write (addr a.out) expByte := by rw [hmem6, hrdx5, hmem5_eq]
  have hOutWr : spec.writable m a (addr a.out) := by
    change Within a.out 1 (addr a.out)
    simpa using within_of_add hOutFit (j := 0) (by omega)
  have hload6 : bytesLoaded bytes0 e.base s6.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hmem6_eq]
    have hne : e.base + BitVec.ofNat 64 k.val ≠ addr a.out := by
      intro heq
      have hcd : code e (addr a.out) := by
        rw [← heq]
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk64, htext_sz]
        exact k.isLt
      exact hadm.dataApart (addr a.out) hOutWr hcd
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact (hload0.2 k).2
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg6, hrsp5]
  -- Step 6: i20
  have hf6 : e.fetch s6 = some i20 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 20 i20 hload6 hrip6' rfl (by decide)
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrax7, hreg7⟩ := step_i20 s6 hlive6
  let s7 := X86.step i20 s6
  have hrip7' : s7.rip = e.base + BitVec.ofNat 64 22 := by rw [hrip7, hrip6', hpc_add]
  have hmem7_eq : s7.mem = s6.mem := hmem7
  have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg7 .rsp (by decide), hrsp6]
  -- Step 7: i22 (ret)
  have hbound8 : e.bound = 8 := by rw [hbound]; rfl
  have hrsp_stk : ∀ j < 8, Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    unfold Contract.stack Contract.stackLow
    have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound = e.cpu.regs.get .rsp := by
      rw [hbound8]; bv_omega
    rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), hbound8]
    exact hj
  have hret_slot_eq : s7.mem.readSize .q (s7.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem7_eq, hmem6_eq, hrsp7]
    simp only [Mem.readSize]
    exact readN_write_ne e.cpu.mem (addr a.out) (e.cpu.regs.get .rsp) expByte 8 (fun j hj heq =>
      (hadm.stackApart _ (hrsp_stk j hj)).2.2 (by rw [heq]; exact hOutWr))
  have hcan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hret_slot_eq]; exact hadm.returnCanonical
  have hf7 : e.fetch s7 = some i22 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 22 i22 (hmem7_eq ▸ hload6) hrip7' rfl (by decide)
  obtain ⟨_hlive8, hrip8, hrsp8, hreg8, hmem8, hdf8⟩ := step_i22 s7 hlive7 hcan7
  let s8 := X86.step i22 s7
  -- Assemble Run and closes
  let tr : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6), (s3.rip, i12),
     (s4.rip, i15), (s5.rip, i18), (s6.rip, i20), (s7.rip, i22)]
  have hrun : Run e.fetch e.cpu tr s8 :=
    .step hadm.live hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3
      (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.step hlive7 hf7 (.nil _))))))))
  have hcl : closes 0 tr = true := rfl
  have hmem8_eq : s8.mem = e.cpu.mem.write (addr a.out) expByte := by rw [hmem8, hmem7_eq, hmem6_eq]
  have hstatus : (s8.regs.get .rax).toNat = Status.OK := by
    rw [hreg8 .rax (by decide), hrax7]; rfl
  have hres_byte : byteAt s8.mem.read a.out = expectedFlags m a := by
    apply UInt8.eq_of_toBitVec_eq
    change s8.mem.read (addr a.out) = (expectedFlags m a).toBitVec
    rw [hmem8_eq, Mem.read_write_same, expectedFlags_eq m a hIdxLt]
  have hpres : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → s8.mem.read p = m p := by
    intro p hnw _
    have hne : p ≠ addr a.out := by
      intro heq; apply hnw; rw [heq]; exact hOutWr
    rw [hmem8_eq, Mem.read_write_ne _ _ _ _ hne, hadm.memory]
  have hret : Returned e s8 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrip8, hret_slot_eq]
    · rw [hrsp8, hrsp7]
    · intro r hr
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hne_rsp : r ≠ .rsp := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rax : r ≠ .rax := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rcx : r ≠ .rcx := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_r8 : r ≠ .r8 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg8 r hne_rsp, hreg7 r hne_rax, hreg6, hreg5 r hne_rax, hreg4 r hne_r8,
          hreg3 r hne_r8, hreg2 r hne_rcx, hreg1 r hne_rax]
    · rw [hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hadm.direction]
  -- Trace projection
  have hobs : observe e.cpu (tr.map Prod.snd) =
      [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i22)] := rfl
  have hda0 : accessOf i0 e.cpu = [⟨false, addr a.flags, 1⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi0]
  have hda1 : accessOf i3 s1 = [⟨false, addr a.flag_index, 8⟩] := by
    simp [accessOf, dataAccesses, i3, operandAccess, Ea.addr, Ea.offset, hrsi1]
  have hda2 : accessOf i6 s2 = [] := rfl
  have hda3 : accessOf i12 s3 = [] := rfl
  have hda4 : accessOf i15 s4 = [] := rfl
  have hda5 : accessOf i18 s5 = [⟨true, addr a.out, 1⟩] := by
    simp [accessOf, dataAccesses, i18, operandAccess, Ea.addr, Ea.offset, hrdx5]
  have hda6 : accessOf i20 s6 = [] := rfl
  have hda7 : accessOf i22 s7 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, i22, hrsp7]
  have hacc : accessList (observe e.cpu (tr.map Prod.snd)) =
      [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩,
       ⟨true, addr a.out, 1⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessList, hobs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
  have hreads_eq : (project e s8 tr).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
        (nonStackCodeFilter e) := by
    dsimp only [project, dataBytes]
    rw [hacc]
    have hnil : ((List.range 8).map (fun j => e.cpu.regs.get .rsp + BitVec.ofNat 64 j)).filter
        (nonStackCodeFilter e) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨j, hj, rfl⟩
      simp [nonStackCodeFilter, hrsp_stk j (List.mem_range.mp hj)]
    have hr1 : DataAccess.addresses ⟨false, addr a.flags, 1⟩ = [addr a.flags] := by
      simp [DataAccess.addresses, List.range_succ]
    have hr8 : DataAccess.addresses ⟨false, addr a.flag_index, 8⟩ =
        (List.range 8).map (fun j => addr a.flag_index + BitVec.ofNat 64 j) := rfl
    have hrrsp : DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩ =
        (List.range 8).map (fun j => e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := rfl
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩,
        ⟨true, addr a.out, 1⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] : List DataAccess).filter (·.write == false) =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := rfl
    rw [hflt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hr1, hr8, hrrsp, ← List.append_assoc]
    change (((([addr a.flags] ++ (List.range 8).map (fun j => addr a.flag_index + BitVec.ofNat 64 j)) ++
        (List.range 8).map (fun j => e.cpu.regs.get .rsp + BitVec.ofNat 64 j)).filter
        (nonStackCodeFilter e))) = _
    rw [List.filter_append, hnil, List.append_nil]
  have hout_nsc : nonStackCodeFilter e (addr a.out) = true := by
    have hns : ¬Contract.stack e (addr a.out) := fun h => (hadm.stackApart _ h).2.2 hOutWr
    have hnc : ¬code e (addr a.out) := fun h => hadm.dataApart _ hOutWr h
    simp [nonStackCodeFilter, hns, hnc]
  have hwrites_eq : (project e s8 tr).writes = [addr a.out] := by
    dsimp only [project, dataBytes]
    rw [hacc]
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩,
        ⟨true, addr a.out, 1⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] : List DataAccess).filter (·.write == true) =
        [⟨true, addr a.out, 1⟩] := rfl
    have hw1 : DataAccess.addresses ⟨true, addr a.out, 1⟩ = [addr a.out] := by
      simp [DataAccess.addresses, List.range_succ]
    rw [hflt, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw1]
    change ([addr a.out].filter (nonStackCodeFilter e)) = [addr a.out]
    simp [hout_nsc]
  have hcalls_eq : (project e s8 tr).calls = [] := by
    simp [project, hobs, calls, callName, i0, i3, i6, i12, i15, i18, i20, i22]
  have hstk_le : (project e s8 tr).stack ≤ 8 := by
    simp only [project, hobs, stackUse, List.foldl_cons, List.foldl_nil,
      hrsp1, hrsp2, hrsp3, hrsp4, hrsp5, hrsp6, hrsp7]
    have hle : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8 :=
      rsp_diff_le_8 (e.cpu.regs.get .rsp)
    omega
  have hreads_ok : ∀ p ∈ (project e s8 tr).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    rcases List.mem_append.mp hp.1 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      subst h1
      exact Or.inl (Or.inl (by change Within a.flags 1 (addr a.flags); simpa using within_of_add hFlagsFit (j := 0) (by omega)))
    · rw [List.mem_map] at h2
      rcases h2 with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (by
        change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
        exact within_of_add hIdxFit (List.mem_range.mp hj)))
  have hwrites_ok : ∀ p ∈ (project e s8 tr).writes, spec.writable m a p := by
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hOutWr
  refine ⟨tr, s8, hrun, hcl, ?_, hret, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
  exact
    { result := ⟨hstatus, hres_byte⟩
      writes := fun p hp => Or.inl (hwrites_ok p hp)
      reads := fun p hp => (hreads_ok p hp).elim Or.inl (fun hw => Or.inr (Or.inl hw))
      unchanged := fun p hnw _ hns => hpres p hnw hns
      rollback := fun h => absurd hstatus h
      noFailedEffects := fun h => absurd hstatus h
      calls := by rw [hcalls_eq]; simp
      stack := hstk_le
      steps := by simp [project, tr, stepBound]
      effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨trace, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub _ hex1 hex2
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, hrd1, hwr1, hcll1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, hrd2, hwr2, hcll2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  have hfilt : nonStackCodeFilter e₁ = nonStackCodeFilter e₂ :=
    nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  refine ⟨?_, ?_, hcll1.trans hcll2.symm, heff1.trans heff2.symm, hst1.trans hst2.symm⟩
  · rw [hrd1, hrd2, hfilt]
  · rw [hwr1, hwr2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let mem0 : Mem := mkCodeMem base bytes0
  let mem : Mem := mem0.write (addr a.flag_index) 3#8
  let regs : Regs :=
    (((Regs.set default .rdi (addr a.flags)).set .rsi (addr a.flag_index)).set .rdx (addr a.out)).set .rsp rsp
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
  let e : Env :=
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
  have hload0 : bytesLoaded bytes0 base mem0 :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hne : base + BitVec.ofNat 64 k.val ≠ addr a.flag_index := by
      intro h
      have ht := congrArg BitVec.toNat h
      have hk := k.isLt
      have h23 : bytes0.size = 23 := bytes0_size
      simp [base, addr, a, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      omega
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact (hload0.2 k).2
  have hent : spec.entry mem.read a := by
    refine ⟨by unfold Fits a; decide, by decide, by unfold Fits a; decide, ?_,
      by unfold Fits a; decide, by unfold Apart a; decide, by unfold Apart a; decide⟩
    have h3 : u64At mem.read a.flag_index = 3 := by
      have h0 : mem.read (addr a.flag_index) = 3#8 := Mem.read_write_same _ _ _
      have hnz : ∀ j, 1 ≤ j → j < 8 → mem.read (addr (a.flag_index + j)) = 0#8 := by
        intro j hj1 hj8
        rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hb0 : (byteAt mem.read a.flag_index).toNat = 3 := by
        simp only [byteAt, h0]; rfl
      have hb : ∀ j, 1 ≤ j → j < 8 → (byteAt mem.read (a.flag_index + j)).toNat = 0 := by
        intro j hj1 hj8; simp only [byteAt, hnz j hj1 hj8]; rfl
      simp only [u64At, readLE, Nat.add_assoc, hb0, hb 1 (by omega) (by omega),
        hb 2 (by omega) (by omega), hb 3 (by omega) (by omega), hb 4 (by omega) (by omega),
        hb 5 (by omega) (by omega), hb 6 (by omega) (by omega), hb 7 (by omega) (by omega)]
    rw [h3]; decide
  refine ⟨e, mem.read, a, hent, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, Contract.stackLow, e, cpu, rsp, regs] at hp
        have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          change (p - (0x10008#64 + 8 - 8#64)).toNat < 8 at hp
          have hsub : (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 := by decide
          rw [hsub] at hp
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬((p - base).toNat < bytes0.size)
          rw [bytes0_size]; dsimp only [base]; bv_omega
        · rintro (h | h) <;> { unfold Within at h; dsimp only [a] at h; omega }
        · intro h; have h' : Within a.out 1 p := h; unfold Within at h'; dsimp only [a] at h'; omega
      dataApart := fun p hp => by
        have hp' : Within a.out 1 p := hp
        unfold Within at hp'
        dsimp only [a] at hp'
        change ¬((p - base).toNat < bytes0.size)
        rw [bytes0_size]; dsimp only [base]; bv_omega
      codePerm := fun _ _ => ⟨rfl, rfl⟩
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ _ => rfl
      writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.Proofs.X86_64.lantern_add_flag

namespace Lantern.X86_64.lantern_add_flag

abbrev machine : Lantern.Contract.Machine Lantern.Reference.AddFlag.Args :=
  Lantern.Proofs.X86_64.lantern_add_flag.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.AddFlag.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_add_flag.stepBound

theorem equal : Lantern.Reference.AddFlag.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_add_flag.equal

theorem publicTrace : Lantern.Reference.AddFlag.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_add_flag.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.AddFlag.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_add_flag.nonVacuity

end Lantern.X86_64.lantern_add_flag
