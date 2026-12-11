import LanternReference.IsProposerEquivocation
import LanternModels.X86_64.lantern_is_proposer_equivocationImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_proposer_equivocation` (`fork` object, 88 bytes,
presets `mainnet` and `minimal`, forks `phase0..gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_is_proposer_equivocation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_proposer_equivocation
open Lantern.Reference
open Lantern.Reference.IsProposerEquivocation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsProposerEquivocation.spec
abbrev argsList := Lantern.Reference.IsProposerEquivocation.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 * blocksCount m a + 15

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (subst hp; rfl)

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = 88 := by
  cases p <;> decide

private abbrev i00 (p : Preset) : Instr :=
  ⟨.imulr .q .r11 (.reg .rsi) (some (BitVec.ofNat 64 (blockNodeSize p))), 7⟩
private abbrev i07 : Instr := ⟨.bin .add .q (.reg .r11) (.mem { base := some .rdi, disp := 0x108#64 }), 7⟩
private abbrev i0e : Instr := ⟨.lea .q .rax { base := some .rdi, index := some .r11, scale := .s1 }, 4⟩
private abbrev i12 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rax, disp := 0x48#64 }), 4⟩
private abbrev i16 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rax, disp := 0x40#64 }), 4⟩
private abbrev i1a : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 0x110#64 }), 7⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rdi, disp := 0x108#64 }), 7⟩
private abbrev i28 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
private abbrev i2b : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private abbrev i2e : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private abbrev i31 : Instr := ⟨.jcc .e 0x1b#64, 2⟩
private abbrev i33 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsi, disp := 0x48#64 }), 4⟩
private abbrev i37 : Instr := ⟨.jcc .ne 0x9#64, 2⟩
private abbrev i39 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem { base := some .rsi, disp := 0x40#64 }), 4⟩
private abbrev i3d : Instr := ⟨.jcc .ne 0x3#64, 2⟩
private abbrev i3f : Instr := ⟨.un .inc .q (.reg .r8), 3⟩
private abbrev i42 (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .rsi) (.imm (BitVec.ofNat 64 (blockNodeSize p))), 7⟩
private abbrev i49 : Instr := ⟨.un .dec .q (.reg .r9), 3⟩
private abbrev i4c : Instr := ⟨.jmp (.rel 0xffffffffffffffe0#64), 2⟩
private abbrev i4e : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i50 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 1#64), 4⟩
private abbrev i54 : Instr := ⟨.setcc .a (.reg .rax), 3⟩
private abbrev i57 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some (i00 p)
  | 0x07 => some i07
  | 0x0e => some i0e
  | 0x12 => some i12
  | 0x16 => some i16
  | 0x1a => some i1a
  | 0x21 => some i21
  | 0x28 => some i28
  | 0x2b => some i2b
  | 0x2e => some i2e
  | 0x31 => some i31
  | 0x33 => some i33
  | 0x37 => some i37
  | 0x39 => some i39
  | 0x3d => some i3d
  | 0x3f => some i3f
  | 0x42 => some (i42 p)
  | 0x49 => some i49
  | 0x4c => some i4c
  | 0x4e => some i4e
  | 0x50 => some i50
  | 0x54 => some i54
  | 0x57 => some i57
  | _    => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

private theorem closes_cons_other {d : Nat} {pc : Val} {i : Instr} {rest : List (Val × Instr)}
    (hnr : isReturn i = false) (hnc : isCall i = false) :
    closes d ((pc, i) :: rest) = closes d rest := by
  simp [closes, hnr, hnc]

/-! ### Instruction Step Lemmas -/

private theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
    (Value.imulPair .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)).1 = BitVec.ofNat 64 (k * c) := by
  have hklt : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclt : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmk : Value.msb .q (BitVec.ofNat 64 k) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hklt]
    exact Nat.testBit_lt_two_pow hk
  have hmc : Value.msb .q (BitVec.ofNat 64 c) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hclt]
    exact Nat.testBit_lt_two_pow hc
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits,
    Bool.false_eq_true, ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem step_imul_r11_rsi (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i00 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r11 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 (blockNodeSize p))).1 ∧
    (∀ g, g ≠ .r11 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r11 (.reg .rsi) (some (BitVec.ofNat 64 (blockNodeSize p)))
    (len := 7) hlive (by decide) rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Cpu.setReg, Cpu.setRip_regs, Regs.get_set_same]
  · intro g hg; simp [Cpu.setReg, Cpu.setRip_regs, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_lea_rax_rdi_r11 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0e s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rdi + s.regs.get .r11 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q .rax { base := some .rdi, index := some .r11, scale := .s1 } (len := 4) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.offset, Scale.toVal, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q dst src (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_ri (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s =
      let a := s.getReg .q dst
      let b := Value.trunc .q v
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Cpu.setReg, Cpu.setRip_regs, Regs.get_set_same]
  · intro g hg; simp [Cpu.setReg, Cpu.setRip_regs, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_xor_zero_d (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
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

private theorem step_test_self (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_test_reg_reg .q r r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.logic, Flags.fromResult, Value.isZero, getReg_q, trunc_q]
  have hand : s.regs.get r &&& s.regs.get r = s.regs.get r := BitVec.and_self
  rw [hand]
  by_cases h0 : s.regs.get r = 0#64
  · rw [h0]; decide
  · simp [h0]

private theorem step_cmp_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = rhs) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
  by_cases h1 : s.regs.get dst = s.mem.readSize .q (s.regs.get base + disp)
  · rw [h1, BitVec.sub_self]; simp
  · have hnz : s.regs.get dst - s.mem.readSize .q (s.regs.get base + disp) ≠ 0#64 := by
      intro hsub; apply h1; bv_omega
    simp [hnz, h1]

private theorem step_inc_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .inc .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_inc_reg .q r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_dec_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.subResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cc_a_sub_q (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, Flags.subCF, uval_q]
  have hiz : Value.isZero .q (x - y) = decide (x = y) := by
    unfold Value.isZero
    rw [trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hsub; bv_omega
    · intro heq; rw [heq, BitVec.sub_self]; rfl
  rw [hiz]
  by_cases hlt : x.toNat < y.toNat
  · have hne : x ≠ y := fun h => by subst h; omega
    simp [hlt, hne]; omega
  · by_cases heq : x = y
    · subst heq; simp [Nat.lt_irrefl]
    · have hyx : y.toNat < x.toNat := by
        have hne_nat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      simp [hlt, heq, hyx]

private theorem step_cmp_r8_one (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i50 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .a s'.flags = decide (1 < (s.regs.get .r8).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i50 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .r8) 1#64 s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setFlags]
  rw [heq, getReg_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [cc_a_sub_q]

private theorem step_seta_rax (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i54 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if Cc.eval .a s.flags then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_setcc_reg .a .rax (len := 3) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Regs.get_set_same, hrax]
    cases Cc.eval .a s.flags <;> decide
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jmp_inst (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jmp (.rel d), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel d (len := len) hlive hcan
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret_inst (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i57 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := 1) hlive (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

/-! ### Public Trace Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private def rawAddrs (a : Nat) : List Lantern.Reference.Address :=
  (DataAccess.mk false (addr a) 8).addresses

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args)
    (tp ts idx rem : Nat) : List Lantern.Reference.Address :=
  match rem with
  | 0 => []
  | k + 1 =>
    rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) ++
    (if nodeProposerIndex a.preset m a idx = tp then
      rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)
     else []) ++
    loopRawReads m a tp ts (idx + 1) k

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let na := blockNodeAddr a.preset m a a.node
  let tp := nodeProposerIndex a.preset m a a.node
  let ts := nodeSlot a.preset m a a.node
  rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
  rawAddrs (na + BLOCK_NODE_PROPOSER_INDEX) ++
  rawAddrs (na + BLOCK_NODE_SLOT) ++
  rawAddrs (a.store + STORE_BLOCKS_COUNT) ++
  rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
  loopRawReads m a tp ts 0 (blocksCount m a)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args)
    (tp ts idx rem : Nat) : Nat :=
  match rem with
  | 0 => 6
  | k + 1 =>
    (if nodeProposerIndex a.preset m a idx = tp then
      if nodeSlot a.preset m a idx = ts then 10 else 9
     else 7) +
    loopSteps m a tp ts (idx + 1) k

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 + loopSteps m a
    (nodeProposerIndex a.preset m a a.node)
    (nodeSlot a.preset m a a.node)
    0 (blocksCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) (tp ts : Nat) :
    ∀ rem idx, loopSteps m a tp ts idx rem ≤ 10 * rem + 6
  | 0, _ => by simp [loopSteps]
  | k + 1, idx => by
    have ih := loopSteps_le m a tp ts k (idx + 1)
    unfold loopSteps
    split <;> (try split) <;> omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have h := loopSteps_le m a
    (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node)
    (blocksCount m a) 0
  omega

private theorem dataBytes_cons (e : Env) (b : Bool) (x : Cpu × Instr) (xs : List (Cpu × Instr)) :
    dataBytes e b (x :: xs) = dataBytes e b [x] ++ dataBytes e b xs :=
  dataBytes_append e b [x] xs

private theorem dataBytes_single_read (e : Env) (s : Cpu) (i : Instr) (a : Nat)
    (hacc : dataAccesses i s = some [DataAccess.mk false (addr a) 8]) :
    dataBytes e false [(s, i)] = (rawAddrs a).filter (pubFilter e) := by
  simp [dataBytes, accessList, accessOf, hacc, rawAddrs]; rfl

private theorem dataBytes_nil_of_none (e : Env) (s : Cpu) (i : Instr)
    (hacc : dataAccesses i s = some []) :
    dataBytes e false [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem dataBytes_write_nil_of_none (e : Env) (s : Cpu) (i : Instr)
    (hacc : dataAccesses i s = some []) :
    dataBytes e true [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem dataBytes_write_nil_of_read (e : Env) (s : Cpu) (i : Instr) (p : Val)
    (hacc : dataAccesses i s = some [DataAccess.mk false p 8]) :
    dataBytes e true [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem dataAccesses_cmp_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_add_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem mem_calleeSaved_ne_rsp {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsp := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_rax {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rax := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_r11 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r11 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_rcx {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rcx := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_rdx {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rdx := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_rsi {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsi := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_r8 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r8 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_r9 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r9 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

/-! ### Fits & Memory Congruence Helpers -/

private theorem fits_bo {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits STORE_FIXED CONFIG_SIZE at h
  unfold Fits STORE_BLOCKS_OFFSET; omega

private theorem fits_bc {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_COUNT) 8 := by
  unfold Fits STORE_FIXED CONFIG_SIZE at h
  unfold Fits STORE_BLOCKS_COUNT; omega

private theorem fits_node_field {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    {i off : Nat} (hi : i < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize p) :
    Fits (blockNodeAddr p m a i + off) 8 := by
  unfold Fits at hfit ⊢; unfold blockNodeAddr
  have hmul : i * blockNodeSize p + blockNodeSize p ≤ blocksCount m a * blockNodeSize p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  omega

private theorem blockNodeSize_pos (p : Preset) : 0 < blockNodeSize p := by
  cases p <;> decide

private theorem node_idx_lt_2_56 {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    {i : Nat} (hi : i < blocksCount m a) :
    i < 2 ^ 56 ∧ i * blockNodeSize p < 2 ^ 64 := by
  unfold Fits at hfit
  have hsz : 328 ≤ blockNodeSize p := by cases p <;> decide
  have hmul : i * blockNodeSize p < blocksCount m a * blockNodeSize p :=
    Nat.mul_lt_mul_of_pos_right hi (blockNodeSize_pos p)
  have hlt64 : i * blockNodeSize p < 2 ^ 64 := by omega
  have hlt56 : i < 2 ^ 56 := by
    have h328 : i * 328 ≤ i * blockNodeSize p := Nat.mul_le_mul_left i hsz
    omega
  exact ⟨hlt56, hlt64⟩

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b w = readLE m₂ b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 := h 0 (by omega)
    have hrest : readLE m₁ (b + 1) w = readLE m₂ (b + 1) w :=
      readLE_congr m₁ m₂ (b + 1) w fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, hrest]

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {b₁ b₂ : Nat}
    (hb : b₁ = b₂) (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  subst hb
  exact readLE_congr m₁ m₂ b₁ 8 h

private theorem readable_congr_params {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₁ a = blocksPartOffset m₂ a ∧
    blocksCount m₁ a = blocksCount m₂ a := by
  have hfit : Fits a.store STORE_FIXED := hent1.2.1
  constructor
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_OFFSET + j < STORE_FIXED := by
      unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add (a := a.store) (n := STORE_FIXED) hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_COUNT + j < STORE_FIXED := by
      unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add (a := a.store) (n := STORE_FIXED) hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin

private theorem nodeFields_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx ∧
    nodeProposerIndex a.preset m₁ a idx = nodeProposerIndex a.preset m₂ a idx ∧
    nodeSlot a.preset m₁ a idx = nodeSlot a.preset m₂ a idx := by
  have hfit_base : Fits (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset) :=
    hent1.2.2.2.2.1
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have haddr : blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    simp [blockNodeAddr, blocksBase, hbo]
  refine ⟨haddr, ?_, ?_⟩
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add (a := blocksBase m₁ a) (n := blocksCount m₁ a * blockNodeSize a.preset)
      hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PROPOSER_INDEX + j by unfold blockNodeAddr; omega] at hin
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add (a := blocksBase m₁ a) (n := blocksCount m₁ a * blockNodeSize a.preset)
      hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j by unfold blockNodeAddr; omega] at hin

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    (tp ts : Nat) :
    ∀ rem idx, idx + rem ≤ blocksCount m₁ a →
      loopRawReads m₁ a tp ts idx rem = loopRawReads m₂ a tp ts idx rem ∧
      loopSteps m₁ a tp ts idx rem = loopSteps m₂ a tp ts idx rem
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, idx, hle => by
    have hidx : idx < blocksCount m₁ a := by omega
    obtain ⟨haddr, hp, hs⟩ := nodeFields_congr hent1 hagree hbo hidx
    obtain ⟨ihr, ihs⟩ := loop_congr m₁ m₂ a hent1 hagree hbo tp ts k (idx + 1) (by omega)
    constructor
    · unfold loopRawReads
      rw [haddr, hp, ihr]
    · unfold loopSteps
      rw [hp, hs, ihs]

/-! ### Loop Execution & Modular Trace Proofs -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hmem : ∀ p, e.cpu.mem.read p = m p)
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hbound : e.bound = 8)
    (hbound_lt : e.bound < 2 ^ 64)
    (tp ts : Nat) (htp_lt : tp < 2 ^ 64) (hts_lt : ts < 2 ^ 64) :
    ∀ (rem idx acc : Nat) (s : Cpu),
      idx + rem = blocksCount m a →
      acc + rem ≤ blocksCount m a →
      s.ms = none →
      s.mem = e.cpu.mem →
      s.rip = e.base + 0x2e#64 →
      s.flags.df = false →
      s.regs.get .rcx = BitVec.ofNat 64 tp →
      s.regs.get .rdx = BitVec.ofNat 64 ts →
      s.regs.get .rsi = addr (blockNodeAddr a.preset m a idx) →
      s.regs.get .r9 = BitVec.ofNat 64 rem →
      s.regs.get .r8 = BitVec.ofNat 64 acc →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
        f.ms = none ∧ f.mem = e.cpu.mem ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
        f.regs.get .rax = (if 1 < acc + countMatchingNodes m a tp ts idx rem then 1#64 else 0#64) ∧
        f.flags.df = false ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        dataBytes e false (observe s (tr.map Prod.snd)) =
          (loopRawReads m a tp ts idx rem).filter (pubFilter e) ∧
        dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
        (∀ p ∈ tr, isCall p.2 = false) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        tr.length = loopSteps m a tp ts idx rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx acc s hsum hacc_le hlive hsmem hrip hdf hrcx hrdx hrsi hr9 hr8 hrsp hcs
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := hsmem ▸ hload
    have hsz : (presetBytes a.preset).size = 88 := presetBytes_size a.preset
    have hf2e : e.fetch s = some i2e := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x2e i2e hload_s hrip rfl (by rw [hsz]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i2e s := ⟨_, rfl⟩
    have hst1 := step_test_self .r9 3 s hlive; rw [← hs1_eq] at hst1
    obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df0, hs1_zf, hs1_regs⟩ := hst1
    have hs1_rip : s1.rip = e.base + 0x31#64 := by
      rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hsmem]
    have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
    have hf31 : e.fetch s1 = some i31 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x31 i31 (hs1_mem_eq ▸ hload) hs1_rip rfl (by rw [hsz]; decide)
    cases rem with
    | zero =>
      have hzf : Cc.eval .e s1.flags = true := by
        show s1.flags.zf = true
        rw [hs1_zf, hr9]; decide
      have hcan4e : canonical (s1.rip + BitVec.ofNat 64 2 + 0x1b#64) = true := by
        have h4e : s1.rip + BitVec.ofNat 64 2 + 0x1b#64 = e.base + BitVec.ofNat 64 0x4e := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [h4e]; exact bytesLoaded_canonical_at hload 0x4e (by rw [hsz]; decide)
      obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i31 s1 := ⟨_, rfl⟩
      have hst2 := step_jcc_taken .e 0x1b#64 2 s1 hs1_live hzf hcan4e
      rw [← hs2_eq] at hst2
      obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
      have hs2_rip : s2.rip = e.base + 0x4e#64 := by
        rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
      have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
      have hf4e : e.fetch s2 = some i4e := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x4e i4e (hs2_mem_eq ▸ hload) hs2_rip rfl (by rw [hsz]; decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i4e s2 := ⟨_, rfl⟩
      have hst3 := step_xor_zero_d .rax 2 s2 hs2_live; rw [← hs3_eq] at hst3
      obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df0, hs3_rax, hs3_regs⟩ := hst3
      have hs3_rip : s3.rip = e.base + 0x50#64 := by
        rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
      have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
      have hf50 : e.fetch s3 = some i50 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x50 i50 (hs3_mem_eq ▸ hload) hs3_rip rfl (by rw [hsz]; decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i50 s3 := ⟨_, rfl⟩
      have hst4 := step_cmp_r8_one s3 hs3_live; rw [← hs4_eq] at hst4
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df0, hs4_cca, hs4_regs⟩ := hst4
      have hs4_rip : s4.rip = e.base + 0x54#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
      have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
      have hs3_r8 : s3.regs.get .r8 = BitVec.ofNat 64 acc := by
        rw [hs3_regs .r8 (by decide), hs2_regs, hs1_regs, hr8]
      have hacc_lt64 : acc < 2 ^ 64 := by
        have hbc64 := blocksCount_lt m a; omega
      have hs4_cca_eq : Cc.eval .a s4.flags = decide (1 < acc) := by
        rw [hs4_cca, hs3_r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt64]
      have hf54 : e.fetch s4 = some i54 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x54 i54 (hs4_mem_eq ▸ hload) hs4_rip rfl (by rw [hsz]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i54 s4 := ⟨_, rfl⟩
      have hs4_rax : s4.regs.get .rax = 0#64 := by rw [hs4_regs .rax, hs3_rax]
      have hst5 := step_seta_rax s4 hs4_live hs4_rax; rw [← hs5_eq] at hst5
      obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df0, hs5_rax, hs5_regs⟩ := hst5
      have hs5_rip : s5.rip = e.base + 0x57#64 := by
        rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
      have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs5_regs .rsp (by decide), hs4_regs, hs3_regs .rsp (by decide), hs2_regs, hs1_regs, hrsp]
      have hf57 : e.fetch s5 = some i57 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x57 i57 (hs5_mem_eq ▸ hload) hs5_rip rfl (by rw [hsz]; decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i57 s5 := ⟨_, rfl⟩
      have hst6 := step_ret_inst s5 hs5_live (by rw [hs5_mem_eq, hs5_rsp]; exact hretcan)
      rw [← hs6_eq] at hst6
      obtain ⟨hs6_live, hs6_mem, hs6_rip, hs6_rsp, hs6_df0, hs6_regs⟩ := hst6
      have hrun : Run e.fetch s [(s.rip, i2e), (s1.rip, i31), (s2.rip, i4e), (s3.rip, i50), (s4.rip, i54), (s5.rip, i57)] s6 :=
        run_cons hlive hf2e rfl hs1_eq <|
        run_cons hs1_live hf31 rfl hs2_eq <|
        run_cons hs2_live hf4e rfl hs3_eq <|
        run_cons hs3_live hf50 rfl hs4_eq <|
        run_cons hs4_live hf54 rfl hs5_eq <|
        run_cons hs5_live hf57 rfl hs6_eq (.nil s6)
      have hcl : closes 0 [(s.rip, i2e), (s1.rip, i31), (s2.rip, i4e), (s3.rip, i50), (s4.rip, i54), (s5.rip, i57)] = true := by
        simp [closes, isReturn, isCall]
      have hobs : observe s [i2e, i31, i4e, i50, i54, i57] =
          [(s, i2e), (s1, i31), (s2, i4e), (s3, i50), (s4, i54), (s5, i57)] := by
        simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
      have hret_filt := ret_accesses_filtered e s5 i57 rfl (by rw [hbound]; decide) hbound_lt hs5_rsp
      refine ⟨s6, _, hrun, hcl, hs6_live, by rw [hs6_mem, hs5_mem_eq], by rw [hs6_rip, hs5_mem_eq, hs5_rsp],
        by rw [hs6_rsp, hs5_rsp], ?_, by rw [hs6_df0, hs5_df], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs6_regs .rax (by decide), hs5_rax, hs4_cca_eq]
        simp [countMatchingNodes]
        cases decide (1 < acc) <;> rfl
      · intro g hg
        rw [hs6_regs g (mem_calleeSaved_ne_rsp hg), hs5_regs g (mem_calleeSaved_ne_rax hg),
            hs4_regs, hs3_regs g (mem_calleeSaved_ne_rax hg), hs2_regs, hs1_regs]
        exact hcs g hg
      · have hret_r : dataBytes e false [(s5, i57)] = [] := by
          unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact hret_filt.1
        simp only [List.map_cons, List.map_nil]
        rw [hobs, dataBytes_cons, dataBytes_nil_of_none e s i2e rfl, List.nil_append,
            dataBytes_cons, dataBytes_nil_of_none e s1 i31 rfl, List.nil_append,
            dataBytes_cons, dataBytes_nil_of_none e s2 i4e rfl, List.nil_append,
            dataBytes_cons, dataBytes_nil_of_none e s3 i50 rfl, List.nil_append,
            dataBytes_cons, dataBytes_nil_of_none e s4 i54 rfl, List.nil_append,
            hret_r]
        rfl
      · have hret_w : dataBytes e true [(s5, i57)] = [] := by
          unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact hret_filt.2
        simp only [List.map_cons, List.map_nil]
        rw [hobs, dataBytes_cons, dataBytes_write_nil_of_none e s i2e rfl, List.nil_append,
            dataBytes_cons, dataBytes_write_nil_of_none e s1 i31 rfl, List.nil_append,
            dataBytes_cons, dataBytes_write_nil_of_none e s2 i4e rfl, List.nil_append,
            dataBytes_cons, dataBytes_write_nil_of_none e s3 i50 rfl, List.nil_append,
            dataBytes_cons, dataBytes_write_nil_of_none e s4 i54 rfl, List.nil_append,
            hret_w]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro x hx
        simp only [List.map_cons, List.map_nil] at hx
        rw [hobs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrsp
        · rw [hs1_regs, hrsp]
        · rw [hs2_regs, hs1_regs, hrsp]
        · rw [hs3_regs .rsp (by decide), hs2_regs, hs1_regs, hrsp]
        · rw [hs4_regs, hs3_regs .rsp (by decide), hs2_regs, hs1_regs, hrsp]
        · exact hs5_rsp
      · simp [loopSteps]
    | succ k =>
      have hk_lt : k + 1 < 2 ^ 64 := by have := blocksCount_lt m a; omega
      have hidx_lt : idx < blocksCount m a := by omega
      have hzf : Cc.eval .e s1.flags = false := by
        show s1.flags.zf = false
        rw [hs1_zf, hr9]
        apply decide_eq_false
        intro h0
        have hnat := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, BitVec.toNat_zero] at hnat
        omega
      obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i31 s1 := ⟨_, rfl⟩
      have hst2 := step_jcc_fall .e 0x1b#64 2 s1 hs1_live hzf; rw [← hs2_eq] at hst2
      obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
      have hs2_rip : s2.rip = e.base + 0x33#64 := by
        rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
      have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
      have hf33 : e.fetch s2 = some i33 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x33 i33 (hs2_mem_eq ▸ hload) hs2_rip rfl (by rw [hsz]; decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i33 s2 := ⟨_, rfl⟩
      have hst3 := step_cmp_rm .rcx .rsi 0x48#64 4 s2 hs2_live; rw [← hs3_eq] at hst3
      obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df0, hs3_zf, hs3_regs⟩ := hst3
      have hs3_rip : s3.rip = e.base + 0x37#64 := by
        rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
      have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
      have hs2_rsi : s2.regs.get .rsi = addr (blockNodeAddr a.preset m a idx) := by
        rw [hs2_regs, hs1_regs, hrsi]
      have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 tp := by
        rw [hs2_regs, hs1_regs, hrcx]
      have hs2_rdx : s2.regs.get .rdx = BitVec.ofNat 64 ts := by
        rw [hs2_regs, hs1_regs, hrdx]
      have hsz_node : 80 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
      have hfit_prop : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) 8 :=
        fits_node_field hfit hidx_lt (by unfold BLOCK_NODE_PROPOSER_INDEX; omega)
      have hfit_slot : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) 8 :=
        fits_node_field hfit hidx_lt (by unfold BLOCK_NODE_SLOT; omega)
      have hprop_addr : s2.regs.get .rsi + 0x48#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) := by
        rw [hs2_rsi]; unfold addr BLOCK_NODE_PROPOSER_INDEX; rw [← BitVec.ofNat_add]
      have hprop_read : s2.mem.readSize .q (s2.regs.get .rsi + 0x48#64) =
          BitVec.ofNat 64 (nodeProposerIndex a.preset m a idx) := by
        rw [hprop_addr, hs2_mem_eq]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_prop
      have hzf_prop : s3.flags.zf = decide (nodeProposerIndex a.preset m a idx = tp) := by
        rw [hs3_zf, hs2_rcx, hprop_read]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro heq
          have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt htp_lt, Nat.mod_eq_of_lt (nodeProposerIndex_lt _ _ _ _)] at hn
          exact hn.symm
        · intro heq; rw [heq]
      have hf37 : e.fetch s3 = some i37 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x37 i37 (hs3_mem_eq ▸ hload) hs3_rip rfl (by rw [hsz]; decide)
      -- Common tail from 0x42
      have tail_at_42 : ∀ (acc' : Nat) (s42 : Cpu)
          (hacc'_le : acc' + k ≤ blocksCount m a)
          (h42_live : s42.ms = none)
          (h42_mem : s42.mem = e.cpu.mem)
          (h42_rip : s42.rip = e.base + 0x42#64)
          (h42_df : s42.flags.df = false)
          (h42_rcx : s42.regs.get .rcx = BitVec.ofNat 64 tp)
          (h42_rdx : s42.regs.get .rdx = BitVec.ofNat 64 ts)
          (h42_rsi : s42.regs.get .rsi = addr (blockNodeAddr a.preset m a idx))
          (h42_r9 : s42.regs.get .r9 = BitVec.ofNat 64 (k + 1))
          (h42_r8 : s42.regs.get .r8 = BitVec.ofNat 64 acc')
          (h42_rsp : s42.regs.get .rsp = e.cpu.regs.get .rsp)
          (h42_cs : ∀ g ∈ sysvCalleeSaved, s42.regs.get g = e.cpu.regs.get g),
          ∃ f trTail, Run e.fetch s42 trTail f ∧ closes 0 trTail = true ∧
            f.ms = none ∧ f.mem = e.cpu.mem ∧
            f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
            f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
            f.regs.get .rax = (if 1 < acc' + countMatchingNodes m a tp ts (idx + 1) k then 1#64 else 0#64) ∧
            f.flags.df = false ∧
            (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
            dataBytes e false (observe s42 (trTail.map Prod.snd)) =
              (loopRawReads m a tp ts (idx + 1) k).filter (pubFilter e) ∧
            dataBytes e true (observe s42 (trTail.map Prod.snd)) = [] ∧
            (∀ p ∈ trTail, isCall p.2 = false) ∧
            (∀ x ∈ observe s42 (trTail.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
            trTail.length = 3 + loopSteps m a tp ts (idx + 1) k := by
        intro acc' s42 hacc'_le h42_live h42_mem h42_rip h42_df
          h42_rcx h42_rdx h42_rsi h42_r9 h42_r8 h42_rsp h42_cs
        have hf42 : e.fetch s42 = some (i42 a.preset) := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x42 (i42 a.preset)
            (h42_mem ▸ hload) h42_rip (by rfl) (by rw [hsz]; cases a.preset <;> decide)
        obtain ⟨s49, hs49_eq⟩ : ∃ s49, s49 = X86.step (i42 a.preset) s42 := ⟨_, rfl⟩
        have hst49 := step_add_ri .rsi (BitVec.ofNat 64 (blockNodeSize a.preset)) 7 s42 h42_live
        rw [← hs49_eq] at hst49
        obtain ⟨hs49_live, hs49_mem, hs49_rip0, hs49_df0, hs49_rsi0, hs49_regs⟩ := hst49
        have hs49_rip : s49.rip = e.base + 0x49#64 := by
          rw [hs49_rip0, h42_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs49_mem_eq : s49.mem = e.cpu.mem := by rw [hs49_mem, h42_mem]
        have hs49_df : s49.flags.df = false := by rw [hs49_df0, h42_df]
        have hs49_rsi : s49.regs.get .rsi = addr (blockNodeAddr a.preset m a (idx + 1)) := by
          rw [hs49_rsi0, h42_rsi]
          unfold addr blockNodeAddr
          rw [← BitVec.ofNat_add, Nat.add_assoc, ← Nat.succ_mul]
        have hf49 : e.fetch s49 = some i49 := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x49 i49 (hs49_mem_eq ▸ hload) hs49_rip rfl (by rw [hsz]; decide)
        obtain ⟨s4c, hs4c_eq⟩ : ∃ s4c, s4c = X86.step i49 s49 := ⟨_, rfl⟩
        have hst4c := step_dec_q .r9 3 s49 hs49_live; rw [← hs4c_eq] at hst4c
        obtain ⟨hs4c_live, hs4c_mem, hs4c_rip0, hs4c_df0, hs4c_r90, hs4c_regs⟩ := hst4c
        have hs4c_rip : s4c.rip = e.base + 0x4c#64 := by
          rw [hs4c_rip0, hs49_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs4c_mem_eq : s4c.mem = e.cpu.mem := by rw [hs4c_mem, hs49_mem_eq]
        have hs4c_df : s4c.flags.df = false := by rw [hs4c_df0, hs49_df]
        have hs4c_r9 : s4c.regs.get .r9 = BitVec.ofNat 64 k := by
          rw [hs4c_r90, hs49_regs .r9 (by decide), h42_r9]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hk_lt]; omega),
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          simp
        have hf4c : e.fetch s4c = some i4c := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x4c i4c (hs4c_mem_eq ▸ hload) hs4c_rip rfl (by rw [hsz]; decide)
        have hcan2e : canonical (s4c.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe0#64) = true := by
          have h2e : s4c.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe0#64 = e.base + 0x2e#64 := by
            rw [hs4c_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
          rw [h2e]; exact bytesLoaded_canonical_at hload 0x2e (by rw [hsz]; decide)
        obtain ⟨s2e', hs2e'_eq⟩ : ∃ s2e', s2e' = X86.step i4c s4c := ⟨_, rfl⟩
        have hst2e' := step_jmp_inst 0xffffffffffffffe0#64 2 s4c hs4c_live hcan2e
        rw [← hs2e'_eq] at hst2e'
        obtain ⟨hs2e'_live, hs2e'_mem, hs2e'_rip0, hs2e'_df0, hs2e'_regs⟩ := hst2e'
        have hs2e'_rip : s2e'.rip = e.base + 0x2e#64 := by
          rw [hs2e'_rip0, hs4c_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        have hs2e'_mem_eq : s2e'.mem = e.cpu.mem := by rw [hs2e'_mem, hs4c_mem_eq]
        have hs2e'_df : s2e'.flags.df = false := by rw [hs2e'_df0, hs4c_df]
        have hs2e'_rsp : s2e'.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs2e'_regs, hs4c_regs .rsp (by decide), hs49_regs .rsp (by decide), h42_rsp]
        obtain ⟨f, trRec, hrun_rec, hcl_rec, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs,
          hf_reads, hf_writes, hf_nocall, hf_stk, hf_len⟩ :=
          ih k (Nat.lt_succ_self k) (idx + 1) acc' s2e' (by omega) hacc'_le
            hs2e'_live hs2e'_mem_eq hs2e'_rip hs2e'_df
            (by rw [hs2e'_regs, hs4c_regs .rcx (by decide), hs49_regs .rcx (by decide), h42_rcx])
            (by rw [hs2e'_regs, hs4c_regs .rdx (by decide), hs49_regs .rdx (by decide), h42_rdx])
            (by rw [hs2e'_regs, hs4c_regs .rsi (by decide), hs49_rsi])
            (by rw [hs2e'_regs, hs4c_r9])
            (by rw [hs2e'_regs, hs4c_regs .r8 (by decide), hs49_regs .r8 (by decide), h42_r8])
            hs2e'_rsp
            (fun g hg => by
              rw [hs2e'_regs, hs4c_regs g (mem_calleeSaved_ne_r9 hg), hs49_regs g (mem_calleeSaved_ne_rsi hg)]
              exact h42_cs g hg)
        have hrun_tail : Run e.fetch s42
            ((s42.rip, i42 a.preset) :: (s49.rip, i49) :: (s4c.rip, i4c) :: trRec) f :=
          run_cons h42_live hf42 rfl hs49_eq <|
          run_cons hs49_live hf49 rfl hs4c_eq <|
          run_cons hs4c_live hf4c rfl hs2e'_eq hrun_rec
        have hobs_tail : observe s42 ((i42 a.preset) :: i49 :: i4c :: trRec.map Prod.snd) =
            (s42, i42 a.preset) :: (s49, i49) :: (s4c, i4c) :: observe s2e' (trRec.map Prod.snd) := by
          simp [observe, hs49_eq, hs4c_eq, hs2e'_eq]
        have hcl_tail : closes 0 ((s42.rip, i42 a.preset) :: (s49.rip, i49) :: (s4c.rip, i4c) :: trRec) = true := by
          rw [closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl]
          exact hcl_rec
        refine ⟨f, (s42.rip, i42 a.preset) :: (s49.rip, i49) :: (s4c.rip, i4c) :: trRec,
          hrun_tail, hcl_tail, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, hobs_tail]
          rw [dataBytes_cons, dataBytes_nil_of_none e s42 (i42 a.preset) rfl, List.nil_append,
              dataBytes_cons, dataBytes_nil_of_none e s49 i49 rfl, List.nil_append,
              dataBytes_cons, dataBytes_nil_of_none e s4c i4c rfl, List.nil_append]
          exact hf_reads
        · simp only [List.map_cons, hobs_tail]
          rw [dataBytes_cons, dataBytes_write_nil_of_none e s42 (i42 a.preset) rfl, List.nil_append,
              dataBytes_cons, dataBytes_write_nil_of_none e s49 i49 rfl, List.nil_append,
              dataBytes_cons, dataBytes_write_nil_of_none e s4c i4c rfl, List.nil_append]
          exact hf_writes
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | hp'
          · rfl
          · rfl
          · rfl
          · exact hf_nocall p hp'
        · intro x hx
          simp only [List.map_cons, hobs_tail, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hx'
          · exact h42_rsp
          · rw [hs49_regs .rsp (by decide), h42_rsp]
          · rw [hs4c_regs .rsp (by decide), hs49_regs .rsp (by decide), h42_rsp]
          · exact hf_stk x hx'
        · simp only [List.length_cons, hf_len]; omega
      by_cases hprop_eq : nodeProposerIndex a.preset m a idx = tp
      · have hne37 : Cc.eval .ne s3.flags = false := by
          show (!s3.flags.zf) = false
          rw [hzf_prop, hprop_eq]; simp
        obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i37 s3 := ⟨_, rfl⟩
        have hst4 := step_jcc_fall .ne 0x9#64 2 s3 hs3_live hne37; rw [← hs4_eq] at hst4
        obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
        have hs4_rip : s4.rip = e.base + 0x39#64 := by
          rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
        have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
        have hf39 : e.fetch s4 = some i39 := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x39 i39 (hs4_mem_eq ▸ hload) hs4_rip rfl (by rw [hsz]; decide)
        obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i39 s4 := ⟨_, rfl⟩
        have hst5 := step_cmp_rm .rdx .rsi 0x40#64 4 s4 hs4_live; rw [← hs5_eq] at hst5
        obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df0, hs5_zf, hs5_regs⟩ := hst5
        have hs5_rip : s5.rip = e.base + 0x3d#64 := by
          rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
        have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
        have hs4_rsi : s4.regs.get .rsi = addr (blockNodeAddr a.preset m a idx) := by
          rw [hs4_regs, hs3_regs, hs2_rsi]
        have hs4_rdx : s4.regs.get .rdx = BitVec.ofNat 64 ts := by
          rw [hs4_regs, hs3_regs, hs2_rdx]
        have hslot_addr : s4.regs.get .rsi + 0x40#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
          rw [hs4_rsi]; unfold addr BLOCK_NODE_SLOT; rw [← BitVec.ofNat_add]
        have hslot_read : s4.mem.readSize .q (s4.regs.get .rsi + 0x40#64) =
            BitVec.ofNat 64 (nodeSlot a.preset m a idx) := by
          rw [hslot_addr, hs4_mem_eq]
          exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_slot
        have hzf_slot : s5.flags.zf = decide (nodeSlot a.preset m a idx = ts) := by
          rw [hs5_zf, hs4_rdx, hslot_read]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro heq
            have hn := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hts_lt, Nat.mod_eq_of_lt (nodeSlot_lt _ _ _ _)] at hn
            exact hn.symm
          · intro heq; rw [heq]
        have hf3d : e.fetch s5 = some i3d := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x3d i3d (hs5_mem_eq ▸ hload) hs5_rip rfl (by rw [hsz]; decide)
        by_cases hslot_eq : nodeSlot a.preset m a idx = ts
        · have hne3d : Cc.eval .ne s5.flags = false := by
            show (!s5.flags.zf) = false
            rw [hzf_slot, hslot_eq]; simp
          obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i3d s5 := ⟨_, rfl⟩
          have hst6 := step_jcc_fall .ne 0x3#64 2 s5 hs5_live hne3d; rw [← hs6_eq] at hst6
          obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df0, hs6_regs⟩ := hst6
          have hs6_rip : s6.rip = e.base + 0x3f#64 := by
            rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs6_mem_eq : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem_eq]
          have hs6_df : s6.flags.df = false := by rw [hs6_df0, hs5_df]
          have hf3f : e.fetch s6 = some i3f := by
            rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x3f i3f (hs6_mem_eq ▸ hload) hs6_rip rfl (by rw [hsz]; decide)
          obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i3f s6 := ⟨_, rfl⟩
          have hst7 := step_inc_q .r8 3 s6 hs6_live; rw [← hs7_eq] at hst7
          obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df0, hs7_r80, hs7_regs⟩ := hst7
          have hs7_rip : s7.rip = e.base + 0x42#64 := by
            rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs7_mem_eq : s7.mem = e.cpu.mem := by rw [hs7_mem, hs6_mem_eq]
          have hs7_df : s7.flags.df = false := by rw [hs7_df0, hs6_df]
          have hs7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 (acc + 1) := by
            rw [hs7_r80, hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr8,
              ← BitVec.ofNat_add]
          have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs7_regs .rsp (by decide), hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
          obtain ⟨f, trTail, hrun_tail, hcl_tail, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs,
            hf_reads, hf_writes, hf_nocall, hf_stk, hf_len⟩ :=
            tail_at_42 (acc + 1) s7 (by omega) hs7_live hs7_mem_eq hs7_rip hs7_df
              (by rw [hs7_regs .rcx (by decide), hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_rcx])
              (by rw [hs7_regs .rdx (by decide), hs6_regs, hs5_regs, hs4_rdx])
              (by rw [hs7_regs .rsi (by decide), hs6_regs, hs5_regs, hs4_rsi])
              (by rw [hs7_regs .r9 (by decide), hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr9])
              hs7_r8 hs7_rsp
              (fun g hg => by
                rw [hs7_regs g (mem_calleeSaved_ne_r8 hg), hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs]
                exact hcs g hg)
          have hrun_all : Run e.fetch s
              ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) ::
               (s4.rip, i39) :: (s5.rip, i3d) :: (s6.rip, i3f) :: trTail) f :=
            run_cons hlive hf2e rfl hs1_eq <|
            run_cons hs1_live hf31 rfl hs2_eq <|
            run_cons hs2_live hf33 rfl hs3_eq <|
            run_cons hs3_live hf37 rfl hs4_eq <|
            run_cons hs4_live hf39 rfl hs5_eq <|
            run_cons hs5_live hf3d rfl hs6_eq <|
            run_cons hs6_live hf3f rfl hs7_eq hrun_tail
          have hcl_all : closes 0 ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) ::
              (s4.rip, i39) :: (s5.rip, i3d) :: (s6.rip, i3f) :: trTail) = true := by
            rw [closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
                closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
                closes_cons_other rfl rfl]
            exact hcl_tail
          have hobs_all : observe s (i2e :: i31 :: i33 :: i37 :: i39 :: i3d :: i3f :: trTail.map Prod.snd) =
              (s, i2e) :: (s1, i31) :: (s2, i33) :: (s3, i37) ::
              (s4, i39) :: (s5, i3d) :: (s6, i3f) :: observe s7 (trTail.map Prod.snd) := by
            simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq]
          refine ⟨f, _, hrun_all, hcl_all, hf_live, hf_mem, hf_rip, hf_rsp, ?_, hf_df, hf_cs, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hf_rax, show acc + 1 + countMatchingNodes m a tp ts (idx + 1) k =
                acc + countMatchingNodes m a tp ts idx (k + 1) from by
              rw [countMatchingNodes.eq_2]
              simp only [hprop_eq, hslot_eq, and_self, ite_true]
              omega]
          · simp only [List.map_cons, hobs_all]
            rw [dataBytes_cons, dataBytes_nil_of_none e s i2e rfl, List.nil_append,
                dataBytes_cons, dataBytes_nil_of_none e s1 i31 rfl, List.nil_append,
                dataBytes_cons, dataBytes_single_read e s2 i33 _ (by rw [dataAccesses_cmp_rm, hprop_addr]),
                dataBytes_cons, dataBytes_nil_of_none e s3 i37 rfl, List.nil_append,
                dataBytes_cons, dataBytes_single_read e s4 i39 _ (by rw [dataAccesses_cmp_rm, hslot_addr]),
                dataBytes_cons, dataBytes_nil_of_none e s5 i3d rfl, List.nil_append,
                dataBytes_cons, dataBytes_nil_of_none e s6 i3f rfl, List.nil_append,
                hf_reads]
            rw [show (rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX)).filter (pubFilter e) ++
                ((rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)).filter (pubFilter e) ++
                 (loopRawReads m a tp ts (idx + 1) k).filter (pubFilter e)) =
                (loopRawReads m a tp ts idx (k + 1)).filter (pubFilter e) from by
              rw [loopRawReads.eq_2]
              simp only [hprop_eq, ite_true, List.filter_append, List.append_assoc]]
          · simp only [List.map_cons, hobs_all]
            rw [dataBytes_cons, dataBytes_write_nil_of_none e s i2e rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s1 i31 rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_read e s2 i33 _ (dataAccesses_cmp_rm _ _ _ _ _), List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s3 i37 rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_read e s4 i39 _ (dataAccesses_cmp_rm _ _ _ _ _), List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s5 i3d rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s6 i3f rfl, List.nil_append]
            exact hf_writes
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp' <;> first | rfl | exact hf_nocall p hp'
          · intro x hx
            simp only [List.map_cons, hobs_all, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx'
            · exact hrsp
            · rw [hs1_regs, hrsp]
            · rw [hs2_regs, hs1_regs, hrsp]
            · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
            · rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
            · rw [hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
            · rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
            · exact hf_stk x hx'
          · simp only [List.length_cons, hf_len]
            rw [show loopSteps m a tp ts idx (k + 1) = 10 + loopSteps m a tp ts (idx + 1) k from by
              rw [loopSteps.eq_2]; simp only [hprop_eq, hslot_eq, ite_true]]
            omega
        · -- proposer = tp, slot ≠ ts
          have hne3d : Cc.eval .ne s5.flags = true := by
            show (!s5.flags.zf) = true
            rw [hzf_slot]; simp [hslot_eq]
          have hcan42 : canonical (s5.rip + BitVec.ofNat 64 2 + 0x3#64) = true := by
            have h42 : s5.rip + BitVec.ofNat 64 2 + 0x3#64 = e.base + BitVec.ofNat 64 0x42 := by
              rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
            rw [h42]; exact bytesLoaded_canonical_at hload 0x42 (by rw [hsz]; decide)
          obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i3d s5 := ⟨_, rfl⟩
          have hst6 := step_jcc_taken .ne 0x3#64 2 s5 hs5_live hne3d hcan42
          rw [← hs6_eq] at hst6
          obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df0, hs6_regs⟩ := hst6
          have hs6_rip : s6.rip = e.base + 0x42#64 := by
            rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
          have hs6_mem_eq : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem_eq]
          have hs6_df : s6.flags.df = false := by rw [hs6_df0, hs5_df]
          have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
          obtain ⟨f, trTail, hrun_tail, hcl_tail, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs,
            hf_reads, hf_writes, hf_nocall, hf_stk, hf_len⟩ :=
            tail_at_42 acc s6 (by omega) hs6_live hs6_mem_eq hs6_rip hs6_df
              (by rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_rcx])
              (by rw [hs6_regs, hs5_regs, hs4_rdx])
              (by rw [hs6_regs, hs5_regs, hs4_rsi])
              (by rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr9])
              (by rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr8])
              hs6_rsp
              (fun g hg => by
                rw [hs6_regs, hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs]
                exact hcs g hg)
          have hrun_all : Run e.fetch s
              ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) ::
               (s4.rip, i39) :: (s5.rip, i3d) :: trTail) f :=
            run_cons hlive hf2e rfl hs1_eq <|
            run_cons hs1_live hf31 rfl hs2_eq <|
            run_cons hs2_live hf33 rfl hs3_eq <|
            run_cons hs3_live hf37 rfl hs4_eq <|
            run_cons hs4_live hf39 rfl hs5_eq <|
            run_cons hs5_live hf3d rfl hs6_eq hrun_tail
          have hcl_all : closes 0 ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) ::
              (s4.rip, i39) :: (s5.rip, i3d) :: trTail) = true := by
            rw [closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
                closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl]
            exact hcl_tail
          have hobs_all : observe s (i2e :: i31 :: i33 :: i37 :: i39 :: i3d :: trTail.map Prod.snd) =
              (s, i2e) :: (s1, i31) :: (s2, i33) :: (s3, i37) ::
              (s4, i39) :: (s5, i3d) :: observe s6 (trTail.map Prod.snd) := by
            simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
          refine ⟨f, _, hrun_all, hcl_all, hf_live, hf_mem, hf_rip, hf_rsp, ?_, hf_df, hf_cs, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hf_rax, show acc + countMatchingNodes m a tp ts (idx + 1) k =
                acc + countMatchingNodes m a tp ts idx (k + 1) from by
              rw [countMatchingNodes.eq_2]
              simp only [hprop_eq, hslot_eq, and_false, ite_false, Nat.zero_add]]
          · simp only [List.map_cons, hobs_all]
            rw [dataBytes_cons, dataBytes_nil_of_none e s i2e rfl, List.nil_append,
                dataBytes_cons, dataBytes_nil_of_none e s1 i31 rfl, List.nil_append,
                dataBytes_cons, dataBytes_single_read e s2 i33 _ (by rw [dataAccesses_cmp_rm, hprop_addr]),
                dataBytes_cons, dataBytes_nil_of_none e s3 i37 rfl, List.nil_append,
                dataBytes_cons, dataBytes_single_read e s4 i39 _ (by rw [dataAccesses_cmp_rm, hslot_addr]),
                dataBytes_cons, dataBytes_nil_of_none e s5 i3d rfl, List.nil_append,
                hf_reads]
            rw [show (rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX)).filter (pubFilter e) ++
                ((rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)).filter (pubFilter e) ++
                 (loopRawReads m a tp ts (idx + 1) k).filter (pubFilter e)) =
                (loopRawReads m a tp ts idx (k + 1)).filter (pubFilter e) from by
              rw [loopRawReads.eq_2]
              simp only [hprop_eq, ite_true, List.filter_append, List.append_assoc]]
          · simp only [List.map_cons, hobs_all]
            rw [dataBytes_cons, dataBytes_write_nil_of_none e s i2e rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s1 i31 rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_read e s2 i33 _ (dataAccesses_cmp_rm _ _ _ _ _), List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s3 i37 rfl, List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_read e s4 i39 _ (dataAccesses_cmp_rm _ _ _ _ _), List.nil_append,
                dataBytes_cons, dataBytes_write_nil_of_none e s5 i3d rfl, List.nil_append]
            exact hf_writes
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp' <;> first | rfl | exact hf_nocall p hp'
          · intro x hx
            simp only [List.map_cons, hobs_all, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx'
            · exact hrsp
            · rw [hs1_regs, hrsp]
            · rw [hs2_regs, hs1_regs, hrsp]
            · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
            · rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
            · rw [hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
            · exact hf_stk x hx'
          · simp only [List.length_cons, hf_len]
            rw [show loopSteps m a tp ts idx (k + 1) = 9 + loopSteps m a tp ts (idx + 1) k from by
              rw [loopSteps.eq_2]; simp only [hprop_eq, hslot_eq, ite_true, ite_false]]
            omega
      · -- proposer ≠ tp
        have hne37 : Cc.eval .ne s3.flags = true := by
          show (!s3.flags.zf) = true
          rw [hzf_prop]; simp [hprop_eq]
        have hcan42 : canonical (s3.rip + BitVec.ofNat 64 2 + 0x9#64) = true := by
          have h42 : s3.rip + BitVec.ofNat 64 2 + 0x9#64 = e.base + BitVec.ofNat 64 0x42 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
          rw [h42]; exact bytesLoaded_canonical_at hload 0x42 (by rw [hsz]; decide)
        obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i37 s3 := ⟨_, rfl⟩
        have hst4 := step_jcc_taken .ne 0x9#64 2 s3 hs3_live hne37 hcan42
        rw [← hs4_eq] at hst4
        obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
        have hs4_rip : s4.rip = e.base + 0x42#64 := by
          rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
        have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
        have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
        obtain ⟨f, trTail, hrun_tail, hcl_tail, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs,
          hf_reads, hf_writes, hf_nocall, hf_stk, hf_len⟩ :=
          tail_at_42 acc s4 (by omega) hs4_live hs4_mem_eq hs4_rip hs4_df
            (by rw [hs4_regs, hs3_regs, hs2_rcx])
            (by rw [hs4_regs, hs3_regs, hs2_rdx])
            (by rw [hs4_regs, hs3_regs, hs2_rsi])
            (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr9])
            (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr8])
            hs4_rsp
            (fun g hg => by
              rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs]
              exact hcs g hg)
        have hrun_all : Run e.fetch s
            ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) :: trTail) f :=
          run_cons hlive hf2e rfl hs1_eq <|
          run_cons hs1_live hf31 rfl hs2_eq <|
          run_cons hs2_live hf33 rfl hs3_eq <|
          run_cons hs3_live hf37 rfl hs4_eq hrun_tail
        have hcl_all : closes 0 ((s.rip, i2e) :: (s1.rip, i31) :: (s2.rip, i33) :: (s3.rip, i37) :: trTail) = true := by
          rw [closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
              closes_cons_other rfl rfl]
          exact hcl_tail
        have hobs_all : observe s (i2e :: i31 :: i33 :: i37 :: trTail.map Prod.snd) =
            (s, i2e) :: (s1, i31) :: (s2, i33) :: (s3, i37) :: observe s4 (trTail.map Prod.snd) := by
          simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        refine ⟨f, _, hrun_all, hcl_all, hf_live, hf_mem, hf_rip, hf_rsp, ?_, hf_df, hf_cs, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hf_rax, show acc + countMatchingNodes m a tp ts (idx + 1) k =
              acc + countMatchingNodes m a tp ts idx (k + 1) from by
            rw [countMatchingNodes.eq_2]
            simp only [hprop_eq, false_and, ite_false, Nat.zero_add]]
        · simp only [List.map_cons, hobs_all]
          rw [dataBytes_cons, dataBytes_nil_of_none e s i2e rfl, List.nil_append,
              dataBytes_cons, dataBytes_nil_of_none e s1 i31 rfl, List.nil_append,
              dataBytes_cons, dataBytes_single_read e s2 i33 _ (by rw [dataAccesses_cmp_rm, hprop_addr]),
              dataBytes_cons, dataBytes_nil_of_none e s3 i37 rfl, List.nil_append,
              hf_reads]
          rw [show (rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX)).filter (pubFilter e) ++
              (loopRawReads m a tp ts (idx + 1) k).filter (pubFilter e) =
              (loopRawReads m a tp ts idx (k + 1)).filter (pubFilter e) from by
            rw [loopRawReads.eq_2]
            simp only [hprop_eq, ite_false, List.append_nil, List.filter_append]]
        · simp only [List.map_cons, hobs_all]
          rw [dataBytes_cons, dataBytes_write_nil_of_none e s i2e rfl, List.nil_append,
              dataBytes_cons, dataBytes_write_nil_of_none e s1 i31 rfl, List.nil_append,
              dataBytes_cons, dataBytes_write_nil_of_read e s2 i33 _ (dataAccesses_cmp_rm _ _ _ _ _), List.nil_append,
              dataBytes_cons, dataBytes_write_nil_of_none e s3 i37 rfl, List.nil_append]
          exact hf_writes
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | rfl | hp' <;> first | rfl | exact hf_nocall p hp'
        · intro x hx
          simp only [List.map_cons, hobs_all, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hx'
          · exact hrsp
          · rw [hs1_regs, hrsp]
          · rw [hs2_regs, hs1_regs, hrsp]
          · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
          · exact hf_stk x hx'
        · simp only [List.length_cons, hf_len]
          rw [show loopSteps m a tp ts idx (k + 1) = 7 + loopSteps m a tp ts (idx + 1) k from by
            rw [loopSteps.eq_2]; simp only [hprop_eq, ite_false]]
          omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      (project e f tr).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f tr).writes = [] ∧
      (project e f tr).calls = [] ∧
      (project e f tr).effects = [] ∧
      (project e f tr).steps = expectedSteps m a ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f := by
  rcases hvar with ⟨v, hv, hvp, hts, hfetch, hload, hEntry, hValid⟩
  have hvb := variantBytes_eq hv hvp
  rw [hvb] at hts hfetch hload
  rw [hvp] at hfetch
  rcases hent with ⟨hst_al, hst_fit, hbo_al, hbo_le, hbase_fit, hnode_lt, _⟩
  have hsz : (presetBytes a.preset).size = 88 := presetBytes_size a.preset
  have hlive : e.cpu.ms = none := hadm.live
  have hmem : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hrip : e.cpu.rip = e.base + 0#64 := by
    rw [hadm.pc, hEntry]
  have hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsProposerEquivocation.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsProposerEquivocation.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.node := by
    simpa [argsList, IsProposerEquivocation.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, IsProposerEquivocation.argsList])
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; exact (by decide : 8 < 2 ^ 64)
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by rw [← hload]; exact hadm.loaded
  have ⟨hnode_lt56, hnode_mul64⟩ := node_idx_lt_2_56 hbase_fit hnode_lt
  have hnode_lt63 : a.node < 2 ^ 63 := by omega
  have hsz_lt63 : blockNodeSize a.preset < 2 ^ 63 := by cases a.preset <;> decide
  have hsz_node : 80 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
  have hfit_bo : Fits (a.store + STORE_BLOCKS_OFFSET) 8 := fits_bo hst_fit
  have hfit_bc : Fits (a.store + STORE_BLOCKS_COUNT) 8 := fits_bc hst_fit
  have hfit_prop : Fits (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX) 8 :=
    fits_node_field hbase_fit hnode_lt (by unfold BLOCK_NODE_PROPOSER_INDEX; omega)
  have hfit_slot : Fits (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT) 8 :=
    fits_node_field hbase_fit hnode_lt (by unfold BLOCK_NODE_SLOT; omega)
  -- Step 1: i00 at 0x00
  have hf00 : e.fetch e.cpu = some (i00 a.preset) := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x00 (i00 a.preset) hload0 hrip (by rfl) (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step (i00 a.preset) e.cpu := ⟨_, rfl⟩
  have hst1 := step_imul_r11_rsi a.preset e.cpu hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df0, hs1_r110, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 0x07#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem_eq : s1.mem = e.cpu.mem := hs1_mem
  have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
  have hs1_r11 : s1.regs.get .r11 = BitVec.ofNat 64 (a.node * blockNodeSize a.preset) := by
    rw [hs1_r110, hrsi]; exact imulPair_q_of_small a.node (blockNodeSize a.preset) hnode_lt63 hsz_lt63
  -- Step 2: i07 at 0x07
  have hf07 : e.fetch s1 = some i07 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x07 i07 (hs1_mem_eq ▸ hload0) hs1_rip rfl (by rw [hsz]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i07 s1 := ⟨_, rfl⟩
  have hst2 := step_add_rm .r11 .rdi 0x108#64 7 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df0, hs2_r110, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 0x0e#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hbo_addr1 : s1.regs.get .rdi + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    rw [hs1_rdi]; unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
  have hbo_read1 : s1.mem.readSize .q (s1.regs.get .rdi + 0x108#64) =
      BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hbo_addr1, hs1_mem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_bo
  have hs2_r11 : s2.regs.get .r11 =
      BitVec.ofNat 64 (blocksPartOffset m a + a.node * blockNodeSize a.preset) := by
    rw [hs2_r110, hs1_r11, hbo_read1, BitVec.add_comm, ← BitVec.ofNat_add]
  -- Step 3: i0e at 0x0e
  have hf0e : e.fetch s2 = some i0e := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x0e i0e (hs2_mem_eq ▸ hload0) hs2_rip rfl (by rw [hsz]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i0e s2 := ⟨_, rfl⟩
  have hst3 := step_lea_rax_rdi_r11 s2 hs2_live; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df0, hs3_rax0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 0x12#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs3_rax : s3.regs.get .rax = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs3_rax0, hs2_rdi, hs2_r11]
    unfold addr blockNodeAddr blocksBase
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  -- Step 4: i12 at 0x12
  have hf12 : e.fetch s3 = some i12 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x12 i12 (hs3_mem_eq ▸ hload0) hs3_rip rfl (by rw [hsz]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i12 s3 := ⟨_, rfl⟩
  have hst4 := step_mov_rm .rcx .rax 0x48#64 4 s3 hs3_live; rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df0, hs4_rcx0, hs4_regs⟩ := hst4
  have hs4_rip : s4.rip = e.base + 0x16#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
  have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
  have hna_prop_addr : s3.regs.get .rax + 0x48#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX) := by
    rw [hs3_rax]; unfold addr BLOCK_NODE_PROPOSER_INDEX; rw [← BitVec.ofNat_add]
  have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (nodeProposerIndex a.preset m a a.node) := by
    rw [hs4_rcx0, hna_prop_addr, hs3_mem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_prop
  -- Step 5: i16 at 0x16
  have hf16 : e.fetch s4 = some i16 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x16 i16 (hs4_mem_eq ▸ hload0) hs4_rip rfl (by rw [hsz]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i16 s4 := ⟨_, rfl⟩
  have hst5 := step_mov_rm .rdx .rax 0x40#64 4 s4 hs4_live; rw [← hs5_eq] at hst5
  obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df0, hs5_rdx0, hs5_regs⟩ := hst5
  have hs5_rip : s5.rip = e.base + 0x1a#64 := by
    rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
  have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
  have hs4_rax : s4.regs.get .rax = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs4_regs .rax (by decide), hs3_rax]
  have hna_slot_addr : s4.regs.get .rax + 0x40#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT) := by
    rw [hs4_rax]; unfold addr BLOCK_NODE_SLOT; rw [← BitVec.ofNat_add]
  have hs5_rdx : s5.regs.get .rdx = BitVec.ofNat 64 (nodeSlot a.preset m a a.node) := by
    rw [hs5_rdx0, hna_slot_addr, hs4_mem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_slot
  -- Step 6: i1a at 0x1a
  have hf1a : e.fetch s5 = some i1a := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x1a i1a (hs5_mem_eq ▸ hload0) hs5_rip rfl (by rw [hsz]; decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i1a s5 := ⟨_, rfl⟩
  have hst6 := step_mov_rm .r9 .rdi 0x110#64 7 s5 hs5_live; rw [← hs6_eq] at hst6
  obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df0, hs6_r90, hs6_regs⟩ := hst6
  have hs6_rip : s6.rip = e.base + 0x21#64 := by
    rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem_eq : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem_eq]
  have hs6_df : s6.flags.df = false := by rw [hs6_df0, hs5_df]
  have hs5_rdi : s5.regs.get .rdi = addr a.store := by
    rw [hs5_regs .rdi (by decide), hs4_regs .rdi (by decide), hs3_regs .rdi (by decide), hs2_rdi]
  have hbc_addr : s5.regs.get .rdi + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
    rw [hs5_rdi]; unfold addr STORE_BLOCKS_COUNT; rw [← BitVec.ofNat_add]
  have hs6_r9 : s6.regs.get .r9 = BitVec.ofNat 64 (blocksCount m a) := by
    rw [hs6_r90, hbc_addr, hs5_mem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_bc
  -- Step 7: i21 at 0x21
  have hf21 : e.fetch s6 = some i21 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x21 i21 (hs6_mem_eq ▸ hload0) hs6_rip rfl (by rw [hsz]; decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i21 s6 := ⟨_, rfl⟩
  have hst7 := step_mov_rm .rsi .rdi 0x108#64 7 s6 hs6_live; rw [← hs7_eq] at hst7
  obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df0, hs7_rsi0, hs7_regs⟩ := hst7
  have hs7_rip : s7.rip = e.base + 0x28#64 := by
    rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_mem_eq : s7.mem = e.cpu.mem := by rw [hs7_mem, hs6_mem_eq]
  have hs7_df : s7.flags.df = false := by rw [hs7_df0, hs6_df]
  have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs .rdi (by decide), hs5_rdi]
  have hbo_addr2 : s6.regs.get .rdi + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    rw [hs6_rdi]; unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
  have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hs7_rsi0, hbo_addr2, hs6_mem_eq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hfit_bo
  -- Step 8: i28 at 0x28
  have hf28 : e.fetch s7 = some i28 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x28 i28 (hs7_mem_eq ▸ hload0) hs7_rip rfl (by rw [hsz]; decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i28 s7 := ⟨_, rfl⟩
  have hst8 := step_add_rr .rsi .rdi 3 s7 hs7_live; rw [← hs8_eq] at hst8
  obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df0, hs8_rsi0, hs8_regs⟩ := hst8
  have hs8_rip : s8.rip = e.base + 0x2b#64 := by
    rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_mem_eq : s8.mem = e.cpu.mem := by rw [hs8_mem, hs7_mem_eq]
  have hs8_df : s8.flags.df = false := by rw [hs8_df0, hs7_df]
  have hs7_rdi : s7.regs.get .rdi = addr a.store := by rw [hs7_regs .rdi (by decide), hs6_rdi]
  have hs8_rsi : s8.regs.get .rsi = addr (blockNodeAddr a.preset m a 0) := by
    rw [hs8_rsi0, hs7_rsi, hs7_rdi]
    unfold addr blockNodeAddr blocksBase
    rw [← BitVec.ofNat_add, Nat.add_comm a.store _, Nat.zero_mul, Nat.add_zero]
  -- Step 9: i2b at 0x2b
  have hf2b : e.fetch s8 = some i2b := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0x2b i2b (hs8_mem_eq ▸ hload0) hs8_rip rfl (by rw [hsz]; decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i2b s8 := ⟨_, rfl⟩
  have hst9 := step_xor_zero_d .r8 3 s8 hs8_live; rw [← hs9_eq] at hst9
  obtain ⟨hs9_live, hs9_mem, hs9_rip0, hs9_df0, hs9_r80, hs9_regs⟩ := hst9
  have hs9_rip : s9.rip = e.base + 0x2e#64 := by
    rw [hs9_rip0, hs8_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_mem_eq : s9.mem = e.cpu.mem := by rw [hs9_mem, hs8_mem_eq]
  have hs9_df : s9.flags.df = false := by rw [hs9_df0, hs8_df]
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs9_regs .rsp (by decide), hs8_regs .rsp (by decide), hs7_regs .rsp (by decide),
        hs6_regs .rsp (by decide), hs5_regs .rsp (by decide), hs4_regs .rsp (by decide),
        hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]
  have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs9_regs g (mem_calleeSaved_ne_r8 hg), hs8_regs g (mem_calleeSaved_ne_rsi hg),
        hs7_regs g (mem_calleeSaved_ne_rsi hg), hs6_regs g (mem_calleeSaved_ne_r9 hg),
        hs5_regs g (mem_calleeSaved_ne_rdx hg), hs4_regs g (mem_calleeSaved_ne_rcx hg),
        hs3_regs g (mem_calleeSaved_ne_rax hg), hs2_regs g (mem_calleeSaved_ne_r11 hg),
        hs1_regs g (mem_calleeSaved_ne_r11 hg)]
  -- Loop from s9 at 0x2e
  obtain ⟨f, trLoop, hrun_loop, hcl_loop, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs,
    hf_reads, hf_writes, hf_nocall, hf_stk, hf_len⟩ :=
    eval_loop e m a hload0 hfetch hmem hbase_fit hretcan hbound hbound_lt
      (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node)
      (nodeProposerIndex_lt _ _ _ _) (nodeSlot_lt _ _ _ _)
      (blocksCount m a) 0 0 s9 (Nat.zero_add _) (Nat.le_of_eq (Nat.zero_add _))
      hs9_live hs9_mem_eq hs9_rip hs9_df
      (by rw [hs9_regs .rcx (by decide), hs8_regs .rcx (by decide), hs7_regs .rcx (by decide),
          hs6_regs .rcx (by decide), hs5_regs .rcx (by decide), hs4_rcx])
      (by rw [hs9_regs .rdx (by decide), hs8_regs .rdx (by decide), hs7_regs .rdx (by decide),
          hs6_regs .rdx (by decide), hs5_rdx])
      (by rw [hs9_regs .rsi (by decide), hs8_rsi])
      (by rw [hs9_regs .r9 (by decide), hs8_regs .r9 (by decide), hs7_regs .r9 (by decide), hs6_r9])
      hs9_r80
      hs9_rsp hs9_cs
  let trAll : List (Val × Instr) :=
    (e.cpu.rip, i00 a.preset) :: (s1.rip, i07) :: (s2.rip, i0e) :: (s3.rip, i12) ::
    (s4.rip, i16) :: (s5.rip, i1a) :: (s6.rip, i21) :: (s7.rip, i28) ::
    (s8.rip, i2b) :: trLoop
  have hrun_all : Run e.fetch e.cpu trAll f :=
    run_cons hlive hf00 rfl hs1_eq <|
    run_cons hs1_live hf07 rfl hs2_eq <|
    run_cons hs2_live hf0e rfl hs3_eq <|
    run_cons hs3_live hf12 rfl hs4_eq <|
    run_cons hs4_live hf16 rfl hs5_eq <|
    run_cons hs5_live hf1a rfl hs6_eq <|
    run_cons hs6_live hf21 rfl hs7_eq <|
    run_cons hs7_live hf28 rfl hs8_eq <|
    run_cons hs8_live hf2b rfl hs9_eq hrun_loop
  have hcl_all : closes 0 trAll = true := by
    rw [closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
        closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl,
        closes_cons_other rfl rfl, closes_cons_other rfl rfl, closes_cons_other rfl rfl]
    exact hcl_loop
  have hobs_all : observe e.cpu (trAll.map Prod.snd) =
      (e.cpu, i00 a.preset) :: (s1, i07) :: (s2, i0e) :: (s3, i12) ::
      (s4, i16) :: (s5, i1a) :: (s6, i21) :: (s7, i28) :: (s8, i2b) ::
      observe s9 (trLoop.map Prod.snd) := by
    simp [trAll, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq, hs9_eq]
  have hreads_all : (project e f trAll).reads = (expectedRawReads m a).filter (pubFilter e) := by
    dsimp only [project]
    rw [hobs_all]
    rw [dataBytes_cons, dataBytes_nil_of_none e e.cpu (i00 a.preset) rfl, List.nil_append,
        dataBytes_cons, dataBytes_single_read e s1 i07 _ (by rw [dataAccesses_add_rm, hbo_addr1]),
        dataBytes_cons, dataBytes_nil_of_none e s2 i0e rfl, List.nil_append,
        dataBytes_cons, dataBytes_single_read e s3 i12 _ (by rw [dataAccesses_mov_rm, hna_prop_addr]),
        dataBytes_cons, dataBytes_single_read e s4 i16 _ (by rw [dataAccesses_mov_rm, hna_slot_addr]),
        dataBytes_cons, dataBytes_single_read e s5 i1a _ (by rw [dataAccesses_mov_rm, hbc_addr]),
        dataBytes_cons, dataBytes_single_read e s6 i21 _ (by rw [dataAccesses_mov_rm, hbo_addr2]),
        dataBytes_cons, dataBytes_nil_of_none e s7 i28 rfl, List.nil_append,
        dataBytes_cons, dataBytes_nil_of_none e s8 i2b rfl, List.nil_append,
        hf_reads]
    unfold expectedRawReads
    simp only [List.filter_append, List.append_assoc]
  have hwrites_all : (project e f trAll).writes = [] := by
    dsimp only [project]
    rw [hobs_all]
    rw [dataBytes_cons, dataBytes_write_nil_of_none e e.cpu (i00 a.preset) rfl, List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_read e s1 i07 _ (dataAccesses_add_rm _ _ _ _ _), List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_none e s2 i0e rfl, List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_read e s3 i12 _ (dataAccesses_mov_rm _ _ _ _ _), List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_read e s4 i16 _ (dataAccesses_mov_rm _ _ _ _ _), List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_read e s5 i1a _ (dataAccesses_mov_rm _ _ _ _ _), List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_read e s6 i21 _ (dataAccesses_mov_rm _ _ _ _ _), List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_none e s7 i28 rfl, List.nil_append,
        dataBytes_cons, dataBytes_write_nil_of_none e s8 i2b rfl, List.nil_append]
    exact hf_writes
  have hcalls_all : (project e f trAll).calls = [] := by
    dsimp only [project]
    rw [hobs_all]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx'
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · obtain ⟨pc, ins, hmem_tr, hxsnd⟩ : ∃ pc ins, (pc, ins) ∈ trLoop ∧ x.2 = ins := by
        have hmem_map : x.2 ∈ trLoop.map Prod.snd := observe_mem_snd hx'
        obtain ⟨⟨pc, ins⟩, hm, heq⟩ := List.mem_map.mp hmem_map
        exact ⟨pc, ins, hm, heq.symm⟩
      rw [hxsnd]; exact hf_nocall (pc, ins) hmem_tr
  have hstack_all : (project e f trAll).stack = 8 := by
    dsimp only [project]
    rw [hobs_all]
    apply stackUse_eq_of_const
    · have h8 : ∀ v : Val, (v + 8 - v).toNat = 8 := fun v => by
        rw [BitVec.add_comm v 8, BitVec.add_sub_cancel]; decide
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx'
      · exact h8 _
      · rw [hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs4_regs .rsp (by decide), hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs5_regs .rsp (by decide), hs4_regs .rsp (by decide), hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs6_regs .rsp (by decide), hs5_regs .rsp (by decide), hs4_regs .rsp (by decide), hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs7_regs .rsp (by decide), hs6_regs .rsp (by decide), hs5_regs .rsp (by decide), hs4_regs .rsp (by decide), hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hs8_regs .rsp (by decide), hs7_regs .rsp (by decide), hs6_regs .rsp (by decide), hs5_regs .rsp (by decide), hs4_regs .rsp (by decide), hs3_regs .rsp (by decide), hs2_regs .rsp (by decide), hs1_regs .rsp (by decide)]; exact h8 _
      · rw [hf_stk x hx']; exact h8 _
    · intro he
      rw [he] at hobs_all
      cases hobs_all
  have hsteps_all : (project e f trAll).steps = expectedSteps m a := by
    dsimp only [project, trAll]
    simp only [List.length_cons, hf_len, expectedSteps]; omega
  refine ⟨f, trAll, hrun_all, hcl_all, hreads_all, hwrites_all, hcalls_all, rfl, hsteps_all, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun p => by change f.mem.read p = m p; rw [hf_mem]; exact hadm.memory p, ?_⟩
      dsimp only [project]
      rw [hf_rax, Nat.zero_add]
      unfold expectedBool
      by_cases h1 : 1 < countMatchingNodes m a (nodeProposerIndex a.preset m a a.node)
          (nodeSlot a.preset m a a.node) 0 (blocksCount m a)
      · simp [h1]
      · simp [h1]
    · intro p hp; rw [hwrites_all] at hp; cases hp
    · intro p hp
      rw [hreads_all] at hp
      have hmem_raw : p ∈ expectedRawReads m a := (List.mem_filter.mp hp).1
      unfold expectedRawReads at hmem_raw
      simp only [List.mem_append] at hmem_raw
      have hwithin_raw : ∀ (off : Nat) (x : Lantern.Reference.Address),
          x ∈ rawAddrs off → Fits off 8 → Within off 8 x := fun off x hx hfo => by
        unfold rawAddrs DataAccess.addresses at hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact within_of_add hfo hj
      rcases hmem_raw with ((((h_bo | h_np) | h_ns) | h_bc) | h_bo2) | h_lp
      · have hin := hwithin_raw _ p h_bo hfit_bo
        exact Or.inl (Or.inl (by
          unfold Within at hin ⊢
          unfold STORE_BLOCKS_OFFSET at hin
          unfold STORE_FIXED CONFIG_SIZE; omega))
      · have hin := hwithin_raw _ p h_np hfit_prop
        exact Or.inl (Or.inr (by
          unfold Within at hin ⊢
          unfold blockNodeAddr BLOCK_NODE_PROPOSER_INDEX at hin
          have hmul : a.node * blockNodeSize a.preset + blockNodeSize a.preset ≤
              blocksCount m a * blockNodeSize a.preset := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hnode_lt
          omega))
      · have hin := hwithin_raw _ p h_ns hfit_slot
        exact Or.inl (Or.inr (by
          unfold Within at hin ⊢
          unfold blockNodeAddr BLOCK_NODE_SLOT at hin
          have hmul : a.node * blockNodeSize a.preset + blockNodeSize a.preset ≤
              blocksCount m a * blockNodeSize a.preset := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hnode_lt
          omega))
      · have hin := hwithin_raw _ p h_bc hfit_bc
        exact Or.inl (Or.inl (by
          unfold Within at hin ⊢
          unfold STORE_BLOCKS_COUNT at hin
          unfold STORE_FIXED CONFIG_SIZE; omega))
      · have hin := hwithin_raw _ p h_bo2 hfit_bo
        exact Or.inl (Or.inl (by
          unfold Within at hin ⊢
          unfold STORE_BLOCKS_OFFSET at hin
          unfold STORE_FIXED CONFIG_SIZE; omega))
      · have hmem_in : ∀ rem idx, idx + rem ≤ blocksCount m a →
            p ∈ loopRawReads m a (nodeProposerIndex a.preset m a a.node)
              (nodeSlot a.preset m a a.node) idx rem →
            Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p := by
          intro rem
          induction rem with
          | zero => intro _ _ hm; simp [loopRawReads] at hm
          | succ rem' ih_r =>
            intro idx hle hm
            unfold loopRawReads at hm
            simp only [List.mem_append] at hm
            have hidx_lt : idx < blocksCount m a := by omega
            have hmul : idx * blockNodeSize a.preset + blockNodeSize a.preset ≤
                blocksCount m a * blockNodeSize a.preset := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hidx_lt
            rcases hm with (hm1 | hm2) | hm3
            · have hin := hwithin_raw _ p hm1
                (fits_node_field hbase_fit hidx_lt (by unfold BLOCK_NODE_PROPOSER_INDEX; omega))
              unfold Within at hin ⊢
              unfold blockNodeAddr BLOCK_NODE_PROPOSER_INDEX at hin; omega
            · split at hm2
              · have hin := hwithin_raw _ p hm2
                  (fits_node_field hbase_fit hidx_lt (by unfold BLOCK_NODE_SLOT; omega))
                unfold Within at hin ⊢
                unfold blockNodeAddr BLOCK_NODE_SLOT at hin; omega
              · cases hm2
            · exact ih_r (idx + 1) (by omega) hm3
        exact Or.inl (Or.inr (hmem_in (blocksCount m a) 0 (Nat.le_of_eq (Nat.zero_add _)) h_lp))
    · intro p _ _ _
      change f.mem.read p = m p
      rw [hf_mem]; exact hadm.memory p
    · intro _ p hp; cases hp
    · intro _; rfl
    · intro c hc; rw [hcalls_all] at hc; cases hc
    · rw [hstack_all]; exact Nat.le_refl _
    · rw [hsteps_all]; exact expectedSteps_le m a
    · rfl
  · exact ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvar⟩
  obtain ⟨f, tr, hrun, hcl, _, _, _, _, _, hguar, hret⟩ :=
    eval_fn e m a hent hvar hadm hbound
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem eval_proj (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      (project e f trace).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f trace).writes = [] ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = expectedSteps m a := by
  obtain ⟨f, tr, hrun, hcl, hr, hw, hc, he, hs, _, _⟩ := eval_fn e m a hent hvar hadm hbound
  exact ⟨f, tr, hrun, hcl, hr, hw, hc, he, hs⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1, hb1⟩, hvar1⟩ ⟨⟨_, hadm2, hb2⟩, hvar2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨tr₁', hr₁', hc₁', hproj₁⟩
  rcases hex2 with ⟨tr₂', hr₂', hc₂', hproj₂⟩
  obtain ⟨f₁', tr₁, hrun₁, hcl₁, hr₁, hw₁, hc₁, he₁, hs₁⟩ :=
    eval_proj e₁ m₁ a hent1 hvar1 hadm1 hb1
  have hcu1 := closes_unique hrun₁ hcl₁ hr₁' hc₁'
  obtain ⟨f₂', tr₂, hrun₂, hcl₂, hr₂, hw₂, hc₂, he₂, hs₂⟩ :=
    eval_proj e₂ m₂ a hent2 hvar2 hadm2 hb2
  have hcu2 := closes_unique hrun₂ hcl₂ hr₂' hc₂'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp id
  obtain ⟨hbo, hbc⟩ := readable_congr_params hent1 hagree
  obtain ⟨hna, htp, hts⟩ := nodeFields_congr hent1 hagree hbo hent1.2.2.2.2.2.1
  obtain ⟨hlr, hls⟩ := loop_congr m₁ m₂ a hent1 hagree hbo
    (nodeProposerIndex a.preset m₁ a a.node) (nodeSlot a.preset m₁ a a.node)
    (blocksCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))
  have hpf := pubFilter_eq hpub
  change Env at e₁ e₂
  rw [hproj₁, hproj₂, ← hcu1.1, ← hcu1.2, ← hcu2.1, ← hcu2.2]
  refine ⟨?_, hw₁.trans hw₂.symm, hc₁.trans hc₂.symm, he₁.trans he₂.symm, ?_⟩
  · rw [hr₁, hr₂, hpf]
    unfold expectedRawReads
    dsimp only
    rw [hlr, hna, htp, hts, hbc]
  · rw [hs₁, hs₂]
    unfold expectedSteps
    rw [hls, htp, hts, hbc]

/-! ### Non-Vacuity Witness -/

private abbrev nvBase : Val := 0x10000#64
private abbrev nvRsp : Val := 0x20008#64
private abbrev nvStore : Nat := 0x100000
private abbrev nvArgs : Args := ⟨.mainnet, nvStore, 0⟩

private def nvMem0 : Mem := mkCodeMem nvBase bytes0
private def nvMem1 : Mem := nvMem0.writeSize .q (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)
private def nvMem : Mem := nvMem1.writeSize .q (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64

private theorem nvMem0_read_outside (p : Val) (h : ¬(p - nvBase).toNat < 88) :
    nvMem0.read p = 0#8 := by
  simp only [nvMem0, Mem.read, mkCodeMem]
  have hnone : ∀ k : Fin bytes0.size, (nvBase + BitVec.ofNat 64 k.val == p) = false := by
    intro k
    apply beq_false_of_ne
    intro heq
    apply h
    rw [← heq]
    have hk := k.isLt
    have hsz : bytes0.size = 88 := by decide
    bv_omega
  rw [List.find?_eq_none.mpr (by intro x hx; rw [List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx; simp [hnone k])]; rfl

private theorem nvBo : blocksPartOffset nvMem.read nvArgs = STORE_FIXED := by
  unfold blocksPartOffset u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT; bv_omega
    exact writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
      (by unfold STORE_BLOCKS_COUNT; decide) _ h2
  rw [readLE_congr nvMem.read nvMem1.read (nvStore + STORE_BLOCKS_OFFSET) 8 hcongr]
  have hle := readLE_write8 nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET; decide)
  change readLE (nvMem0.writeN (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED) 8).read
    (nvStore + STORE_BLOCKS_OFFSET) 8 = STORE_FIXED
  rw [hle]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount nvMem.read nvArgs = 1 := by
  unfold blocksCount u64At
  have hle := readLE_write8 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT; decide)
  change readLE (nvMem1.writeN (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64 8).read
    (nvStore + STORE_BLOCKS_COUNT) 8 = 1
  rw [hle]; decide

private theorem nvLoad : bytesLoaded bytes0 nvBase nvMem := by
  have h0 := mkCodeMem_bytesLoaded nvBase bytes0 (by decide) (by decide)
  have hdisj : ∀ (b : Nat) (v : Val), 0x100000 ≤ b → b + 8 ≤ 2 ^ 64 →
      ∀ (mem : Mem), bytesLoaded bytes0 nvBase mem →
        bytesLoaded bytes0 nvBase (mem.writeN (addr b) v 8) := by
    intro b v hb hfit mem hld
    refine ⟨hld.1, fun k => ⟨(hld.2 k).1, ?_⟩⟩
    have hnot : ¬Within b 8 (nvBase + BitVec.ofNat 64 k.val) := by
      intro hw
      have hk := k.isLt
      have : bytes0.size = 88 := by decide
      unfold Within at hw; bv_omega
    exact (writeN_read_outside_within mem v 8 b hfit _ hnot).trans (hld.2 k).2
  have h1 := hdisj (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold STORE_BLOCKS_OFFSET; decide) (by unfold STORE_BLOCKS_OFFSET; decide) nvMem0 h0
  exact hdisj (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold STORE_BLOCKS_COUNT; decide) (by unfold STORE_BLOCKS_COUNT; decide) nvMem1 h1

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let regs : Regs :=
    (({} : Regs).set .rsp nvRsp).set .rdi (addr nvArgs.store) |>.set .rsi (addr nvArgs.node)
  let cpu : Cpu := { regs := regs, rip := nvBase, flags := {}, mem := nvMem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - nvBase).toNat < bytes0.size }
  let e : Env :=
    { base := nvBase
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) nvBase
      loaded := bytesLoaded bytes0 nvBase
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .mainnet, some .fulu, 0⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hretcan : canonical (nvMem.readSize .q nvRsp) = true := by
    have hcongr : ∀ j < 8, nvMem.read (addr (0x20008 + j)) = 0#8 := by
      intro j hj
      have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_COUNT; bv_omega
      have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_OFFSET; bv_omega
      have heq2 : nvMem.read (addr (0x20008 + j)) = nvMem1.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
          (by unfold STORE_BLOCKS_COUNT; decide) _ h2
      have heq1 : nvMem1.read (addr (0x20008 + j)) = nvMem0.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem0 (BitVec.ofNat 64 STORE_FIXED) 8 (nvStore + STORE_BLOCKS_OFFSET)
          (by unfold STORE_BLOCKS_OFFSET; decide) _ h1
      rw [heq2, heq1]
      exact nvMem0_read_outside _ (by unfold nvBase; bv_omega)
    have hr0 := readSize_q_u64At nvMem nvMem.read 0x20008 (fun _ => rfl) (by unfold Fits; decide)
    have hz : u64At nvMem.read 0x20008 = 0 := by
      have h0' : u64At (fun _ => 0#8) 0x20008 = 0 := by decide
      rw [← h0']; exact u64At_congr rfl hcongr
    have hread : nvMem.readSize .q nvRsp = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      change (nvMem.readSize .q (addr 0x20008)).toNat = 0
      rw [hr0, hz]
    rw [hread]; decide
  refine ⟨e, nvMem.read, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      fun i j hi hj _ => by rw [nvBc] at hi hj; omega⟩
  · refine
      { valid := trivial
        loaded := nvLoad
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, IsProposerEquivocation.argsList] at hx
          rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, regs, argsList, IsProposerEquivocation.argsList, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; decide
        stackFits := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; change 8 ≤ nvRsp.toNat + 8 ∧ nvRsp.toNat + 8 ≤ 2 ^ 64; decide
        returnCanonical := hretcan
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, nvRsp] using hp
          have hp_nat : 0x20008 ≤ p.toNat ∧ p.toNat < 0x20010 := by bv_omega
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 88
            bv_omega
          · intro hread
            rcases hread with h1 | h2
            · change Within nvStore STORE_FIXED p at h1
              unfold Within nvStore STORE_FIXED CONFIG_SIZE at h1; omega
            · change Within (blocksBase nvMem.read nvArgs) (blocksCount nvMem.read nvArgs * blockNodeSize .mainnet) p at h2
              unfold blocksBase at h2; rw [nvBo, nvBc] at h2
              unfold Within nvArgs nvStore STORE_FIXED CONFIG_SIZE at h2; dsimp only [blockNodeSize] at h2; omega
          · intro hf; cases hf
        dataApart := fun _ hw => False.elim hw
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => False.elim hw }

end Lantern.X86_64.lantern_is_proposer_equivocation
