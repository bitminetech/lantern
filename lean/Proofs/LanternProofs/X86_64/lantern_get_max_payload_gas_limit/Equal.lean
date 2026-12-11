import LanternReference.GetMaxPayloadGasLimit
import LanternModels.X86_64.lantern_get_max_payload_gas_limitImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`, `return_limit`) for `lantern_get_max_payload_gas_limit` (`fork` object, 118 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_max_payload_gas_limit

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_max_payload_gas_limit
open Lantern.Reference
open Lantern.Reference.GetMaxPayloadGasLimit
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetMaxPayloadGasLimit.spec
abbrev argsList := Lantern.Reference.GetMaxPayloadGasLimit.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * a.node + 24

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = 118 := by
  cases p <;> decide

private abbrev i00 (p : Preset) : Instr :=
  ⟨.imulr .q .r11 (.reg .rsi) (some (BitVec.ofNat 64 (blockNodeSize p))), 7⟩
private abbrev i07 : Instr := ⟨.bin .add .q (.reg .r11) (.mem { base := some .rdi, disp := 0x108#64 }), 7⟩
private abbrev i0e : Instr := ⟨.lea .q .rcx { base := some .rdi, index := some .r11, scale := .s1 }, 4⟩
private abbrev i12 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rcx, disp := 0x118#64 }), 7⟩
private abbrev i19 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rcx, disp := 0x50#64 }), 4⟩
private abbrev i1d : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm 0xffffffffffffffff#64), 4⟩
private abbrev i21 : Instr := ⟨.jcc .e 0x44#64, 2⟩
private abbrev i23 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rcx, disp := 0x100#64 }), 7⟩
private abbrev i2a (p : Preset) : Instr :=
  ⟨.imulr .q .r11 (.reg .rsi) (some (BitVec.ofNat 64 (blockNodeSize p))), 7⟩
private abbrev i31 : Instr := ⟨.bin .add .q (.reg .r11) (.mem { base := some .rdi, disp := 0x108#64 }), 7⟩
private abbrev i38 : Instr := ⟨.lea .q .rcx { base := some .rdi, index := some .r11, scale := .s1 }, 4⟩
private abbrev i3c : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 1#64), 4⟩
private abbrev i40 : Instr := ⟨.jcc .ne 0xffffffffffffffd7#64, 2⟩
private abbrev i42 : Instr := ⟨.bin .cmp .q (.mem { base := some .rcx, disp := 0x110#64 }) (.imm 0#64), 8⟩
private abbrev i4a : Instr := ⟨.jcc .e 0x1e#64, 2⟩
private abbrev i4c : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rcx, disp := 0x118#64 }), 7⟩
private abbrev i53 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private abbrev i56 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 10#8), 4⟩
private abbrev i5a : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1#64), 4⟩
private abbrev i5e : Instr := ⟨.bin .adc .q (.reg .r8) (.imm 0#64), 4⟩
private abbrev i62 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .r8), 3⟩
private abbrev i65 : Instr := ⟨.jcc .b 0x9#64, 2⟩
private abbrev i67 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i69 : Instr := ⟨.ret, 1⟩
private abbrev i6a : Instr := ⟨.mov .d (.reg .rax) (.imm 0x2b#64), 5⟩
private abbrev i6f : Instr := ⟨.ret, 1⟩
private abbrev i70 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev i75 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some (i00 p)
  | 0x07 => some i07
  | 0x0e => some i0e
  | 0x12 => some i12
  | 0x19 => some i19
  | 0x1d => some i1d
  | 0x21 => some i21
  | 0x23 => some i23
  | 0x2a => some (i2a p)
  | 0x31 => some i31
  | 0x38 => some i38
  | 0x3c => some i3c
  | 0x40 => some i40
  | 0x42 => some i42
  | 0x4a => some i4a
  | 0x4c => some i4c
  | 0x53 => some i53
  | 0x56 => some i56
  | 0x5a => some i5a
  | 0x5e => some i5e
  | 0x62 => some i62
  | 0x65 => some i65
  | 0x67 => some i67
  | 0x69 => some i69
  | 0x6a => some i6a
  | 0x6f => some i6f
  | 0x70 => some i70
  | 0x75 => some i75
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

private theorem observe_step {s s1 : Cpu} {i : Instr} {rest : List Instr}
    (hs1 : s1 = X86.step i s) :
    observe s (i :: rest) = (s, i) :: observe s1 rest := by
  subst hs1; rfl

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

private theorem step_imul_r11_rsi (p : Preset) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step (i00 p) s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r11 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 (blockNodeSize p))).1 ∧
    (∀ g, g ≠ .r11 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r11 (.reg .rsi) (some (BitVec.ofNat 64 (blockNodeSize p)))
    (len := 7) hlive (by decide) rfl
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_rm (dst base : GPR) (disp : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s) :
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
  rw [hs', heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Cpu.setReg, Cpu.setRip_regs, Regs.get_set_same]
  · intro g hg; simp [Cpu.setReg, Cpu.setRip_regs, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_lea_rcx_rdi_r11 (s s' : Cpu) (hlive : s.ms = none) (hs' : s' = X86.step i0e s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.regs.get .rdi + s.regs.get .r11 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q .rcx { base := some .rdi, index := some .r11, scale := .s1 } (len := 4) hlive rfl
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.offset, Scale.toVal, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rr (dst src : GPR) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q dst src (len := len) hlive
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_d_imm (dst : GPR) (v : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst v (len := len) hlive
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_xor_d_self (r : GPR) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (len := len) hlive
  rw [hs', h]
  have hxor : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    have hx : s.getReg .d r ^^^ s.getReg .d r = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
    rw [hx]; simp [Value.trunc]
  have hwv : ∀ old : Val, Value.writeView .d old 0#64 = 0#64 := fun old => by
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hxor, hwv]; exact Regs.get_set_same _ _ _
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_cmp_ri (r : GPR) (imm : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .cmp .q (.reg r) (.imm imm), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = imm) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_reg_imm .q r imm (len := len) hlive
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
  by_cases heq : s.regs.get r = imm
  · rw [heq, BitVec.sub_self]; simp
  · have hnz : s.regs.get r - imm ≠ 0#64 := fun hs => heq (by bv_omega)
    simp [hnz, heq]

private theorem step_cmp_mi (base : GPR) (disp imm : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.imm imm), len⟩ s) :
    let lhs := s.mem.readSize .q (s.regs.get base + disp)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (lhs = imm) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_mem_imm .q { base := some base, disp := disp } imm (len := len) hlive rfl
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  have hea : ({ base := some base, disp := disp : Ea }).addr s (s.rip + BitVec.ofNat 64 len) =
      s.regs.get base + disp := by
    simp [Ea.addr, Ea.offset]
  rw [hea]
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q]
  by_cases heq : s.mem.readSize .q (s.regs.get base + disp) = imm
  · rw [heq, BitVec.sub_self]; simp
  · have hnz : s.mem.readSize .q (s.regs.get base + disp) - imm ≠ 0#64 := fun hs => heq (by bv_omega)
    simp [hnz, heq]

private theorem step_shr_q_10 (r : GPR) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.shift .shr .q (.reg r) (.imm8 10#8), 4⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = BitVec.ofNat 64 ((s.regs.get r).toNat / 1024) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_shift_reg_nonzero .shr .q r 10#8 (len := 4) hlive (by decide)
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Flags.shiftFlags; split <;> (try split) <;> rfl
  · simp only [Regs.get_set_same, getReg_q, Value.writeView, trunc_q]
    rw [show Flags.shiftCount .q 10#8 = 10 from by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlt : (s.regs.get r).toNat / 2 ^ 10 < 2 ^ 64 := by
      have := (s.regs.get r).isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_sub_q_1 (r : GPR) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .sub .q (.reg r) (.imm 1#64), 4⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    s'.flags.cf = decide ((s.regs.get r).toNat = 0) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_sub_reg_imm .q r 1#64 (len := 4) hlive
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.subResult, getReg_q, Value.writeView]
  · simp only [Flags.sub, Flags.subCF, uval_q, getReg_q, trunc_q]
    have h1 : (1#64 : Val).toNat = 1 := rfl
    rw [h1]
    by_cases h0 : (s.regs.get r).toNat = 0 <;> simp [h0] <;> omega
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_adc_q_0 (r : GPR) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .adc .q (.reg r) (.imm 0#64), 4⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_adc_reg_op .q r false (.imm 0#64) (len := 4) hlive rfl
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, getReg_q,
      Cpu.readOperand, Value.writeView, trunc_q, Flags.adcResult, Flags.carryVal]
    cases s.flags.cf <;> simp [BitVec.add_zero]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_rr (dst src : GPR) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get dst).toNat + (s.regs.get src).toNat) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q dst src (len := len) hlive
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView]
  · simp [Flags.add, Flags.addCF, uval_q, getReg_q]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true)
    (hs' : s' = X86.step ⟨.jcc c d, len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [hs', h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s s' : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false)
    (hs' : s' = X86.step ⟨.jcc c d, len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [hs', h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret_inst (s s' : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hs' : s' = X86.step ⟨.ret, 1⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := 1) hlive (by simpa [Cpu.readMem] using hcan)
  rw [hs', h]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem satSub1_bitvec (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x - 1#64) + (if decide (x = 0) then 1#64 else 0#64) =
      BitVec.ofNat 64 (saturatingSub1 x) := by
  unfold saturatingSub1
  by_cases h0 : x = 0
  · subst h0; decide
  · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
    omega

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

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List Lantern.Reference.Address
  | 0, _ => []
  | fuel + 1, cur =>
    let ca := blockNodeAddr a.preset m a cur
    let par := nodeParent a.preset m a cur
    rawAddrs (ca + BLOCK_NODE_PARENT) ++
    if par = NODE_NONE then
      []
    else
      let pa := blockNodeAddr a.preset m a par
      rawAddrs (ca + BLOCK_NODE_PARENT_PAYLOAD) ++
      rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
      if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
        rawAddrs (pa + BLOCK_NODE_PAYLOAD_VERIFIED) ++
        if nodePayloadVerified a.preset m a par = 0 then
          []
        else
          rawAddrs (pa + BLOCK_NODE_GAS_LIMIT)
      else
        loopRawReads m a fuel par

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let na := blockNodeAddr a.preset m a a.node
  rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
  rawAddrs (na + BLOCK_NODE_GAS_LIMIT) ++
  loopRawReads m a (a.node + 1) a.node

private theorem loopRawReads_congr_gen {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ cur, cur < blocksCount m₁ a → ∀ fuel, cur < fuel →
      loopRawReads m₂ a fuel cur = loopRawReads m₁ a fuel cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      have hbase : blocksBase m₂ a = blocksBase m₁ a := blocksBase_congr hent hagree
      have hpar_eq : nodeParent a.preset m₂ a cur = nodeParent a.preset m₁ a cur :=
        nodeParent_congr hent hagree hcur
      have hpp_eq : nodeParentPayload a.preset m₂ a cur = nodeParentPayload a.preset m₁ a cur :=
        nodeParentPayload_congr hent hagree hcur
      have hca : blockNodeAddr a.preset m₂ a cur = blockNodeAddr a.preset m₁ a cur := by
        unfold blockNodeAddr; rw [hbase]
      unfold loopRawReads
      rw [hca, hpar_eq]
      by_cases hpar_none : nodeParent a.preset m₁ a cur = NODE_NONE
      · simp [hpar_none]
      · have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
        have hpar_cnt := Nat.lt_trans hpar_lt hcur
        have hpa : blockNodeAddr a.preset m₂ a (nodeParent a.preset m₁ a cur) =
            blockNodeAddr a.preset m₁ a (nodeParent a.preset m₁ a cur) := by
          unfold blockNodeAddr; rw [hbase]
        have hver_eq : nodePayloadVerified a.preset m₂ a (nodeParent a.preset m₁ a cur) =
            nodePayloadVerified a.preset m₁ a (nodeParent a.preset m₁ a cur) :=
          nodePayloadVerified_congr hent hagree hpar_cnt
        have hrec := ih _ hpar_lt hpar_cnt k (by omega)
        by_cases hpp : nodeParentPayload a.preset m₁ a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, ↓reduceIte, hpa, hpp_eq, hpp, hver_eq]
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hrec]

private theorem expectedRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedRawReads m₂ a = expectedRawReads m₁ a := by
  unfold expectedRawReads
  have hna : blockNodeAddr a.preset m₂ a a.node = blockNodeAddr a.preset m₁ a a.node := by
    unfold blockNodeAddr; rw [blocksBase_congr hent hagree]
  rw [hna, loopRawReads_congr_gen hent hagree a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)]

private theorem loopRawReads_fuel_ge {m : Lantern.Reference.Memory} {a : Args} (hent : entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopRawReads m a fuel cur = loopRawReads m a (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopRawReads
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [hpar_none, hpp]
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          let par := nodeParent a.preset m a cur
          have h1 := ih par hpar_lt hpar_cnt k (by omega)
          have h2 := ih par hpar_lt hpar_cnt cur hpar_lt
          rw [h1, h2]

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | 0, _ => 5
  | fuel + 1, cur =>
    let par := nodeParent a.preset m a cur
    if par = NODE_NONE then
      5
    else if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
      if nodePayloadVerified a.preset m a par = 0 then 13 else 20
    else
      9 + loopSteps m a fuel par

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  4 + loopSteps m a (a.node + 1) a.node

private theorem loopSteps_fuel_ge {m : Lantern.Reference.Memory} {a : Args} (hent : entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopSteps m a fuel cur = loopSteps m a (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopSteps
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [hpar_none, hpp]
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          let par := nodeParent a.preset m a cur
          have h1 := ih par hpar_lt hpar_cnt k (by omega)
          have h2 := ih par hpar_lt hpar_cnt cur hpar_lt
          rw [h1, h2]

private theorem loopSteps_congr_gen {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ cur, cur < blocksCount m₁ a → ∀ fuel, cur < fuel →
      loopSteps m₂ a fuel cur = loopSteps m₁ a fuel cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      have hpar_eq := nodeParent_congr hent hagree hcur
      have hpp_eq := nodeParentPayload_congr hent hagree hcur
      unfold loopSteps
      rw [hpar_eq]
      by_cases hpar_none : nodeParent a.preset m₁ a cur = NODE_NONE
      · simp [hpar_none]
      · have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
        have hpar_cnt := Nat.lt_trans hpar_lt hcur
        have hver_eq := nodePayloadVerified_congr hent hagree hpar_cnt
        have hrec := ih _ hpar_lt hpar_cnt k (by omega)
        by_cases hpp : nodeParentPayload a.preset m₁ a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hver_eq]
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hrec]

private theorem expectedSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedSteps m₂ a = expectedSteps m₁ a := by
  unfold expectedSteps
  rw [loopSteps_congr_gen hent hagree a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)]

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) (hent : entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopSteps m a fuel cur ≤ 9 * cur + 20 := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopSteps
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, hpp, ↓reduceIte]
          split <;> omega
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          have hsub := ih _ hpar_lt hpar_cnt k (by omega)
          omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) (hent : entry m a) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have h := loopSteps_le m a hent a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)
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

private theorem ret_dataBytes (e : Env) (s : Cpu) (i : Instr) (hi : i.op = .ret)
    (hbound : e.bound = 8) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    dataBytes e false [(s, i)] = [] ∧ dataBytes e true [(s, i)] = [] := by
  have h := ret_accesses_filtered e s i hi (by rw [hbound]; decide) (by rw [hbound]; decide) hrsp
  exact ⟨by unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h.1,
         by unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h.2⟩

private theorem dataAccesses_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_add_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      some [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_cmp_mi (base : GPR) (disp imm : Val) (len : Nat) (s : Cpu) :
    dataAccesses ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.imm imm), len⟩ s =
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

/-! ### Fits & Address Helpers -/

private theorem fits_bo {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits at *; unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE at *; omega

private theorem fits_node_field {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize p) :
    Fits (blockNodeAddr p m a idx + off) 8 := by
  unfold Fits at *; unfold blockNodeAddr
  have h1 : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem within_bo {a : Args} (h : Fits a.store STORE_FIXED) {p : Lantern.Reference.Address}
    (hp : Within (a.store + STORE_BLOCKS_OFFSET) 8 p) :
    Within a.store STORE_FIXED p := by
  unfold Fits at h; unfold Within at *
  unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE at *; have _ := h; omega

private theorem within_node_field {prs : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize prs))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize prs)
    {p : Lantern.Reference.Address} (hp : Within (blockNodeAddr prs m a idx + off) 8 p) :
    Within (blocksBase m a) (blocksCount m a * blockNodeSize prs) p := by
  unfold Fits at hfit; unfold Within at *; unfold blockNodeAddr at hp
  have h1 : (idx + 1) * blockNodeSize prs ≤ blocksCount m a * blockNodeSize prs :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at h1
  have _ := hfit
  omega

private theorem rawAddrs_within {base : Nat} (hfit : Fits base 8) {q : Lantern.Reference.Address}
    (hq : q ∈ rawAddrs base) : Within base 8 q := by
  simp only [rawAddrs, DataAccess.addresses, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨k, hk, rfl⟩
  unfold Fits at hfit; unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_lt_pow63 {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    {idx : Nat} (hidx : idx < blocksCount m a) : idx < 2 ^ 63 := by
  unfold Fits at hfit
  have hsz : 328 ≤ blockNodeSize p := by cases p <;> decide
  have hmul : idx * 328 ≤ blocksCount m a * blockNodeSize p := by
    calc idx * 328 ≤ blocksCount m a * 328 := Nat.mul_le_mul_right 328 (Nat.le_of_lt hidx)
      _ ≤ blocksCount m a * blockNodeSize p := Nat.mul_le_mul_left _ hsz
  omega

private theorem nodePtr_eq {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit_s : Fits a.store STORE_FIXED)
    (hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hbo_lt : blocksPartOffset m a < 2 ^ 64)
    {idx : Nat} (hidx : idx < blocksCount m a) :
    addr a.store + ((Value.imulPair .q (BitVec.ofNat 64 idx) (BitVec.ofNat 64 (blockNodeSize p))).1 +
      BitVec.ofNat 64 (blocksPartOffset m a)) =
    addr (blockNodeAddr p m a idx) := by
  have hsz63 : blockNodeSize p < 2 ^ 63 := by cases p <;> decide
  rw [imulPair_q_of_small idx (blockNodeSize p) (idx_lt_pow63 hfit_b hidx) hsz63]
  have hmul_lt1 : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right (blockNodeSize p) hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul_lt1
  have hpos : 0 < blockNodeSize p := by cases p <;> decide
  unfold Fits blocksBase at hfit_b
  have hmul_lt : idx * blockNodeSize p < 2 ^ 64 := by omega
  unfold blockNodeAddr blocksBase addr
  apply BitVec.eq_of_toNat_eq
  have hst : a.store < 2 ^ 64 := by unfold Fits STORE_FIXED CONFIG_SIZE at hfit_s; omega
  have hsum : a.store + (idx * blockNodeSize p + blocksPartOffset m a) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hbo_lt,
    Nat.mod_eq_of_lt (by omega : idx * blockNodeSize p + blocksPartOffset m a < 2 ^ 64),
    Nat.mod_eq_of_lt hsum]
  omega

/-! ### Loop and Full Execution -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hfetch_eq : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload_e : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem_store : ∀ p, e.cpu.mem.read p = m p)
    (hrsp_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hbound : e.bound = 8) :
    ∀ cur, cur < blocksCount m a →
    ∀ (s : Cpu) (bid : Nat),
      s.ms = none →
      s.mem = e.cpu.mem →
      s.rip = e.base + 0x19#64 →
      s.flags.df = false →
      s.regs.get .rdi = addr a.store →
      s.regs.get .rcx = addr (blockNodeAddr a.preset m a cur) →
      s.regs.get .rdx = BitVec.ofNat 64 bid →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ f tr,
        Run e.fetch s tr f ∧
        closes 0 tr = true ∧
        f.mem = e.cpu.mem ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
        f.flags.df = false ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        (f.regs.get .rax).toNat = (match walkGasLimit m a bid (cur + 1) cur with
          | .ok _ => Status.OK | .error code => code) ∧
        (∀ limit, walkGasLimit m a bid (cur + 1) cur = .ok limit →
          f.regs.get .rdx = BitVec.ofNat 64 limit) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
        dataBytes e false (observe s (tr.map Prod.snd)) =
          (loopRawReads m a (cur + 1) cur).filter (pubFilter e) ∧
        dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
        (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        tr.length = loopSteps m a (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur s bid hlive hmem hrip hdf hrdi hrcx hrdx hrsp hcs
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload_e
    have hfetch : ∀ off i, instrAt a.preset off = some i →
        off + i.len ≤ 118 → off < 2 ^ 64 →
        ∀ s', s'.mem = s.mem → s'.rip = e.base + BitVec.ofNat 64 off →
          e.fetch s' = some i := by
      intro off i hinstr hfit hoff s' hs'mem hs'rip
      rw [hfetch_eq]
      apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s' off i
      · rw [hs'mem]; exact hload_s
      · exact hs'rip
      · exact hinstr
      · rw [presetBytes_size]; exact hfit
    have hfit_s : Fits a.store STORE_FIXED := hent.2.1
    have hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) := hent.2.2.2.2.1
    have hmem_read : ∀ p, s.mem.read p = m p := by intro p; rw [hmem]; exact hmem_store p
    have hbo_read : s.mem.readSize .q (s.regs.get .rdi + 0x108#64) = BitVec.ofNat 64 (blocksPartOffset m a) := by
      rw [hrdi]
      have hadd : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
        unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
      rw [hadd]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hmem_read (fits_bo hfit_s)
    -- Step 1: i19 (mov 0x50(%rcx), %rsi)
    have hpar_read : s.mem.readSize .q (s.regs.get .rcx + 0x50#64) =
        BitVec.ofNat 64 (nodeParent a.preset m a cur) := by
      rw [hrcx]
      have hadd : addr (blockNodeAddr a.preset m a cur) + 0x50#64 =
          addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) := by
        unfold addr BLOCK_NODE_PARENT; rw [← BitVec.ofNat_add]
      rw [hadd]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hmem_read
        (fits_node_field hfit_b hcur (by cases a.preset <;> unfold BLOCK_NODE_PARENT blockNodeSize <;> decide))
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i19 s := ⟨_, rfl⟩
    obtain ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_rsi, hs1_oth⟩ :=
      step_mov_rm .rsi .rcx 0x50#64 4 s s1 hlive hs1_eq
    have hs1_rip' : s1.rip = e.base + 0x1d#64 := by rw [hs1_rip, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_rsi' : s1.regs.get .rsi = BitVec.ofNat 64 (nodeParent a.preset m a cur) := by
      rw [hs1_rsi, hpar_read]
    -- Step 2: i1d (cmp $-1, %rsi)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i1d s1 := ⟨_, rfl⟩
    obtain ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_zf, hs2_oth⟩ :=
      step_cmp_ri .rsi 0xffffffffffffffff#64 4 s1 s2 hs1_live hs2_eq
    have hs2_rip' : s2.rip = e.base + 0x21#64 := by rw [hs2_rip, hs1_rip', BitVec.add_assoc]; rfl
    have hpar_zf : s2.flags.zf = decide (nodeParent a.preset m a cur = NODE_NONE) := by
      rw [hs2_zf, hs1_rsi']
      have hlt1 := nodeParent_lt a.preset m a cur
      have hlt2 : NODE_NONE < 2 ^ 64 := by unfold NODE_NONE; decide
      have hff : (0xffffffffffffffff#64 : Val) = BitVec.ofNat 64 NODE_NONE := rfl
      rw [hff]
      by_cases h : nodeParent a.preset m a cur = NODE_NONE
      · simp [h]
      · have hne : BitVec.ofNat 64 (nodeParent a.preset m a cur) ≠ BitVec.ofNat 64 NODE_NONE := by
          intro heq
          have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hn
          exact h hn
        simp [h, hne]
    have hs2_mem_s : s2.mem = s.mem := hs2_mem.trans hs1_mem
    have hf19 : e.fetch s = some i19 := hfetch 0x19 i19 rfl (by decide) (by decide) s rfl hrip
    have hf1d : e.fetch s1 = some i1d := hfetch 0x1d i1d rfl (by decide) (by decide) s1 hs1_mem hs1_rip'
    have hf21 : e.fetch s2 = some i21 := hfetch 0x21 i21 rfl (by decide) (by decide) s2 hs2_mem_s hs2_rip'
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · -- Exit at 0x67: xor eax, eax; ret
      have hev21 : Cc.eval .e s2.flags = true := by simp [Cc.eval, hpar_zf, hpar_none]
      have hcan67 : canonical (s2.rip + 2#64 + 0x44#64) = true := by
        rw [hs2_rip', BitVec.add_assoc, BitVec.add_assoc]
        rw [show (0x21#64 : Val) + (2#64 + 0x44#64) = 0x67#64 from rfl]
        exact bytesLoaded_canonical_at hload_s 0x67 (by rw [presetBytes_size]; decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i21 s2 := ⟨_, rfl⟩
      obtain ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_oth⟩ :=
        step_jcc_taken .e 0x44#64 2 s2 s3 hs2_live hev21 hcan67 hs3_eq
      have hs3_rip' : s3.rip = e.base + 0x67#64 := by rw [hs3_rip, hs2_rip', BitVec.add_assoc, BitVec.add_assoc]; rfl
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i67 s3 := ⟨_, rfl⟩
      obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_rax, hs4_oth⟩ :=
        step_xor_d_self .rax 2 s3 s4 hs3_live hs4_eq
      have hs4_rip' : s4.rip = e.base + 0x69#64 := by rw [hs4_rip, hs3_rip', BitVec.add_assoc]; rfl
      obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i69 s4 := ⟨_, rfl⟩
      have hrsp_s4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs4_oth .rsp (by decide), hs3_oth .rsp, hs2_oth .rsp, hs1_oth .rsp (by decide), hrsp]
      have hs3_mem_s : s3.mem = s.mem := hs3_mem.trans hs2_mem_s
      have hs4_mem_s : s4.mem = s.mem := hs4_mem.trans hs3_mem_s
      have hcan_ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
        rw [hs4_mem_s, hmem, hrsp_s4]; exact hrsp_can
      obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_df, hf_oth⟩ :=
        step_ret_inst s4 f hs4_live hcan_ret hf_eq
      have hf67 : e.fetch s3 = some i67 := hfetch 0x67 i67 rfl (by decide) (by decide) s3 hs3_mem_s hs3_rip'
      have hf69 : e.fetch s4 = some i69 := hfetch 0x69 i69 rfl (by decide) (by decide) s4 hs4_mem_s hs4_rip'
      let tr := [(s.rip, i19), (s1.rip, i1d), (s2.rip, i21), (s3.rip, i67), (s4.rip, i69)]
      have hrun : Run e.fetch s tr f :=
        run_cons hlive hf19 rfl hs1_eq
          (run_cons hs1_live hf1d rfl hs2_eq
            (run_cons hs2_live hf21 rfl hs3_eq
              (run_cons hs3_live hf67 rfl hs4_eq
                (run_cons hs4_live hf69 rfl hf_eq (.nil f)))))
      have hcl : closes 0 tr = true := by
        simp only [tr, closes, isReturn, isCall]; rfl
      have hmem_all : f.mem = e.cpu.mem := by rw [hf_mem, hs4_mem_s, hmem]
      have hobs_eq : observe s (tr.map Prod.snd) =
          [(s, i19), (s1, i1d), (s2, i21), (s3, i67), (s4, i69)] := by
        dsimp only [tr, List.map]
        rw [observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq,
            observe_step hs4_eq, observe_step hf_eq]; rfl
      refine ⟨f, tr, hrun, hcl, hmem_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [tr, loopSteps, hpar_none]⟩
      · rw [hf_rip, hs4_mem_s, hmem, hrsp_s4]
      · rw [hf_rsp, hrsp_s4]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
      · intro g hg
        rw [hf_oth g (mem_calleeSaved_ne_rsp hg), hs4_oth g (mem_calleeSaved_ne_rax hg),
            hs3_oth g, hs2_oth g, hs1_oth g (mem_calleeSaved_ne_rsi hg)]
        exact hcs g hg
      · rw [hf_oth .rax (by decide), hs4_rax]
        simp [walkGasLimit, hpar_none, Status.OK]
      · intro limit hlim
        simp only [walkGasLimit, hpar_none, ↓reduceIte, Except.ok.injEq] at hlim
        subst hlim
        rw [hf_oth .rdx (by decide), hs4_oth .rdx (by decide), hs3_oth .rdx,
            hs2_oth .rdx, hs1_oth .rdx (by decide), hrdx]
      · intro x hx
        rw [hobs_eq] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [hobs_eq]
        have h19 : dataBytes e false [(s, i19)] =
            (rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT)).filter (pubFilter e) := by
          apply dataBytes_single_read
          rw [dataAccesses_mov_rm, hrcx]
          have : addr (blockNodeAddr a.preset m a cur) + 0x50#64 =
              addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) := by
            unfold addr BLOCK_NODE_PARENT; rw [← BitVec.ofNat_add]
          rw [this]
        rw [dataBytes_cons, h19,
            dataBytes_cons, dataBytes_nil_of_none e s1 i1d rfl,
            dataBytes_cons, dataBytes_nil_of_none e s2 i21 rfl,
            dataBytes_cons, dataBytes_nil_of_none e s3 i67 rfl,
            (ret_dataBytes e s4 i69 rfl hbound hrsp_s4).1]
        simp only [loopRawReads, hpar_none, ↓reduceIte, List.append_nil]
      · rw [hobs_eq]
        rw [dataBytes_cons, dataBytes_write_nil_of_read e s i19 _ (dataAccesses_mov_rm _ _ _ _ _),
            dataBytes_cons, dataBytes_write_nil_of_none e s1 i1d rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s2 i21 rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s3 i67 rfl,
            (ret_dataBytes e s4 i69 rfl hbound hrsp_s4).2]; rfl
      · intro x hx
        rw [hobs_eq] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hrsp
        · rw [hs1_oth .rsp (by decide), hrsp]
        · rw [hs2_oth .rsp, hs1_oth .rsp (by decide), hrsp]
        · rw [hs3_oth .rsp, hs2_oth .rsp, hs1_oth .rsp (by decide), hrsp]
        · exact hrsp_s4
    · -- par ≠ NODE_NONE
      have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      have hev21 : Cc.eval .e s2.flags = false := by simp [Cc.eval, hpar_zf, hpar_none]
      obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i21 s2 := ⟨_, rfl⟩
      obtain ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_oth⟩ :=
        step_jcc_fall .e 0x44#64 2 s2 s3 hs2_live hev21 hs3_eq
      have hs3_rip' : s3.rip = e.base + 0x23#64 := by rw [hs3_rip, hs2_rip', BitVec.add_assoc]; rfl
      have hs3_mem_s : s3.mem = s.mem := hs3_mem.trans hs2_mem_s
      have hs3_rcx' : s3.regs.get .rcx = addr (blockNodeAddr a.preset m a cur) := by
        rw [hs3_oth .rcx, hs2_oth .rcx, hs1_oth .rcx (by decide), hrcx]
      -- Step 4: i23
      have hpp_read : s3.mem.readSize .q (s3.regs.get .rcx + 0x100#64) =
          BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) := by
        rw [hs3_mem_s, hs3_rcx']
        have hadd : addr (blockNodeAddr a.preset m a cur) + 0x100#64 =
            addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) := by
          unfold addr BLOCK_NODE_PARENT_PAYLOAD; rw [← BitVec.ofNat_add]
        rw [hadd]
        exact readSize_q_eq_ofNat_u64At s.mem m _ hmem_read
          (fits_node_field hfit_b hcur (by cases a.preset <;> unfold BLOCK_NODE_PARENT_PAYLOAD blockNodeSize <;> decide))
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i23 s3 := ⟨_, rfl⟩
      obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_r8, hs4_oth⟩ :=
        step_mov_rm .r8 .rcx 0x100#64 7 s3 s4 hs3_live hs4_eq
      have hs4_rip' : s4.rip = e.base + 0x2a#64 := by rw [hs4_rip, hs3_rip', BitVec.add_assoc]; rfl
      have hs4_mem_s : s4.mem = s.mem := hs4_mem.trans hs3_mem_s
      have hs4_r8' : s4.regs.get .r8 = BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) := by
        rw [hs4_r8, hpp_read]
      have hs4_rsi' : s4.regs.get .rsi = BitVec.ofNat 64 (nodeParent a.preset m a cur) := by
        rw [hs4_oth .rsi (by decide), hs3_oth .rsi, hs2_oth .rsi, hs1_rsi']
      -- Step 5: i2a
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step (i2a a.preset) s4 := ⟨_, rfl⟩
      obtain ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, hs5_r11, hs5_oth⟩ :=
        step_imul_r11_rsi a.preset s4 s5 hs4_live hs5_eq
      have hs5_rip' : s5.rip = e.base + 0x31#64 := by rw [hs5_rip, hs4_rip', BitVec.add_assoc]; rfl
      have hs5_mem_s : s5.mem = s.mem := hs5_mem.trans hs4_mem_s
      have hs5_rdi' : s5.regs.get .rdi = addr a.store := by
        rw [hs5_oth .rdi (by decide), hs4_oth .rdi (by decide), hs3_oth .rdi, hs2_oth .rdi,
            hs1_oth .rdi (by decide), hrdi]
      -- Step 6: i31
      have hs5_bo' : s5.mem.readSize .q (s5.regs.get .rdi + 0x108#64) =
          BitVec.ofNat 64 (blocksPartOffset m a) := by
        rw [hs5_mem_s, hs5_rdi', ← hrdi]; exact hbo_read
      obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i31 s5 := ⟨_, rfl⟩
      obtain ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_r11, hs6_oth⟩ :=
        step_add_rm .r11 .rdi 0x108#64 7 s5 s6 hs5_live hs6_eq
      have hs6_rip' : s6.rip = e.base + 0x38#64 := by rw [hs6_rip, hs5_rip', BitVec.add_assoc]; rfl
      have hs6_mem_s : s6.mem = s.mem := hs6_mem.trans hs5_mem_s
      -- Step 7: i38
      obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i38 s6 := ⟨_, rfl⟩
      obtain ⟨hs7_live, hs7_mem, hs7_rip, hs7_df, hs7_rcx, hs7_oth⟩ :=
        step_lea_rcx_rdi_r11 s6 s7 hs6_live hs7_eq
      have hs7_rip' : s7.rip = e.base + 0x3c#64 := by rw [hs7_rip, hs6_rip', BitVec.add_assoc]; rfl
      have hs7_mem_s : s7.mem = s.mem := hs7_mem.trans hs6_mem_s
      have hs7_rcx' : s7.regs.get .rcx = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
        rw [hs7_rcx, hs6_oth .rdi (by decide), hs5_rdi', hs6_r11, hs5_bo', hs5_r11, hs4_rsi']
        exact nodePtr_eq hfit_s hfit_b (blocksPartOffset_lt m a) hpar_cnt
      -- Step 8: i3c
      have hs7_r8' : s7.regs.get .r8 = BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) := by
        rw [hs7_oth .r8 (by decide), hs6_oth .r8 (by decide), hs5_oth .r8 (by decide), hs4_r8']
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i3c s7 := ⟨_, rfl⟩
      obtain ⟨hs8_live, hs8_mem, hs8_rip, hs8_df, hs8_zf, hs8_oth⟩ :=
        step_cmp_ri .r8 1#64 4 s7 s8 hs7_live hs8_eq
      have hs8_rip' : s8.rip = e.base + 0x40#64 := by rw [hs8_rip, hs7_rip', BitVec.add_assoc]; rfl
      have hs8_mem_s : s8.mem = s.mem := hs8_mem.trans hs7_mem_s
      have hpp_zf : s8.flags.zf = decide (nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL) := by
        rw [hs8_zf, hs7_r8']
        have hlt1 := nodeParentPayload_lt a.preset m a cur
        have h1 : (1#64 : Val) = BitVec.ofNat 64 PAYLOAD_STATUS_FULL := rfl
        rw [h1]
        by_cases h : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [h]
        · have hne : BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) ≠ BitVec.ofNat 64 PAYLOAD_STATUS_FULL := by
            intro heq
            have hn := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hn
            exact h hn
          simp [h, hne]
      have hf23 : e.fetch s3 = some i23 := hfetch 0x23 i23 rfl (by decide) (by decide) s3 hs3_mem_s hs3_rip'
      have hf2a : e.fetch s4 = some (i2a a.preset) := hfetch 0x2a (i2a a.preset) rfl (by cases a.preset <;> decide) (by decide) s4 hs4_mem_s hs4_rip'
      have hf31 : e.fetch s5 = some i31 := hfetch 0x31 i31 rfl (by decide) (by decide) s5 hs5_mem_s hs5_rip'
      have hf38 : e.fetch s6 = some i38 := hfetch 0x38 i38 rfl (by decide) (by decide) s6 hs6_mem_s hs6_rip'
      have hf3c : e.fetch s7 = some i3c := hfetch 0x3c i3c rfl (by decide) (by decide) s7 hs7_mem_s hs7_rip'
      have hf40 : e.fetch s8 = some i40 := hfetch 0x40 i40 rfl (by decide) (by decide) s8 hs8_mem_s hs8_rip'
      have hpre_reads : dataBytes e false [(s, i19), (s1, i1d), (s2, i21), (s3, i23),
            (s4, i2a a.preset), (s5, i31), (s6, i38), (s7, i3c)] =
          (rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) ++
           rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) ++
           rawAddrs (a.store + STORE_BLOCKS_OFFSET)).filter (pubFilter e) := by
        have h19 : dataBytes e false [(s, i19)] =
            (rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT)).filter (pubFilter e) := by
          apply dataBytes_single_read
          rw [dataAccesses_mov_rm, hrcx]
          have : addr (blockNodeAddr a.preset m a cur) + 0x50#64 =
              addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) := by
            unfold addr BLOCK_NODE_PARENT; rw [← BitVec.ofNat_add]
          rw [this]
        have h23 : dataBytes e false [(s3, i23)] =
            (rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD)).filter (pubFilter e) := by
          apply dataBytes_single_read
          rw [dataAccesses_mov_rm, hs3_rcx']
          have : addr (blockNodeAddr a.preset m a cur) + 0x100#64 =
              addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) := by
            unfold addr BLOCK_NODE_PARENT_PAYLOAD; rw [← BitVec.ofNat_add]
          rw [this]
        have h31 : dataBytes e false [(s5, i31)] =
            (rawAddrs (a.store + STORE_BLOCKS_OFFSET)).filter (pubFilter e) := by
          apply dataBytes_single_read
          rw [dataAccesses_add_rm, hs5_rdi']
          have : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
            unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
          rw [this]
        rw [dataBytes_cons, h19,
            dataBytes_cons, dataBytes_nil_of_none e s1 i1d rfl,
            dataBytes_cons, dataBytes_nil_of_none e s2 i21 rfl,
            dataBytes_cons, h23,
            dataBytes_cons, dataBytes_nil_of_none e s4 (i2a a.preset) (by cases a.preset <;> rfl),
            dataBytes_cons, h31,
            dataBytes_cons, dataBytes_nil_of_none e s6 i38 rfl,
            dataBytes_nil_of_none e s7 i3c rfl]
        simp [List.filter_append, List.append_assoc]
      have hpre_writes : dataBytes e true [(s, i19), (s1, i1d), (s2, i21), (s3, i23),
            (s4, i2a a.preset), (s5, i31), (s6, i38), (s7, i3c)] = [] := by
        rw [dataBytes_cons, dataBytes_write_nil_of_read e s i19 _ (dataAccesses_mov_rm _ _ _ _ _),
            dataBytes_cons, dataBytes_write_nil_of_none e s1 i1d rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s2 i21 rfl,
            dataBytes_cons, dataBytes_write_nil_of_read e s3 i23 _ (dataAccesses_mov_rm _ _ _ _ _),
            dataBytes_cons, dataBytes_write_nil_of_none e s4 (i2a a.preset) (by cases a.preset <;> rfl),
            dataBytes_cons, dataBytes_write_nil_of_read e s5 i31 _ (dataAccesses_add_rm _ _ _ _ _),
            dataBytes_cons, dataBytes_write_nil_of_none e s6 i38 rfl,
            dataBytes_write_nil_of_none e s7 i3c rfl]; rfl
      have hpre_rsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := (hs1_oth .rsp (by decide)).trans hrsp
      have hpre_rsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := (hs2_oth .rsp).trans hpre_rsp1
      have hpre_rsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := (hs3_oth .rsp).trans hpre_rsp2
      have hpre_rsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := (hs4_oth .rsp (by decide)).trans hpre_rsp3
      have hpre_rsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := (hs5_oth .rsp (by decide)).trans hpre_rsp4
      have hpre_rsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := (hs6_oth .rsp (by decide)).trans hpre_rsp5
      have hpre_rsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := (hs7_oth .rsp (by decide)).trans hpre_rsp6
      have hpre_rsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := (hs8_oth .rsp).trans hpre_rsp7
      have hs8_mem' : s8.mem = e.cpu.mem := hs8_mem_s.trans hmem
      have hs8_df' : s8.flags.df = false := by
        rw [hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
      have hs8_rdi' : s8.regs.get .rdi = addr a.store := by
        rw [hs8_oth .rdi, hs7_oth .rdi (by decide), hs6_oth .rdi (by decide), hs5_rdi']
      have hs8_rcx' : s8.regs.get .rcx = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
        rw [hs8_oth .rcx, hs7_rcx']
      have hs8_rdx' : s8.regs.get .rdx = BitVec.ofNat 64 bid := by
        rw [hs8_oth .rdx, hs7_oth .rdx (by decide), hs6_oth .rdx (by decide),
            hs5_oth .rdx (by decide), hs4_oth .rdx (by decide), hs3_oth .rdx, hs2_oth .rdx,
            hs1_oth .rdx (by decide), hrdx]
      have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
        intro g hg
        rw [hs8_oth g, hs7_oth g (mem_calleeSaved_ne_rcx hg),
            hs6_oth g (mem_calleeSaved_ne_r11 hg), hs5_oth g (mem_calleeSaved_ne_r11 hg),
            hs4_oth g (mem_calleeSaved_ne_r8 hg), hs3_oth g, hs2_oth g,
            hs1_oth g (mem_calleeSaved_ne_rsi hg)]
        exact hcs g hg
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · -- Fall through at 0x40 to 0x42
        have hev40 : Cc.eval .ne s8.flags = false := by simp [Cc.eval, hpp_zf, hpp]
        obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i40 s8 := ⟨_, rfl⟩
        obtain ⟨hs9_live, hs9_mem, hs9_rip, hs9_df, hs9_oth⟩ :=
          step_jcc_fall .ne 0xffffffffffffffd7#64 2 s8 s9 hs8_live hev40 hs9_eq
        have hs9_rip' : s9.rip = e.base + 0x42#64 := by rw [hs9_rip, hs8_rip', BitVec.add_assoc]; rfl
        have hs9_mem_s : s9.mem = s.mem := hs9_mem.trans hs8_mem_s
        have hs9_mem' : s9.mem = e.cpu.mem := hs9_mem_s.trans hmem
        have hs9_rcx' : s9.regs.get .rcx = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
          rw [hs9_oth .rcx, hs8_rcx']
        have hs9_rdx' : s9.regs.get .rdx = BitVec.ofNat 64 bid := by rw [hs9_oth .rdx, hs8_rdx']
        have hs9_rsp' : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_oth .rsp, hpre_rsp8]
        have hs9_df' : s9.flags.df = false := by rw [hs9_df, hs8_df']
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs9_oth g]; exact hs8_cs g hg
        -- Step 10: i42
        have hver_read : s9.mem.readSize .q (s9.regs.get .rcx + 0x110#64) =
            BitVec.ofNat 64 (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur)) := by
          rw [hs9_mem_s, hs9_rcx']
          have hadd : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x110#64 =
              addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) := by
            unfold addr BLOCK_NODE_PAYLOAD_VERIFIED; rw [← BitVec.ofNat_add]
          rw [hadd]
          exact readSize_q_eq_ofNat_u64At s.mem m _ hmem_read
            (fits_node_field hfit_b hpar_cnt (by cases a.preset <;> unfold BLOCK_NODE_PAYLOAD_VERIFIED blockNodeSize <;> decide))
        obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i42 s9 := ⟨_, rfl⟩
        obtain ⟨hs10_live, hs10_mem, hs10_rip, hs10_df, hs10_zf, hs10_oth⟩ :=
          step_cmp_mi .rcx 0x110#64 0#64 8 s9 s10 hs9_live hs10_eq
        have hs10_rip' : s10.rip = e.base + 0x4a#64 := by rw [hs10_rip, hs9_rip', BitVec.add_assoc]; rfl
        have hs10_mem_s : s10.mem = s.mem := hs10_mem.trans hs9_mem_s
        have hver_zf : s10.flags.zf =
            decide (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0) := by
          rw [hs10_zf, hver_read]
          have hlt1 := nodePayloadVerified_lt a.preset m a (nodeParent a.preset m a cur)
          rw [show (0#64 : Val) = BitVec.ofNat 64 0 from rfl]
          by_cases h : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
          · simp [h]
          · have hne : BitVec.ofNat 64 (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur)) ≠
                BitVec.ofNat 64 0 := by
              intro heq
              have hn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hn
              exact h hn
            simp [h, hne]
        have hf42 : e.fetch s9 = some i42 := hfetch 0x42 i42 rfl (by decide) (by decide) s9 hs9_mem_s hs9_rip'
        have hf4a : e.fetch s10 = some i4a := hfetch 0x4a i4a rfl (by decide) (by decide) s10 hs10_mem_s hs10_rip'
        have hpre_rsp10 : s10.regs.get .rsp = e.cpu.regs.get .rsp := (hs10_oth .rsp).trans hs9_rsp'
        by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
        · -- Taken at 0x4a -> 0x6a: mov $0x2b, %eax; ret
          have hev4a : Cc.eval .e s10.flags = true := by simp [Cc.eval, hver_zf, hv]
          have hcan6a : canonical (s10.rip + 2#64 + 0x1e#64) = true := by
            rw [hs10_rip', BitVec.add_assoc, BitVec.add_assoc]
            rw [show (0x4a#64 : Val) + (2#64 + 0x1e#64) = 0x6a#64 from rfl]
            exact bytesLoaded_canonical_at hload_s 0x6a (by rw [presetBytes_size]; decide)
          obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i4a s10 := ⟨_, rfl⟩
          obtain ⟨hs11_live, hs11_mem, hs11_rip, hs11_df, hs11_oth⟩ :=
            step_jcc_taken .e 0x1e#64 2 s10 s11 hs10_live hev4a hcan6a hs11_eq
          have hs11_rip' : s11.rip = e.base + 0x6a#64 := by rw [hs11_rip, hs10_rip', BitVec.add_assoc, BitVec.add_assoc]; rfl
          have hs11_mem_s : s11.mem = s.mem := hs11_mem.trans hs10_mem_s
          obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i6a s11 := ⟨_, rfl⟩
          obtain ⟨hs12_live, hs12_mem, hs12_rip, hs12_df, hs12_rax, hs12_oth⟩ :=
            step_mov_d_imm .rax 0x2b#64 5 s11 s12 hs11_live hs12_eq
          have hs12_rip' : s12.rip = e.base + 0x6f#64 := by rw [hs12_rip, hs11_rip', BitVec.add_assoc]; rfl
          have hs12_mem_s : s12.mem = s.mem := hs12_mem.trans hs11_mem_s
          obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i6f s12 := ⟨_, rfl⟩
          have hrsp_s11 : s11.regs.get .rsp = e.cpu.regs.get .rsp := (hs11_oth .rsp).trans hpre_rsp10
          have hrsp_s12 : s12.regs.get .rsp = e.cpu.regs.get .rsp := (hs12_oth .rsp (by decide)).trans hrsp_s11
          have hcan_ret : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
            rw [hs12_mem_s, hmem, hrsp_s12]; exact hrsp_can
          obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_df, hf_oth⟩ :=
            step_ret_inst s12 f hs12_live hcan_ret hf_eq
          have hf6a : e.fetch s11 = some i6a := hfetch 0x6a i6a rfl (by decide) (by decide) s11 hs11_mem_s hs11_rip'
          have hf6f : e.fetch s12 = some i6f := hfetch 0x6f i6f rfl (by decide) (by decide) s12 hs12_mem_s hs12_rip'
          let tr := [(s.rip, i19), (s1.rip, i1d), (s2.rip, i21), (s3.rip, i23),
            (s4.rip, i2a a.preset), (s5.rip, i31), (s6.rip, i38), (s7.rip, i3c),
            (s8.rip, i40), (s9.rip, i42), (s10.rip, i4a), (s11.rip, i6a), (s12.rip, i6f)]
          have hrun : Run e.fetch s tr f :=
            run_cons hlive hf19 rfl hs1_eq (run_cons hs1_live hf1d rfl hs2_eq
              (run_cons hs2_live hf21 rfl hs3_eq (run_cons hs3_live hf23 rfl hs4_eq
                (run_cons hs4_live hf2a rfl hs5_eq (run_cons hs5_live hf31 rfl hs6_eq
                  (run_cons hs6_live hf38 rfl hs7_eq (run_cons hs7_live hf3c rfl hs8_eq
                    (run_cons hs8_live hf40 rfl hs9_eq (run_cons hs9_live hf42 rfl hs10_eq
                      (run_cons hs10_live hf4a rfl hs11_eq (run_cons hs11_live hf6a rfl hs12_eq
                        (run_cons hs12_live hf6f rfl hf_eq (.nil f)))))))))))))
          have hcl : closes 0 tr = true := by simp only [tr, closes, isReturn, isCall]; rfl
          have hobs_eq : observe s (tr.map Prod.snd) =
              [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
               (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
               (s10, i4a), (s11, i6a), (s12, i6f)] := by
            dsimp only [tr, List.map]
            rw [observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq,
                observe_step hs4_eq, observe_step hs5_eq, observe_step hs6_eq,
                observe_step hs7_eq, observe_step hs8_eq, observe_step hs9_eq,
                observe_step hs10_eq, observe_step hs11_eq, observe_step hs12_eq,
                observe_step hf_eq]; rfl
          refine ⟨f, tr, hrun, hcl, hf_mem.trans (hs12_mem_s.trans hmem), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [tr, loopSteps, hpar_none, hpp, hv]⟩
          · rw [hf_rip, hs12_mem_s, hmem, hrsp_s12]
          · rw [hf_rsp, hrsp_s12]
          · rw [hf_df, hs12_df, hs11_df, hs10_df, hs9_df']
          · intro g hg
            rw [hf_oth g (mem_calleeSaved_ne_rsp hg), hs12_oth g (mem_calleeSaved_ne_rax hg),
                hs11_oth g, hs10_oth g]
            exact hs9_cs g hg
          · rw [hf_oth .rax (by decide), hs12_rax]
            simp [walkGasLimit, hpar_none, hpp, hv, Status.INVALID_PARENT_PAYLOAD, Value.trunc]
            decide
          · intro limit hlim
            simp [walkGasLimit, hpar_none, hpp, hv] at hlim
          · intro x hx
            rw [hobs_eq] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · rw [hobs_eq]
            have h42 : dataBytes e false [(s9, i42)] =
                (rawAddrs (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                  BLOCK_NODE_PAYLOAD_VERIFIED)).filter (pubFilter e) := by
              apply dataBytes_single_read
              rw [dataAccesses_cmp_mi, hs9_rcx']
              have : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x110#64 =
                  addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                    BLOCK_NODE_PAYLOAD_VERIFIED) := by
                unfold addr BLOCK_NODE_PAYLOAD_VERIFIED; rw [← BitVec.ofNat_add]
              rw [this]
            rw [show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                    (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                    (s10, i4a), (s11, i6a), (s12, i6f)] =
                  [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                    (s5, i31), (s6, i38), (s7, i3c)] ++
                  [(s8, i40), (s9, i42), (s10, i4a), (s11, i6a), (s12, i6f)] from rfl,
                dataBytes_append, hpre_reads,
                dataBytes_cons, dataBytes_nil_of_none e s8 i40 rfl,
                dataBytes_cons, h42,
                dataBytes_cons, dataBytes_nil_of_none e s10 i4a rfl,
                dataBytes_cons, dataBytes_nil_of_none e s11 i6a rfl,
                (ret_dataBytes e s12 i6f rfl hbound hrsp_s12).1]
            simp only [loopRawReads, hpar_none, hpp, hv, ↓reduceIte, List.filter_append, List.append_assoc, List.append_nil, List.nil_append]
          · rw [hobs_eq,
                show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                    (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                    (s10, i4a), (s11, i6a), (s12, i6f)] =
                  [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                    (s5, i31), (s6, i38), (s7, i3c)] ++
                  [(s8, i40), (s9, i42), (s10, i4a), (s11, i6a), (s12, i6f)] from rfl,
                dataBytes_append, hpre_writes,
                dataBytes_cons, dataBytes_write_nil_of_none e s8 i40 rfl,
                dataBytes_cons, dataBytes_write_nil_of_read e s9 i42 _ (dataAccesses_cmp_mi _ _ _ _ _),
                dataBytes_cons, dataBytes_write_nil_of_none e s10 i4a rfl,
                dataBytes_cons, dataBytes_write_nil_of_none e s11 i6a rfl,
                (ret_dataBytes e s12 i6f rfl hbound hrsp_s12).2]; rfl
          · intro x hx
            rw [hobs_eq] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · exact hpre_rsp1
            · exact hpre_rsp2
            · exact hpre_rsp3
            · exact hpre_rsp4
            · exact hpre_rsp5
            · exact hpre_rsp6
            · exact hpre_rsp7
            · exact hpre_rsp8
            · exact hs9_rsp'
            · exact hpre_rsp10
            · exact hrsp_s11
            · exact hrsp_s12
        · -- Fall through at 0x4a -> 0x4c: compute maxGasLimitAfter
          have hev4a : Cc.eval .e s10.flags = false := by simp [Cc.eval, hver_zf, hv]
          obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i4a s10 := ⟨_, rfl⟩
          obtain ⟨hs11_live, hs11_mem, hs11_rip, hs11_df, hs11_oth⟩ :=
            step_jcc_fall .e 0x1e#64 2 s10 s11 hs10_live hev4a hs11_eq
          have hs11_rip' : s11.rip = e.base + 0x4c#64 := by rw [hs11_rip, hs10_rip', BitVec.add_assoc]; rfl
          have hs11_mem_s : s11.mem = s.mem := hs11_mem.trans hs10_mem_s
          have hrcx_s11 : s11.regs.get .rcx = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
            rw [hs11_oth .rcx, hs10_oth .rcx, hs9_rcx']
          let p := nodeGasLimit a.preset m a (nodeParent a.preset m a cur)
          have hp_lt : p < 2 ^ 64 := nodeGasLimit_lt a.preset m a (nodeParent a.preset m a cur)
          have hgl_read : s11.mem.readSize .q (s11.regs.get .rcx + 0x118#64) = BitVec.ofNat 64 p := by
            rw [hs11_mem_s, hrcx_s11]
            have hadd : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x118#64 =
                addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT) := by
              unfold addr BLOCK_NODE_GAS_LIMIT; rw [← BitVec.ofNat_add]
            rw [hadd]
            exact readSize_q_eq_ofNat_u64At s.mem m _ hmem_read
              (fits_node_field hfit_b hpar_cnt (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide))
          obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i4c s11 := ⟨_, rfl⟩
          obtain ⟨hs12_live, hs12_mem, hs12_rip, hs12_df, hs12_rdx, hs12_oth⟩ :=
            step_mov_rm .rdx .rcx 0x118#64 7 s11 s12 hs11_live hs12_eq
          have hs12_rip' : s12.rip = e.base + 0x53#64 := by rw [hs12_rip, hs11_rip', BitVec.add_assoc]; rfl
          have hs12_mem_s : s12.mem = s.mem := hs12_mem.trans hs11_mem_s
          have hs12_rdx' : s12.regs.get .rdx = BitVec.ofNat 64 p := by rw [hs12_rdx, hgl_read]
          obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Cpu, s13 = X86.step i53 s12 := ⟨_, rfl⟩
          obtain ⟨hs13_live, hs13_mem, hs13_rip, hs13_df, hs13_r8, hs13_oth⟩ :=
            step_mov_rr .r8 .rdx 3 s12 s13 hs12_live hs13_eq
          have hs13_rip' : s13.rip = e.base + 0x56#64 := by rw [hs13_rip, hs12_rip', BitVec.add_assoc]; rfl
          have hs13_mem_s : s13.mem = s.mem := hs13_mem.trans hs12_mem_s
          have hs13_r8' : s13.regs.get .r8 = BitVec.ofNat 64 p := by rw [hs13_r8, hs12_rdx']
          obtain ⟨s14, hs14_eq⟩ : ∃ s14 : Cpu, s14 = X86.step i56 s13 := ⟨_, rfl⟩
          obtain ⟨hs14_live, hs14_mem, hs14_rip, hs14_df, hs14_r8, hs14_oth⟩ :=
            step_shr_q_10 .r8 s13 s14 hs13_live hs14_eq
          have hs14_rip' : s14.rip = e.base + 0x5a#64 := by rw [hs14_rip, hs13_rip', BitVec.add_assoc]; rfl
          have hs14_mem_s : s14.mem = s.mem := hs14_mem.trans hs13_mem_s
          have hs14_r8' : s14.regs.get .r8 = BitVec.ofNat 64 (p / 1024) := by
            rw [hs14_r8, hs13_r8', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt]
          obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Cpu, s15 = X86.step i5a s14 := ⟨_, rfl⟩
          obtain ⟨hs15_live, hs15_mem, hs15_rip, hs15_df, hs15_r8, hs15_cf, hs15_oth⟩ :=
            step_sub_q_1 .r8 s14 s15 hs14_live hs15_eq
          have hs15_rip' : s15.rip = e.base + 0x5e#64 := by rw [hs15_rip, hs14_rip', BitVec.add_assoc]; rfl
          have hs15_mem_s : s15.mem = s.mem := hs15_mem.trans hs14_mem_s
          have hp_div_lt : p / 1024 < 2 ^ 64 := by omega
          have hs15_cf' : s15.flags.cf = decide (p / 1024 = 0) := by
            rw [hs15_cf, hs14_r8', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_div_lt]
          obtain ⟨s16, hs16_eq⟩ : ∃ s16 : Cpu, s16 = X86.step i5e s15 := ⟨_, rfl⟩
          obtain ⟨hs16_live, hs16_mem, hs16_rip, hs16_df, hs16_r8, hs16_oth⟩ :=
            step_adc_q_0 .r8 s15 s16 hs15_live hs16_eq
          have hs16_rip' : s16.rip = e.base + 0x62#64 := by rw [hs16_rip, hs15_rip', BitVec.add_assoc]; rfl
          have hs16_mem_s : s16.mem = s.mem := hs16_mem.trans hs15_mem_s
          have hs16_r8' : s16.regs.get .r8 = BitVec.ofNat 64 (saturatingSub1 (p / 1024)) := by
            rw [hs16_r8, hs15_r8, hs15_cf', hs14_r8']
            exact satSub1_bitvec (p / 1024) hp_div_lt
          have hs16_rdx' : s16.regs.get .rdx = BitVec.ofNat 64 p := by
            rw [hs16_oth .rdx (by decide), hs15_oth .rdx (by decide), hs14_oth .rdx (by decide),
                hs13_oth .rdx (by decide), hs12_rdx']
          obtain ⟨s17, hs17_eq⟩ : ∃ s17 : Cpu, s17 = X86.step i62 s16 := ⟨_, rfl⟩
          obtain ⟨hs17_live, hs17_mem, hs17_rip, hs17_df, hs17_rdx, hs17_cf, hs17_oth⟩ :=
            step_add_rr .rdx .r8 3 s16 s17 hs16_live hs17_eq
          have hs17_rip' : s17.rip = e.base + 0x65#64 := by rw [hs17_rip, hs16_rip', BitVec.add_assoc]; rfl
          have hs17_mem_s : s17.mem = s.mem := hs17_mem.trans hs16_mem_s
          have hsat_lt : saturatingSub1 (p / 1024) < 2 ^ 64 := by
            unfold saturatingSub1; split <;> omega
          have hs17_cf' : s17.flags.cf = decide (2 ^ 64 ≤ p + saturatingSub1 (p / 1024)) := by
            rw [hs17_cf, hs16_rdx', hs16_r8', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hsat_lt]
          have hs17_rdx' : s17.regs.get .rdx = BitVec.ofNat 64 (p + saturatingSub1 (p / 1024)) := by
            rw [hs17_rdx, hs16_rdx', hs16_r8']
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hsat_lt]
          have hf4c : e.fetch s11 = some i4c := hfetch 0x4c i4c rfl (by decide) (by decide) s11 hs11_mem_s hs11_rip'
          have hf53 : e.fetch s12 = some i53 := hfetch 0x53 i53 rfl (by decide) (by decide) s12 hs12_mem_s hs12_rip'
          have hf56 : e.fetch s13 = some i56 := hfetch 0x56 i56 rfl (by decide) (by decide) s13 hs13_mem_s hs13_rip'
          have hf5a : e.fetch s14 = some i5a := hfetch 0x5a i5a rfl (by decide) (by decide) s14 hs14_mem_s hs14_rip'
          have hf5e : e.fetch s15 = some i5e := hfetch 0x5e i5e rfl (by decide) (by decide) s15 hs15_mem_s hs15_rip'
          have hf62 : e.fetch s16 = some i62 := hfetch 0x62 i62 rfl (by decide) (by decide) s16 hs16_mem_s hs16_rip'
          have hf65 : e.fetch s17 = some i65 := hfetch 0x65 i65 rfl (by decide) (by decide) s17 hs17_mem_s hs17_rip'
          have hpre_rsp11 : s11.regs.get .rsp = e.cpu.regs.get .rsp := (hs11_oth .rsp).trans hpre_rsp10
          have hpre_rsp12 : s12.regs.get .rsp = e.cpu.regs.get .rsp := (hs12_oth .rsp (by decide)).trans hpre_rsp11
          have hpre_rsp13 : s13.regs.get .rsp = e.cpu.regs.get .rsp := (hs13_oth .rsp (by decide)).trans hpre_rsp12
          have hpre_rsp14 : s14.regs.get .rsp = e.cpu.regs.get .rsp := (hs14_oth .rsp (by decide)).trans hpre_rsp13
          have hpre_rsp15 : s15.regs.get .rsp = e.cpu.regs.get .rsp := (hs15_oth .rsp (by decide)).trans hpre_rsp14
          have hpre_rsp16 : s16.regs.get .rsp = e.cpu.regs.get .rsp := (hs16_oth .rsp (by decide)).trans hpre_rsp15
          have hpre_rsp17 : s17.regs.get .rsp = e.cpu.regs.get .rsp := (hs17_oth .rsp (by decide)).trans hpre_rsp16
          have hs17_df' : s17.flags.df = false := by
            rw [hs17_df, hs16_df, hs15_df, hs14_df, hs13_df, hs12_df, hs11_df, hs10_df, hs9_df']
          have hs17_cs : ∀ g ∈ sysvCalleeSaved, s17.regs.get g = e.cpu.regs.get g := by
            intro g hg
            rw [hs17_oth g (mem_calleeSaved_ne_rdx hg), hs16_oth g (mem_calleeSaved_ne_r8 hg),
                hs15_oth g (mem_calleeSaved_ne_r8 hg), hs14_oth g (mem_calleeSaved_ne_r8 hg),
                hs13_oth g (mem_calleeSaved_ne_r8 hg), hs12_oth g (mem_calleeSaved_ne_rdx hg),
                hs11_oth g, hs10_oth g]
            exact hs9_cs g hg
          have hmid_reads : dataBytes e false [(s8, i40), (s9, i42), (s10, i4a), (s11, i4c),
                (s12, i53), (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] =
              (rawAddrs (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                  BLOCK_NODE_PAYLOAD_VERIFIED) ++
               rawAddrs (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                  BLOCK_NODE_GAS_LIMIT)).filter (pubFilter e) := by
            have h42 : dataBytes e false [(s9, i42)] =
                (rawAddrs (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                  BLOCK_NODE_PAYLOAD_VERIFIED)).filter (pubFilter e) := by
              apply dataBytes_single_read
              rw [dataAccesses_cmp_mi, hs9_rcx']
              have : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x110#64 =
                  addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                    BLOCK_NODE_PAYLOAD_VERIFIED) := by
                unfold addr BLOCK_NODE_PAYLOAD_VERIFIED; rw [← BitVec.ofNat_add]
              rw [this]
            have h4c : dataBytes e false [(s11, i4c)] =
                (rawAddrs (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                  BLOCK_NODE_GAS_LIMIT)).filter (pubFilter e) := by
              apply dataBytes_single_read
              rw [dataAccesses_mov_rm, hrcx_s11]
              have : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x118#64 =
                  addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) +
                    BLOCK_NODE_GAS_LIMIT) := by
                unfold addr BLOCK_NODE_GAS_LIMIT; rw [← BitVec.ofNat_add]
              rw [this]
            rw [dataBytes_cons, dataBytes_nil_of_none e s8 i40 rfl,
                dataBytes_cons, h42,
                dataBytes_cons, dataBytes_nil_of_none e s10 i4a rfl,
                dataBytes_cons, h4c,
                dataBytes_cons, dataBytes_nil_of_none e s12 i53 rfl,
                dataBytes_cons, dataBytes_nil_of_none e s13 i56 rfl,
                dataBytes_cons, dataBytes_nil_of_none e s14 i5a rfl,
                dataBytes_cons, dataBytes_nil_of_none e s15 i5e rfl,
                dataBytes_cons, dataBytes_nil_of_none e s16 i62 rfl,
                dataBytes_nil_of_none e s17 i65 rfl]
            simp [List.filter_append]
          have hmid_writes : dataBytes e true [(s8, i40), (s9, i42), (s10, i4a), (s11, i4c),
                (s12, i53), (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] = [] := by
            rw [dataBytes_cons, dataBytes_write_nil_of_none e s8 i40 rfl,
                dataBytes_cons, dataBytes_write_nil_of_read e s9 i42 _ (dataAccesses_cmp_mi _ _ _ _ _),
                dataBytes_cons, dataBytes_write_nil_of_none e s10 i4a rfl,
                dataBytes_cons, dataBytes_write_nil_of_read e s11 i4c _ (dataAccesses_mov_rm _ _ _ _ _),
                dataBytes_cons, dataBytes_write_nil_of_none e s12 i53 rfl,
                dataBytes_cons, dataBytes_write_nil_of_none e s13 i56 rfl,
                dataBytes_cons, dataBytes_write_nil_of_none e s14 i5a rfl,
                dataBytes_cons, dataBytes_write_nil_of_none e s15 i5e rfl,
                dataBytes_cons, dataBytes_write_nil_of_none e s16 i62 rfl,
                dataBytes_write_nil_of_none e s17 i65 rfl]; rfl
          by_cases hfit_lim : p + saturatingSub1 (p / 1024) < 2 ^ 64
          · -- Fall through at 0x65 -> 0x67: xor eax, eax; ret
            have hev65 : Cc.eval .b s17.flags = false := by
              simp [Cc.eval, hs17_cf']; omega
            obtain ⟨s18, hs18_eq⟩ : ∃ s18 : Cpu, s18 = X86.step i65 s17 := ⟨_, rfl⟩
            obtain ⟨hs18_live, hs18_mem, hs18_rip, hs18_df, hs18_oth⟩ :=
              step_jcc_fall .b 0x9#64 2 s17 s18 hs17_live hev65 hs18_eq
            have hs18_rip' : s18.rip = e.base + 0x67#64 := by rw [hs18_rip, hs17_rip', BitVec.add_assoc]; rfl
            have hs18_mem_s : s18.mem = s.mem := hs18_mem.trans hs17_mem_s
            obtain ⟨s19, hs19_eq⟩ : ∃ s19 : Cpu, s19 = X86.step i67 s18 := ⟨_, rfl⟩
            obtain ⟨hs19_live, hs19_mem, hs19_rip, hs19_df, hs19_rax, hs19_oth⟩ :=
              step_xor_d_self .rax 2 s18 s19 hs18_live hs19_eq
            have hs19_rip' : s19.rip = e.base + 0x69#64 := by rw [hs19_rip, hs18_rip', BitVec.add_assoc]; rfl
            have hs19_mem_s : s19.mem = s.mem := hs19_mem.trans hs18_mem_s
            obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i69 s19 := ⟨_, rfl⟩
            have hrsp_s18 : s18.regs.get .rsp = e.cpu.regs.get .rsp := (hs18_oth .rsp).trans hpre_rsp17
            have hrsp_s19 : s19.regs.get .rsp = e.cpu.regs.get .rsp := (hs19_oth .rsp (by decide)).trans hrsp_s18
            have hcan_ret : canonical (s19.mem.readSize .q (s19.regs.get .rsp)) = true := by
              rw [hs19_mem_s, hmem, hrsp_s19]; exact hrsp_can
            obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_df, hf_oth⟩ :=
              step_ret_inst s19 f hs19_live hcan_ret hf_eq
            have hf67 : e.fetch s18 = some i67 := hfetch 0x67 i67 rfl (by decide) (by decide) s18 hs18_mem_s hs18_rip'
            have hf69 : e.fetch s19 = some i69 := hfetch 0x69 i69 rfl (by decide) (by decide) s19 hs19_mem_s hs19_rip'
            let tr := [(s.rip, i19), (s1.rip, i1d), (s2.rip, i21), (s3.rip, i23),
              (s4.rip, i2a a.preset), (s5.rip, i31), (s6.rip, i38), (s7.rip, i3c),
              (s8.rip, i40), (s9.rip, i42), (s10.rip, i4a), (s11.rip, i4c),
              (s12.rip, i53), (s13.rip, i56), (s14.rip, i5a), (s15.rip, i5e),
              (s16.rip, i62), (s17.rip, i65), (s18.rip, i67), (s19.rip, i69)]
            have hrun : Run e.fetch s tr f :=
              run_cons hlive hf19 rfl hs1_eq (run_cons hs1_live hf1d rfl hs2_eq
                (run_cons hs2_live hf21 rfl hs3_eq (run_cons hs3_live hf23 rfl hs4_eq
                  (run_cons hs4_live hf2a rfl hs5_eq (run_cons hs5_live hf31 rfl hs6_eq
                    (run_cons hs6_live hf38 rfl hs7_eq (run_cons hs7_live hf3c rfl hs8_eq
                      (run_cons hs8_live hf40 rfl hs9_eq (run_cons hs9_live hf42 rfl hs10_eq
                        (run_cons hs10_live hf4a rfl hs11_eq (run_cons hs11_live hf4c rfl hs12_eq
                          (run_cons hs12_live hf53 rfl hs13_eq (run_cons hs13_live hf56 rfl hs14_eq
                            (run_cons hs14_live hf5a rfl hs15_eq (run_cons hs15_live hf5e rfl hs16_eq
                              (run_cons hs16_live hf62 rfl hs17_eq (run_cons hs17_live hf65 rfl hs18_eq
                                (run_cons hs18_live hf67 rfl hs19_eq (run_cons hs19_live hf69 rfl hf_eq
                                  (.nil f))))))))))))))))))))
            have hcl : closes 0 tr = true := by simp only [tr, closes, isReturn, isCall]; rfl
            have hobs_eq : observe s (tr.map Prod.snd) =
                [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                 (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                 (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                 (s15, i5e), (s16, i62), (s17, i65), (s18, i67), (s19, i69)] := by
              dsimp only [tr, List.map]
              rw [observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq,
                  observe_step hs4_eq, observe_step hs5_eq, observe_step hs6_eq,
                  observe_step hs7_eq, observe_step hs8_eq, observe_step hs9_eq,
                  observe_step hs10_eq, observe_step hs11_eq, observe_step hs12_eq,
                  observe_step hs13_eq, observe_step hs14_eq, observe_step hs15_eq,
                  observe_step hs16_eq, observe_step hs17_eq, observe_step hs18_eq,
                  observe_step hs19_eq, observe_step hf_eq]; rfl
            refine ⟨f, tr, hrun, hcl, hf_mem.trans (hs19_mem_s.trans hmem), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [tr, loopSteps, hpar_none, hpp, hv]⟩
            · rw [hf_rip, hs19_mem_s, hmem, hrsp_s19]
            · rw [hf_rsp, hrsp_s19]
            · rw [hf_df, hs19_df, hs18_df, hs17_df']
            · intro g hg
              rw [hf_oth g (mem_calleeSaved_ne_rsp hg), hs19_oth g (mem_calleeSaved_ne_rax hg),
                  hs18_oth g]
              exact hs17_cs g hg
            · rw [hf_oth .rax (by decide), hs19_rax]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, hfit_lim, Status.OK]
            · intro limit hlim
              simp only [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, hfit_lim,
                ↓reduceIte, Except.ok.injEq] at hlim
              subst hlim
              rw [hf_oth .rdx (by decide), hs19_oth .rdx (by decide), hs18_oth .rdx, hs17_rdx']
            · intro x hx
              rw [hobs_eq] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · rw [hobs_eq,
                  show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                      (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                      (s15, i5e), (s16, i62), (s17, i65), (s18, i67), (s19, i69)] =
                    [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c)] ++
                    ([(s8, i40), (s9, i42), (s10, i4a), (s11, i4c), (s12, i53),
                      (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] ++
                    [(s18, i67), (s19, i69)]) from rfl,
                  dataBytes_append, hpre_reads, dataBytes_append, hmid_reads,
                  dataBytes_cons, dataBytes_nil_of_none e s18 i67 rfl,
                  (ret_dataBytes e s19 i69 rfl hbound hrsp_s19).1]
              simp only [loopRawReads, hpar_none, hpp, hv, ↓reduceIte, List.filter_append, List.append_assoc, List.append_nil]
            · rw [hobs_eq,
                  show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                      (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                      (s15, i5e), (s16, i62), (s17, i65), (s18, i67), (s19, i69)] =
                    [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c)] ++
                    ([(s8, i40), (s9, i42), (s10, i4a), (s11, i4c), (s12, i53),
                      (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] ++
                    [(s18, i67), (s19, i69)]) from rfl,
                  dataBytes_append, hpre_writes, dataBytes_append, hmid_writes,
                  dataBytes_cons, dataBytes_write_nil_of_none e s18 i67 rfl,
                  (ret_dataBytes e s19 i69 rfl hbound hrsp_s19).2]; rfl
            · intro x hx
              rw [hobs_eq] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hrsp
              · exact hpre_rsp1
              · exact hpre_rsp2
              · exact hpre_rsp3
              · exact hpre_rsp4
              · exact hpre_rsp5
              · exact hpre_rsp6
              · exact hpre_rsp7
              · exact hpre_rsp8
              · exact hs9_rsp'
              · exact hpre_rsp10
              · exact hpre_rsp11
              · exact hpre_rsp12
              · exact hpre_rsp13
              · exact hpre_rsp14
              · exact hpre_rsp15
              · exact hpre_rsp16
              · exact hpre_rsp17
              · exact hrsp_s18
              · exact hrsp_s19
          · -- Overflow taken at 0x65 -> 0x70: mov $4, %eax; ret
            have hev65 : Cc.eval .b s17.flags = true := by
              simp [Cc.eval, hs17_cf']; omega
            have hcan70 : canonical (s17.rip + 2#64 + 0x9#64) = true := by
              rw [hs17_rip', BitVec.add_assoc, BitVec.add_assoc]
              rw [show (0x65#64 : Val) + (2#64 + 0x9#64) = 0x70#64 from rfl]
              exact bytesLoaded_canonical_at hload_s 0x70 (by rw [presetBytes_size]; decide)
            obtain ⟨s18, hs18_eq⟩ : ∃ s18 : Cpu, s18 = X86.step i65 s17 := ⟨_, rfl⟩
            obtain ⟨hs18_live, hs18_mem, hs18_rip, hs18_df, hs18_oth⟩ :=
              step_jcc_taken .b 0x9#64 2 s17 s18 hs17_live hev65 hcan70 hs18_eq
            have hs18_rip' : s18.rip = e.base + 0x70#64 := by rw [hs18_rip, hs17_rip', BitVec.add_assoc, BitVec.add_assoc]; rfl
            have hs18_mem_s : s18.mem = s.mem := hs18_mem.trans hs17_mem_s
            obtain ⟨s19, hs19_eq⟩ : ∃ s19 : Cpu, s19 = X86.step i70 s18 := ⟨_, rfl⟩
            obtain ⟨hs19_live, hs19_mem, hs19_rip, hs19_df, hs19_rax, hs19_oth⟩ :=
              step_mov_d_imm .rax 4#64 5 s18 s19 hs18_live hs19_eq
            have hs19_rip' : s19.rip = e.base + 0x75#64 := by rw [hs19_rip, hs18_rip', BitVec.add_assoc]; rfl
            have hs19_mem_s : s19.mem = s.mem := hs19_mem.trans hs18_mem_s
            obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i75 s19 := ⟨_, rfl⟩
            have hrsp_s18 : s18.regs.get .rsp = e.cpu.regs.get .rsp := (hs18_oth .rsp).trans hpre_rsp17
            have hrsp_s19 : s19.regs.get .rsp = e.cpu.regs.get .rsp := (hs19_oth .rsp (by decide)).trans hrsp_s18
            have hcan_ret : canonical (s19.mem.readSize .q (s19.regs.get .rsp)) = true := by
              rw [hs19_mem_s, hmem, hrsp_s19]; exact hrsp_can
            obtain ⟨hf_live, hf_mem, hf_rip, hf_rsp, hf_df, hf_oth⟩ :=
              step_ret_inst s19 f hs19_live hcan_ret hf_eq
            have hf70 : e.fetch s18 = some i70 := hfetch 0x70 i70 rfl (by decide) (by decide) s18 hs18_mem_s hs18_rip'
            have hf75 : e.fetch s19 = some i75 := hfetch 0x75 i75 rfl (by decide) (by decide) s19 hs19_mem_s hs19_rip'
            let tr := [(s.rip, i19), (s1.rip, i1d), (s2.rip, i21), (s3.rip, i23),
              (s4.rip, i2a a.preset), (s5.rip, i31), (s6.rip, i38), (s7.rip, i3c),
              (s8.rip, i40), (s9.rip, i42), (s10.rip, i4a), (s11.rip, i4c),
              (s12.rip, i53), (s13.rip, i56), (s14.rip, i5a), (s15.rip, i5e),
              (s16.rip, i62), (s17.rip, i65), (s18.rip, i70), (s19.rip, i75)]
            have hrun : Run e.fetch s tr f :=
              run_cons hlive hf19 rfl hs1_eq (run_cons hs1_live hf1d rfl hs2_eq
                (run_cons hs2_live hf21 rfl hs3_eq (run_cons hs3_live hf23 rfl hs4_eq
                  (run_cons hs4_live hf2a rfl hs5_eq (run_cons hs5_live hf31 rfl hs6_eq
                    (run_cons hs6_live hf38 rfl hs7_eq (run_cons hs7_live hf3c rfl hs8_eq
                      (run_cons hs8_live hf40 rfl hs9_eq (run_cons hs9_live hf42 rfl hs10_eq
                        (run_cons hs10_live hf4a rfl hs11_eq (run_cons hs11_live hf4c rfl hs12_eq
                          (run_cons hs12_live hf53 rfl hs13_eq (run_cons hs13_live hf56 rfl hs14_eq
                            (run_cons hs14_live hf5a rfl hs15_eq (run_cons hs15_live hf5e rfl hs16_eq
                              (run_cons hs16_live hf62 rfl hs17_eq (run_cons hs17_live hf65 rfl hs18_eq
                                (run_cons hs18_live hf70 rfl hs19_eq (run_cons hs19_live hf75 rfl hf_eq
                                  (.nil f))))))))))))))))))))
            have hcl : closes 0 tr = true := by simp only [tr, closes, isReturn, isCall]; rfl
            have hobs_eq : observe s (tr.map Prod.snd) =
                [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                 (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                 (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                 (s15, i5e), (s16, i62), (s17, i65), (s18, i70), (s19, i75)] := by
              dsimp only [tr, List.map]
              rw [observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq,
                  observe_step hs4_eq, observe_step hs5_eq, observe_step hs6_eq,
                  observe_step hs7_eq, observe_step hs8_eq, observe_step hs9_eq,
                  observe_step hs10_eq, observe_step hs11_eq, observe_step hs12_eq,
                  observe_step hs13_eq, observe_step hs14_eq, observe_step hs15_eq,
                  observe_step hs16_eq, observe_step hs17_eq, observe_step hs18_eq,
                  observe_step hs19_eq, observe_step hf_eq]; rfl
            refine ⟨f, tr, hrun, hcl, hf_mem.trans (hs19_mem_s.trans hmem), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [tr, loopSteps, hpar_none, hpp, hv]⟩
            · rw [hf_rip, hs19_mem_s, hmem, hrsp_s19]
            · rw [hf_rsp, hrsp_s19]
            · rw [hf_df, hs19_df, hs18_df, hs17_df']
            · intro g hg
              rw [hf_oth g (mem_calleeSaved_ne_rsp hg), hs19_oth g (mem_calleeSaved_ne_rax hg),
                  hs18_oth g]
              exact hs17_cs g hg
            · rw [hf_oth .rax (by decide), hs19_rax]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, hfit_lim,
                Status.INVALID_OVERFLOW, Value.trunc]
              decide
            · intro limit hlim
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, hfit_lim] at hlim
            · intro x hx
              rw [hobs_eq] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · rw [hobs_eq,
                  show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                      (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                      (s15, i5e), (s16, i62), (s17, i65), (s18, i70), (s19, i75)] =
                    [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c)] ++
                    ([(s8, i40), (s9, i42), (s10, i4a), (s11, i4c), (s12, i53),
                      (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] ++
                    [(s18, i70), (s19, i75)]) from rfl,
                  dataBytes_append, hpre_reads, dataBytes_append, hmid_reads,
                  dataBytes_cons, dataBytes_nil_of_none e s18 i70 rfl,
                  (ret_dataBytes e s19 i75 rfl hbound hrsp_s19).1]
              simp only [loopRawReads, hpar_none, hpp, hv, ↓reduceIte, List.filter_append, List.append_assoc, List.append_nil]
            · rw [hobs_eq,
                  show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c), (s8, i40), (s9, i42),
                      (s10, i4a), (s11, i4c), (s12, i53), (s13, i56), (s14, i5a),
                      (s15, i5e), (s16, i62), (s17, i65), (s18, i70), (s19, i75)] =
                    [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                      (s5, i31), (s6, i38), (s7, i3c)] ++
                    ([(s8, i40), (s9, i42), (s10, i4a), (s11, i4c), (s12, i53),
                      (s13, i56), (s14, i5a), (s15, i5e), (s16, i62), (s17, i65)] ++
                    [(s18, i70), (s19, i75)]) from rfl,
                  dataBytes_append, hpre_writes, dataBytes_append, hmid_writes,
                  dataBytes_cons, dataBytes_write_nil_of_none e s18 i70 rfl,
                  (ret_dataBytes e s19 i75 rfl hbound hrsp_s19).2]; rfl
            · intro x hx
              rw [hobs_eq] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hrsp
              · exact hpre_rsp1
              · exact hpre_rsp2
              · exact hpre_rsp3
              · exact hpre_rsp4
              · exact hpre_rsp5
              · exact hpre_rsp6
              · exact hpre_rsp7
              · exact hpre_rsp8
              · exact hs9_rsp'
              · exact hpre_rsp10
              · exact hpre_rsp11
              · exact hpre_rsp12
              · exact hpre_rsp13
              · exact hpre_rsp14
              · exact hpre_rsp15
              · exact hpre_rsp16
              · exact hpre_rsp17
              · exact hrsp_s18
              · exact hrsp_s19
      · -- Taken at 0x40 -> 0x19: continue loop at par < cur
        have hev40 : Cc.eval .ne s8.flags = true := by simp [Cc.eval, hpp_zf, hpp]
        have hcan19 : canonical (s8.rip + 2#64 + 0xffffffffffffffd7#64) = true := by
          rw [hs8_rip', BitVec.add_assoc, BitVec.add_assoc,
              show (0x40#64 : Val) + (2#64 + 0xffffffffffffffd7#64) = 0x19#64 from by decide]
          exact bytesLoaded_canonical_at hload_s 0x19 (by rw [presetBytes_size]; decide)
        obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i40 s8 := ⟨_, rfl⟩
        obtain ⟨hs9_live, hs9_mem, hs9_rip, hs9_df, hs9_oth⟩ :=
          step_jcc_taken .ne 0xffffffffffffffd7#64 2 s8 s9 hs8_live hev40 hcan19 hs9_eq
        have hs9_rip' : s9.rip = e.base + 0x19#64 := by
          rw [hs9_rip, hs8_rip', BitVec.add_assoc, BitVec.add_assoc,
              show (0x40#64 : Val) + (2#64 + 0xffffffffffffffd7#64) = 0x19#64 from by decide]
        have hs9_mem' : s9.mem = e.cpu.mem := hs9_mem.trans hs8_mem'
        have hs9_rcx' : s9.regs.get .rcx = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
          rw [hs9_oth .rcx, hs8_rcx']
        have hs9_rdx' : s9.regs.get .rdx = BitVec.ofNat 64 bid := by rw [hs9_oth .rdx, hs8_rdx']
        have hs9_rsp' : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_oth .rsp, hpre_rsp8]
        have hs9_df' : s9.flags.df = false := by rw [hs9_df, hs8_df']
        have hs9_rdi' : s9.regs.get .rdi = addr a.store := by rw [hs9_oth .rdi, hs8_rdi']
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs9_oth g]; exact hs8_cs g hg
        obtain ⟨f, trRest, hrunRest, hclRest, hf_mem, hf_rip, hf_rsp, hf_df, hf_cs,
            hf_rax, hf_rdx, hf_nocall, hf_dr, hf_dw, hf_rsp_all, hf_len⟩ :=
          ih (nodeParent a.preset m a cur) hpar_lt hpar_cnt s9 bid hs9_live hs9_mem' hs9_rip'
            hs9_df' hs9_rdi' hs9_rcx' hs9_rdx' hs9_rsp' hs9_cs
        let trPre := [(s.rip, i19), (s1.rip, i1d), (s2.rip, i21), (s3.rip, i23),
          (s4.rip, i2a a.preset), (s5.rip, i31), (s6.rip, i38), (s7.rip, i3c), (s8.rip, i40)]
        let tr := trPre ++ trRest
        have hrun : Run e.fetch s tr f :=
          run_cons hlive hf19 rfl hs1_eq (run_cons hs1_live hf1d rfl hs2_eq
            (run_cons hs2_live hf21 rfl hs3_eq (run_cons hs3_live hf23 rfl hs4_eq
              (run_cons hs4_live hf2a rfl hs5_eq (run_cons hs5_live hf31 rfl hs6_eq
                (run_cons hs6_live hf38 rfl hs7_eq (run_cons hs7_live hf3c rfl hs8_eq
                  (run_cons hs8_live hf40 rfl hs9_eq hrunRest))))))))
        have hcl : closes 0 tr = true := by
          simpa [tr, trPre, closes, isReturn, isCall] using hclRest
        have hobs_split : observe s (tr.map Prod.snd) =
            [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
             (s5, i31), (s6, i38), (s7, i3c), (s8, i40)] ++ observe s9 (trRest.map Prod.snd) := by
          dsimp only [tr, trPre]
          rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
              List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
              List.cons_append, List.cons_append, List.cons_append, List.cons_append,
              List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
              observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq,
              observe_step hs4_eq, observe_step hs5_eq, observe_step hs6_eq,
              observe_step hs7_eq, observe_step hs8_eq, observe_step hs9_eq]
          rfl
        have hpre9_reads : dataBytes e false [(s, i19), (s1, i1d), (s2, i21), (s3, i23),
              (s4, i2a a.preset), (s5, i31), (s6, i38), (s7, i3c), (s8, i40)] =
            (rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) ++
             rawAddrs (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) ++
             rawAddrs (a.store + STORE_BLOCKS_OFFSET)).filter (pubFilter e) := by
          rw [show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                  (s5, i31), (s6, i38), (s7, i3c), (s8, i40)] =
                [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                  (s5, i31), (s6, i38), (s7, i3c)] ++ [(s8, i40)] from rfl,
              dataBytes_append, hpre_reads, dataBytes_nil_of_none e s8 i40 rfl, List.append_nil]
        have hpre9_writes : dataBytes e true [(s, i19), (s1, i1d), (s2, i21), (s3, i23),
              (s4, i2a a.preset), (s5, i31), (s6, i38), (s7, i3c), (s8, i40)] = [] := by
          rw [show [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                  (s5, i31), (s6, i38), (s7, i3c), (s8, i40)] =
                [(s, i19), (s1, i1d), (s2, i21), (s3, i23), (s4, i2a a.preset),
                  (s5, i31), (s6, i38), (s7, i3c)] ++ [(s8, i40)] from rfl,
              dataBytes_append, hpre_writes, dataBytes_write_nil_of_none e s8 i40 rfl]; rfl
        have hfuel_walk : walkGasLimit m a bid cur (nodeParent a.preset m a cur) =
            walkGasLimit m a bid (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          walkGasLimit_fuel_ge hent _ hpar_cnt cur hpar_lt
        have hlr : loopRawReads m a cur (nodeParent a.preset m a cur) =
            loopRawReads m a (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          loopRawReads_fuel_ge hent _ hpar_cnt cur hpar_lt
        have hls : loopSteps m a cur (nodeParent a.preset m a cur) =
            loopSteps m a (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          loopSteps_fuel_ge hent _ hpar_cnt cur hpar_lt
        refine ⟨f, tr, hrun, hcl, hf_mem, hf_rip, hf_rsp, hf_df, hf_cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [walkGasLimit, hpar_none, hpp, hfuel_walk] using hf_rax
        · intro limit hlim
          simp only [walkGasLimit, hpar_none, hpp, ↓reduceIte, hfuel_walk] at hlim
          exact hf_rdx limit hlim
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hpre | hpost
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
            rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact hf_nocall x hpost
        · rw [hobs_split, dataBytes_append, hpre9_reads, hf_dr]
          simp only [loopRawReads, hpar_none, hpp, ↓reduceIte, hlr, List.filter_append, List.append_assoc]
        · rw [hobs_split, dataBytes_append, hpre9_writes, hf_dw]; rfl
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hpre | hpost
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
            rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · exact hpre_rsp1
            · exact hpre_rsp2
            · exact hpre_rsp3
            · exact hpre_rsp4
            · exact hpre_rsp5
            · exact hpre_rsp6
            · exact hpre_rsp7
            · exact hpre_rsp8
          · exact hf_rsp_all x hpost
        · simp [tr, trPre, hf_len, loopSteps, hpar_none, hpp, hls]; omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f ∧
      (∀ limit, expectedResult m a = .ok limit → f.regs.get .rdx = BitVec.ofNat 64 limit) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (expectedRawReads m a).filter (pubFilter e) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] ∧
      tr.length = expectedSteps m a := by
  rcases hvm with ⟨v, hv, hvp, himg⟩
  have hvar : v.preset = a.preset := hvp
  rcases himg with ⟨_, hfetch_eq, hload_e, hentry_off, _⟩
  have hvb : variantBytes v = presetBytes a.preset := by
    simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> (cases hp : a.preset <;> simp_all [variantBytes, presetBytes])
  have hfetch_eq' : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base := by
    rw [hfetch_eq, hvb, hvar]
  have hload_s : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hle := hadm.loaded
    rw [hload_e, hvb] at hle
    exact hle
  have hfetch : ∀ off i, instrAt a.preset off = some i →
      off + i.len ≤ 118 → off < 2 ^ 64 →
      ∀ s', s'.mem = e.cpu.mem → s'.rip = e.base + BitVec.ofNat 64 off →
        e.fetch s' = some i := by
    intro off i hinstr hfit hoff s' hs'mem hs'rip
    rw [hfetch_eq']
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s' off i
    · rw [hs'mem]; exact hload_s
    · exact hs'rip
    · exact hinstr
    · rw [presetBytes_size]; exact hfit
  have hlive := hadm.live
  have hrip : e.cpu.rip = e.base + 0x0#64 := by rw [hadm.pc, hentry_off]
  have hdf := hadm.direction
  have hrdi : e.cpu.regs.get .rdi = addr a.store := by
    have h := hadm.argValues 0 (by simp [argsList, GetMaxPayloadGasLimit.argsList])
    simpa [sysvArgRegs, argsList, GetMaxPayloadGasLimit.argsList, addr] using h
  have hrsi : e.cpu.regs.get .rsi = addr a.node := by
    have h := hadm.argValues 1 (by simp [argsList, GetMaxPayloadGasLimit.argsList])
    simpa [sysvArgRegs, argsList, GetMaxPayloadGasLimit.argsList, addr] using h
  have hfit_s : Fits a.store STORE_FIXED := hent.2.1
  have hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) := hent.2.2.2.2.1
  have hnode_lt : a.node < blocksCount m a := hent.2.2.2.2.2.1
  have hbo_read : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x108#64) =
      BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hrdi]
    have hadd : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
      unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
    rw [hadd]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hadm.memory (fits_bo hfit_s)
  -- Step 1: i00
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step (i00 a.preset) e.cpu := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_r11, hs1_oth⟩ :=
    step_imul_r11_rsi a.preset e.cpu s1 hlive hs1_eq
  have hs1_rip' : s1.rip = e.base + 0x7#64 := by rw [hs1_rip, hrip, BitVec.add_assoc]; rfl
  have hs1_rdi' : s1.regs.get .rdi = addr a.store := by rw [hs1_oth .rdi (by decide), hrdi]
  have hs1_bo' : s1.mem.readSize .q (s1.regs.get .rdi + 0x108#64) =
      BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hs1_mem, hs1_rdi', ← hrdi]; exact hbo_read
  -- Step 2: i07
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i07 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_r11, hs2_oth⟩ :=
    step_add_rm .r11 .rdi 0x108#64 7 s1 s2 hs1_live hs2_eq
  have hs2_rip' : s2.rip = e.base + 0xe#64 := by rw [hs2_rip, hs1_rip', BitVec.add_assoc]; rfl
  -- Step 3: i0e
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i0e s2 := ⟨_, rfl⟩
  obtain ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_rcx, hs3_oth⟩ :=
    step_lea_rcx_rdi_r11 s2 s3 hs2_live hs3_eq
  have hs3_rip' : s3.rip = e.base + 0x12#64 := by rw [hs3_rip, hs2_rip', BitVec.add_assoc]; rfl
  have hs3_rcx' : s3.regs.get .rcx = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs3_rcx, hs2_oth .rdi (by decide), hs1_rdi', hs2_r11, hs1_bo', hs1_r11, hrsi]
    exact nodePtr_eq hfit_s hfit_b (blocksPartOffset_lt m a) hnode_lt
  -- Step 4: i12
  let bid := nodeGasLimit a.preset m a a.node
  have hs3_mem' : s3.mem = e.cpu.mem := hs3_mem.trans (hs2_mem.trans hs1_mem)
  have hgl_read : s3.mem.readSize .q (s3.regs.get .rcx + 0x118#64) = BitVec.ofNat 64 bid := by
    rw [hs3_mem', hs3_rcx']
    have hadd : addr (blockNodeAddr a.preset m a a.node) + 0x118#64 =
        addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT) := by
      unfold addr BLOCK_NODE_GAS_LIMIT; rw [← BitVec.ofNat_add]
    rw [hadd]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hadm.memory
      (fits_node_field hfit_b hnode_lt (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide))
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i12 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_rdx, hs4_oth⟩ :=
    step_mov_rm .rdx .rcx 0x118#64 7 s3 s4 hs3_live hs4_eq
  have hs4_rip' : s4.rip = e.base + 0x19#64 := by rw [hs4_rip, hs3_rip', BitVec.add_assoc]; rfl
  have hs4_mem' : s4.mem = e.cpu.mem := hs4_mem.trans hs3_mem'
  have hs4_df' : s4.flags.df = false := by rw [hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  have hs4_rdi' : s4.regs.get .rdi = addr a.store := by
    rw [hs4_oth .rdi (by decide), hs3_oth .rdi (by decide), hs2_oth .rdi (by decide), hs1_rdi']
  have hs4_rcx' : s4.regs.get .rcx = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs4_oth .rcx (by decide), hs3_rcx']
  have hs4_rdx' : s4.regs.get .rdx = BitVec.ofNat 64 bid := by rw [hs4_rdx, hgl_read]
  have hs4_rsp' : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2_oth .rsp (by decide),
        hs1_oth .rsp (by decide)]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    rw [hs4_oth g (mem_calleeSaved_ne_rdx hg), hs3_oth g (mem_calleeSaved_ne_rcx hg),
        hs2_oth g (mem_calleeSaved_ne_r11 hg), hs1_oth g (mem_calleeSaved_ne_r11 hg)]
  obtain ⟨f, trRest, hrunRest, hclRest, hf_mem, hf_rip, hf_rsp, hf_df, hf_cs,
      hf_rax, hf_rdx, hf_nocall, hf_dr, hf_dw, hf_rsp_all, hf_len⟩ :=
    eval_loop e m a hent hfetch_eq' hload_s hadm.memory hadm.returnCanonical hbound a.node hnode_lt s4 bid
      hs4_live hs4_mem' hs4_rip' hs4_df' hs4_rdi' hs4_rcx' hs4_rdx' hs4_rsp' hs4_cs
  have hf00 : e.fetch e.cpu = some (i00 a.preset) :=
    hfetch 0x0 (i00 a.preset) rfl (by cases a.preset <;> decide) (by decide) e.cpu rfl hrip
  have hf07 : e.fetch s1 = some i07 := hfetch 0x7 i07 rfl (by decide) (by decide) s1 hs1_mem hs1_rip'
  have hf0e : e.fetch s2 = some i0e := hfetch 0xe i0e rfl (by decide) (by decide) s2 (hs2_mem.trans hs1_mem) hs2_rip'
  have hf12 : e.fetch s3 = some i12 := hfetch 0x12 i12 rfl (by decide) (by decide) s3 hs3_mem' hs3_rip'
  let trPre := [(e.cpu.rip, i00 a.preset), (s1.rip, i07), (s2.rip, i0e), (s3.rip, i12)]
  let tr := trPre ++ trRest
  have hrun : Run e.fetch e.cpu tr f :=
    run_cons hlive hf00 rfl hs1_eq (run_cons hs1_live hf07 rfl hs2_eq
      (run_cons hs2_live hf0e rfl hs3_eq (run_cons hs3_live hf12 rfl hs4_eq hrunRest)))
  have hcl : closes 0 tr = true := by
    simpa [tr, trPre, closes, isReturn, isCall] using hclRest
  have hobs_split : observe e.cpu (tr.map Prod.snd) =
      [(e.cpu, i00 a.preset), (s1, i07), (s2, i0e), (s3, i12)] ++ observe s4 (trRest.map Prod.snd) := by
    dsimp only [tr, trPre]
    rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
        List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        observe_step hs1_eq, observe_step hs2_eq, observe_step hs3_eq, observe_step hs4_eq]
    rfl
  have hpre_reads : dataBytes e false [(e.cpu, i00 a.preset), (s1, i07), (s2, i0e), (s3, i12)] =
      (rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
       rawAddrs (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT)).filter (pubFilter e) := by
    have h07 : dataBytes e false [(s1, i07)] =
        (rawAddrs (a.store + STORE_BLOCKS_OFFSET)).filter (pubFilter e) := by
      apply dataBytes_single_read
      rw [dataAccesses_add_rm, hs1_rdi']
      have : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
        unfold addr STORE_BLOCKS_OFFSET; rw [← BitVec.ofNat_add]
      rw [this]
    have h12 : dataBytes e false [(s3, i12)] =
        (rawAddrs (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT)).filter (pubFilter e) := by
      apply dataBytes_single_read
      rw [dataAccesses_mov_rm, hs3_rcx']
      have : addr (blockNodeAddr a.preset m a a.node) + 0x118#64 =
          addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT) := by
        unfold addr BLOCK_NODE_GAS_LIMIT; rw [← BitVec.ofNat_add]
      rw [this]
    rw [dataBytes_cons, dataBytes_nil_of_none e e.cpu (i00 a.preset) (by cases a.preset <;> rfl),
        dataBytes_cons, h07,
        dataBytes_cons, dataBytes_nil_of_none e s2 i0e rfl, h12,
        List.filter_append]; simp only [List.nil_append]
  have hpre_writes : dataBytes e true [(e.cpu, i00 a.preset), (s1, i07), (s2, i0e), (s3, i12)] = [] := by
    rw [dataBytes_cons, dataBytes_write_nil_of_none e e.cpu (i00 a.preset) (by cases a.preset <;> rfl),
        dataBytes_cons, dataBytes_write_nil_of_read e s1 i07 _ (dataAccesses_add_rm _ _ _ _ _),
        dataBytes_cons, dataBytes_write_nil_of_none e s2 i0e rfl,
        dataBytes_write_nil_of_read e s3 i12 _ (dataAccesses_mov_rm _ _ _ _ _)]; rfl
  have hreads_eq : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
      (expectedRawReads m a).filter (pubFilter e) := by
    rw [hobs_split, dataBytes_append, hpre_reads, hf_dr]
    unfold expectedRawReads
    dsimp only
    simp only [List.filter_append, List.append_assoc]
  have hwrites_eq : dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
    rw [hobs_split, dataBytes_append, hpre_writes, hf_dw]; rfl
  have hnocall : ∀ x ∈ observe e.cpu (tr.map Prod.snd), isCall x.2 = false := by
    intro x hx
    rw [hobs_split, List.mem_append] at hx
    rcases hx with hpre | hpost
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl <;> rfl
    · exact hf_nocall x hpost
  have hstack_le : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8 := by
    apply stackUse_le_of_all
    intro x hx
    have hxrsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hobs_split, List.mem_append] at hx
      rcases hx with hpre | hpost
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl | rfl | rfl
        · rfl
        · exact hs1_oth .rsp (by decide)
        · rw [hs2_oth .rsp (by decide), hs1_oth .rsp (by decide)]
        · rw [hs3_oth .rsp (by decide), hs2_oth .rsp (by decide), hs1_oth .rsp (by decide)]
      · exact hf_rsp_all x hpost
    rw [hxrsp]
    have hsub : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by bv_omega
    rw [hsub]; exact Nat.le_refl _
  have hlen_eq : tr.length = expectedSteps m a := by
    dsimp only [tr, trPre, expectedSteps]
    rw [List.length_append, hf_len]
    rfl
  have hreads_adm : ∀ p ∈ (project e f tr).reads, spec.readable m a p := by
    intro p hp
    simp only [project] at hp
    have hmem_reads : p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)) := hp
    rw [hreads_eq, List.mem_filter] at hmem_reads
    have hraw := hmem_reads.1
    have hlr_read : ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
        ∀ q ∈ loopRawReads m a fuel cur, spec.readable m a q := by
      intro cur
      induction cur using Nat.strongRecOn with
      | ind cur ihc =>
        intro hcur fuel hfuel q hq
        cases fuel with
        | zero => omega
        | succ k =>
          unfold loopRawReads at hq
          simp only [List.mem_append] at hq
          rcases hq with hpar | hrest
          · exact Or.inr (within_node_field hfit_b hcur
              (by cases a.preset <;> unfold BLOCK_NODE_PARENT blockNodeSize <;> decide)
              (rawAddrs_within (fits_node_field hfit_b hcur
                (by cases a.preset <;> unfold BLOCK_NODE_PARENT blockNodeSize <;> decide)) hpar))
          · by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
            · simp [hpar_none] at hrest
            · simp only [hpar_none, ↓reduceIte, List.mem_append] at hrest
              have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
              have hpar_cnt := Nat.lt_trans hpar_lt hcur
              rcases hrest with ((hpp_mem | hbo_mem) | htail)
              · exact Or.inr (within_node_field hfit_b hcur
                  (by cases a.preset <;> unfold BLOCK_NODE_PARENT_PAYLOAD blockNodeSize <;> decide)
                  (rawAddrs_within (fits_node_field hfit_b hcur
                    (by cases a.preset <;> unfold BLOCK_NODE_PARENT_PAYLOAD blockNodeSize <;> decide)) hpp_mem))
              · exact Or.inl (within_bo hfit_s (rawAddrs_within (fits_bo hfit_s) hbo_mem))
              · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
                · simp only [hpp, ↓reduceIte, List.mem_append] at htail
                  rcases htail with hver_mem | hgl_mem
                  · exact Or.inr (within_node_field hfit_b hpar_cnt
                      (by cases a.preset <;> unfold BLOCK_NODE_PAYLOAD_VERIFIED blockNodeSize <;> decide)
                      (rawAddrs_within (fits_node_field hfit_b hpar_cnt
                        (by cases a.preset <;> unfold BLOCK_NODE_PAYLOAD_VERIFIED blockNodeSize <;> decide)) hver_mem))
                  · by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
                    · simp [hv] at hgl_mem
                    · simp only [hv, ↓reduceIte] at hgl_mem
                      exact Or.inr (within_node_field hfit_b hpar_cnt
                        (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide)
                        (rawAddrs_within (fits_node_field hfit_b hpar_cnt
                          (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide)) hgl_mem))
                · simp only [hpp, ↓reduceIte] at htail
                  exact ihc _ hpar_lt hpar_cnt k (by omega) q htail
    unfold expectedRawReads at hraw
    simp only [List.mem_append] at hraw
    rcases hraw with ((hbo_mem | hgl_mem) | hloop_mem)
    · exact Or.inl (within_bo hfit_s (rawAddrs_within (fits_bo hfit_s) hbo_mem))
    · exact Or.inr (within_node_field hfit_b hnode_lt
        (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide)
        (rawAddrs_within (fits_node_field hfit_b hnode_lt
          (by cases a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide)) hgl_mem))
    · exact hlr_read a.node hnode_lt (a.node + 1) (Nat.lt_succ_self _) p hloop_mem
  refine ⟨f, tr, hrun, hcl, ?_, ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩, hf_rdx, hreads_eq, hwrites_eq, hlen_eq⟩
  · refine
      { result := ⟨fun p => by change f.mem.read p = m p; rw [hf_mem, hadm.memory p], by
          change (f.regs.get .rax).toNat = expectedStatus m a
          unfold expectedStatus expectedResult
          rw [show bid = nodeGasLimit a.preset m a a.node from rfl] at hf_rax
          generalize walkGasLimit m a (nodeGasLimit a.preset m a a.node) (a.node + 1) a.node = res at hf_rax ⊢
          cases res <;> exact hf_rax⟩
        writes := fun p hp => by
          change p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)) at hp
          rw [hwrites_eq] at hp; cases hp
        reads := fun p hp => Or.inl (hreads_adm p hp)
        unchanged := fun p _ _ _ => by change f.mem.read p = m p; rw [hf_mem, hadm.memory p]
        rollback := fun _ p _ => by change f.mem.read p = m p; rw [hf_mem, hadm.memory p]
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          have hnil := calls_eq_nil_of_no_call e (observe e.cpu (tr.map Prod.snd)) hnocall
          rw [show (project e f tr).calls = calls e (observe e.cpu (tr.map Prod.snd)) from rfl] at hc
          rw [hnil] at hc
          cases hc
        stack := by
          change stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ spec.stackBound .x86_64 m a
          rw [show spec.stackBound .x86_64 m a = 8 from rfl]
          exact hstack_le
        steps := by change tr.length ≤ stepBound m a; rw [hlen_eq]; exact expectedSteps_le m a hent
        effects := rfl }

theorem return_limit :
    ∀ e m a f run limit, spec.entry m a → machine.admissible e m a →
      machine.exec e f run → expectedResult m a = .ok limit →
      f.regs.get .rdx = BitVec.ofNat 64 limit := by
  intro e m a f run limit hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩ hexec hok
  obtain ⟨f0, tr0, hrun0, hcl0, _, _, hlim0, _⟩ :=
    eval_fn e m a hent hfix hadm hbound hvm
  rcases hexec with ⟨tr', hrun', hcl', _⟩
  obtain ⟨_, hf⟩ := closes_unique hrun' hcl' hrun0 hcl0
  rw [hf]
  exact hlim0 limit hok

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f0, tr0, hrun0, hcl0, hguar0, hret0, _⟩ :=
    eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f0, project e f0 tr0, tr0, hrun0, hcl0, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hcl', hproj'⟩
  obtain ⟨htr, hf⟩ := closes_unique hrun' hcl' hrun0 hcl0
  rw [hproj', htr, hf]
  exact ⟨hguar0, hret0⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩
    ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f0₁, tr0₁, hrun0₁, hcl0₁, hguar0₁, _, _, hreads₁, hwrites₁, hlen₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f0₂, tr0₂, hrun0₂, hcl0₂, hguar0₂, _, _, hreads₂, hwrites₂, hlen₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr₁, hrun₁, hcl₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hrun₂, hcl₂, hproj₂⟩
  obtain ⟨htr₁, hf₁⟩ := closes_unique hrun₁ hcl₁ hrun0₁ hcl0₁
  obtain ⟨htr₂, hf₂⟩ := closes_unique hrun₂ hcl₂ hrun0₂ hcl0₂
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp id
  have hpf : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  have hrr : expectedRawReads m₁ a = expectedRawReads m₂ a :=
    (expectedRawReads_congr hent1 hagree).symm
  have hst : expectedSteps m₁ a = expectedSteps m₂ a :=
    (expectedSteps_congr hent1 hagree).symm
  have hcalls₁ := hguar0₁.calls
  have hcalls₂ := hguar0₂.calls
  have hcnil₁ : r₁.calls = [] := by
    rw [hproj₁, htr₁, hf₁]
    cases hcs : (project e₁ f0₁ tr0₁).calls with
    | nil => rfl
    | cons c cs => exact absurd (hcalls₁ c (by simp [hcs])) (by simp [GetMaxPayloadGasLimit.spec])
  have hcnil₂ : r₂.calls = [] := by
    rw [hproj₂, htr₂, hf₂]
    cases hcs : (project e₂ f0₂ tr0₂).calls with
    | nil => rfl
    | cons c cs => exact absurd (hcalls₂ c (by simp [hcs])) (by simp [GetMaxPayloadGasLimit.spec])
  have heff₁ : r₁.effects = [] := by rw [hproj₁]; rfl
  have heff₂ : r₂.effects = [] := by rw [hproj₂]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj₁, hproj₂, htr₁, htr₂]
    change dataBytes e₁ false (observe e₁.cpu (tr0₁.map Prod.snd)) =
      dataBytes e₂ false (observe e₂.cpu (tr0₂.map Prod.snd))
    rw [hreads₁, hreads₂, hpf, hrr]
  · rw [hproj₁, hproj₂, htr₁, htr₂]
    change dataBytes e₁ true (observe e₁.cpu (tr0₁.map Prod.snd)) =
      dataBytes e₂ true (observe e₂.cpu (tr0₂.map Prod.snd))
    rw [hwrites₁, hwrites₂]
  · rw [hcnil₁, hcnil₂]
  · rw [heff₁, heff₂]
  · rw [hproj₁, hproj₂, htr₁, htr₂]
    change tr0₁.length = tr0₂.length
    rw [hlen₁, hlen₂, hst]

private abbrev nvBase : Val := 0x10000#64
private abbrev nvRsp : Val := 0x20008#64
private abbrev nvStore : Nat := 0x100000
private abbrev nvArgs : Args := ⟨.mainnet, nvStore, 0⟩

private def nvMem0 : Mem := mkCodeMem nvBase bytes0
private def nvMem1 : Mem := nvMem0.writeN (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED) 8
private def nvMem2 : Mem := nvMem1.writeN (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64 8
private def nvMem3 : Mem := nvMem2.writeN (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) (BitVec.ofNat 64 NODE_NONE) 8
private def nvMem : Mem := nvMem3.writeN (addr (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)) 30000000#64 8

private theorem nvMem0_read_outside (p : Val) (h : ¬(p - nvBase).toNat < 118) :
    nvMem0.read p = 0#8 := by
  simp only [nvMem0, Mem.read, mkCodeMem]
  have hnone : ∀ k : Fin bytes0.size, (nvBase + BitVec.ofNat 64 k.val == p) = false := by
    intro k
    have hk : k.val < 118 := k.isLt
    rw [beq_eq_false_iff_ne]
    intro heq
    apply h
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hk
  rw [List.find?_eq_none.mpr (by intro x hx; rw [List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx; simp [hnone k])]; rfl

private theorem nvBo : blocksPartOffset nvMem.read nvArgs = STORE_FIXED := by
  unfold blocksPartOffset u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT STORE_BLOCKS_OFFSET; bv_omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_OFFSET; bv_omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT; bv_omega
    unfold nvMem nvMem3 nvMem2
    rw [writeN_read_outside_within _ 30000000#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
          (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) _ h4,
        writeN_read_outside_within _ (BitVec.ofNat 64 NODE_NONE) 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
          (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h3,
        writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
          (by unfold STORE_BLOCKS_COUNT; decide) _ h2]
  rw [readLE_congr hcongr]
  have hle := readLE_write8 nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Lantern.Reference.Fits STORE_BLOCKS_OFFSET; decide)
  change readLE (nvMem0.writeN (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED) 8).read
    (nvStore + STORE_BLOCKS_OFFSET) 8 = STORE_FIXED
  rw [hle]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount nvMem.read nvArgs = 1 := by
  unfold blocksCount u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT STORE_BLOCKS_COUNT; bv_omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT STORE_BLOCKS_COUNT; bv_omega
    unfold nvMem nvMem3
    rw [writeN_read_outside_within _ 30000000#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
          (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) _ h4,
        writeN_read_outside_within nvMem2 (BitVec.ofNat 64 NODE_NONE) 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
          (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h3]
  rw [readLE_congr hcongr]
  have hle := readLE_write8 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Lantern.Reference.Fits STORE_BLOCKS_COUNT; decide)
  change readLE (nvMem1.writeN (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64 8).read
    (nvStore + STORE_BLOCKS_COUNT) 8 = 1
  rw [hle]; decide

private theorem nvPar0 : nodeParent .mainnet nvMem.read nvArgs 0 = NODE_NONE := by
  unfold nodeParent blockNodeAddr blocksBase
  dsimp only [nvArgs]
  have hbo' : blocksPartOffset nvMem.read nvArgs = STORE_FIXED := nvBo
  rw [hbo', Nat.zero_mul, Nat.add_zero]
  unfold u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) =
      nvMem3.read (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
    intro j hj
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8
        (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT BLOCK_NODE_PARENT; bv_omega
    unfold nvMem
    exact writeN_read_outside_within nvMem3 30000000#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
      (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) _ h4
  rw [readLE_congr hcongr]
  have hle := readLE_write8 nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) (BitVec.ofNat 64 NODE_NONE)
    (by unfold Lantern.Reference.Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
  change readLE (nvMem2.writeN (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) (BitVec.ofNat 64 NODE_NONE) 8).read
    (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 = NODE_NONE
  rw [hle]
  unfold NODE_NONE; decide

private theorem nvLoad : bytesLoaded bytes0 nvBase nvMem := by
  have h0 := mkCodeMem_bytesLoaded nvBase bytes0 (by decide) (by decide)
  have hdisj : ∀ (b : Nat) (v : Val) (hb1 : b ≥ 0x20000) (hfit : Lantern.Reference.Fits b 8)
      (mem : Mem), bytesLoaded bytes0 nvBase mem →
      bytesLoaded bytes0 nvBase (mem.writeN (addr b) v 8) := by
    intro b v hb1 hfit mem hld
    refine ⟨hld.1, fun k => ⟨(hld.2 k).1, ?_⟩⟩
    have hnot : ¬Within b 8 (nvBase + BitVec.ofNat 64 k.val) := by
      have hk := k.isLt
      have hsz : bytes0.size = 118 := by decide
      unfold Within; bv_omega
    exact (writeN_read_outside_within mem v 8 b hfit _ hnot).trans (hld.2 k).2
  have h1 := hdisj (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold STORE_BLOCKS_OFFSET; decide) (by unfold Lantern.Reference.Fits STORE_BLOCKS_OFFSET; decide) nvMem0 h0
  have h2 := hdisj (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold STORE_BLOCKS_COUNT; decide) (by unfold Lantern.Reference.Fits STORE_BLOCKS_COUNT; decide) nvMem1 h1
  have h3 := hdisj (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) (BitVec.ofNat 64 NODE_NONE)
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
    (by unfold Lantern.Reference.Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) nvMem2 h2
  exact hdisj (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 30000000#64
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide)
    (by unfold Lantern.Reference.Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) nvMem3 h3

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
  have hv : ⟨none, .mainnet, some .gloas, 0⟩ ∈ variants := by decide
  have he_base : e.base = nvBase := rfl
  have he_ts : e.textSize = bytes0.size := rfl
  have he_f : e.fetch = fetchAt bytes0 (instrAt .mainnet) nvBase := rfl
  have he_l : e.loaded = bytesLoaded bytes0 nvBase := rfl
  have he_eo : e.entryOffset = 0 := rfl
  have he_v : e.valid = True := rfl
  have himg : HasImage e ⟨none, .mainnet, some .gloas, 0⟩ := by
    unfold HasImage
    rw [show variantBytes ⟨none, .mainnet, some .gloas, 0⟩ = bytes0 from rfl,
        he_ts, he_f, he_l, he_base, he_eo, he_v]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hretcan : canonical (nvMem.readSize .q nvRsp) = true := by
    have hcongr : ∀ j < 8, nvMem.read (addr (0x20008 + j)) = 0#8 := by
      intro j hj
      have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; bv_omega
      have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; bv_omega
      have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_COUNT; bv_omega
      have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_OFFSET; bv_omega
      unfold nvMem nvMem3 nvMem2 nvMem1
      rw [writeN_read_outside_within _ 30000000#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
            (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) _ h4,
          writeN_read_outside_within _ (BitVec.ofNat 64 NODE_NONE) 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
            (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h3,
          writeN_read_outside_within _ 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
            (by unfold STORE_BLOCKS_COUNT; decide) _ h2,
          writeN_read_outside_within nvMem0 (BitVec.ofNat 64 STORE_FIXED) 8 (nvStore + STORE_BLOCKS_OFFSET)
            (by unfold STORE_BLOCKS_OFFSET; decide) _ h1]
      exact nvMem0_read_outside _ (by unfold nvBase; bv_omega)
    have hr0 := readSize_q_u64At nvMem nvMem.read 0x20008 (fun _ => rfl) (by unfold Lantern.Reference.Fits; decide)
    have hz : u64At nvMem.read 0x20008 = 0 := by
      have h0' : u64At (fun _ => 0#8) 0x20008 = 0 := by decide
      rw [← h0']; exact u64At_congr hcongr
    have hread : nvMem.readSize .q nvRsp = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      change (nvMem.readSize .q (addr 0x20008)).toNat = 0
      rw [hr0, hz]
    rw [hread]; decide
  refine ⟨e, nvMem.read, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Lantern.Reference.Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Lantern.Reference.Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      fun i hi hne => by
        rw [nvBc] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact absurd nvPar0 hne⟩
  · refine
      { valid := trivial
        loaded := nvLoad
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, GetMaxPayloadGasLimit.argsList] at hx
          rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, regs, argsList, GetMaxPayloadGasLimit.argsList, sysvArgRegs,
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
            have hrsp0 : regs.get .rsp = 0x20008#64 := by
              simp [regs, Regs.get_set_same, Regs.get_set_ne]
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, hrsp0] using hp
          have hp_nat : 0x20008 ≤ p.toNat ∧ p.toNat < 0x20010 := by bv_omega
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 118
            bv_omega
          · intro hread
            rcases hread with h1 | h2
            · change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 2224 at h1
              omega
            · change blocksBase nvMem.read nvArgs ≤ p.toNat ∧
                p.toNat < blocksBase nvMem.read nvArgs + blocksCount nvMem.read nvArgs * blockNodeSize .mainnet at h2
              unfold blocksBase at h2; rw [nvBo, nvBc] at h2
              change 0x100000 + 2224 ≤ p.toNat ∧ p.toNat < 0x100000 + 2224 + 576 at h2
              omega
          · intro hf; cases hf
        dataApart := fun _ hw => False.elim hw
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => False.elim hw }

end Lantern.X86_64.lantern_get_max_payload_gas_limit
