import LanternReference.IsValidGenesisState
import LanternModels.X86_64.lantern_is_valid_genesis_stateImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_valid_genesis_state` (`fork` object, `phase0`, 84 bytes,
presets `mainnet` and `minimal`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_is_valid_genesis_state

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_valid_genesis_state
open Lantern.Reference
open Lantern.Reference.IsValidGenesisState
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidGenesisState.spec
abbrev argsList := Lantern.Reference.IsValidGenesisState.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  15 + 10 * validatorsCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .phase0, _⟩ => bytes0
  | ⟨none, .minimal, some .phase0, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 84 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private abbrev i00 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i02 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 genesisTimeOffset }), 4⟩
private abbrev i06 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsi, disp := BitVec.ofNat 64 configMinGenesisTimeOffset }), 7⟩
private abbrev i0d : Instr := ⟨.jcc .b 0x3f#64, 2⟩
private abbrev i0f (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private abbrev i16 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsOffset p) }), 7⟩
private abbrev i1d : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private abbrev i20 : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
private abbrev i22 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private abbrev i25 : Instr := ⟨.jcc .e 0x1d#64, 2⟩
private abbrev i27 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := BitVec.ofNat 64 validatorActivationEpochOffset }) (.imm 0#64), 5⟩
private abbrev i2c : Instr := ⟨.jcc .ne 0x0a#64, 2⟩
private abbrev i2e : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := BitVec.ofNat 64 validatorExitEpochOffset }) (.imm 0#64), 5⟩
private abbrev i33 : Instr := ⟨.jcc .e 0x03#64, 2⟩
private abbrev i35 : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
private abbrev i38 : Instr := ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 validatorMemBytes)), 7⟩
private abbrev i3f : Instr := ⟨.un .dec .q (.reg .r9), 3⟩
private abbrev i42 : Instr := ⟨.jmp (.rel 0xffffffffffffffde#64), 2⟩
private abbrev i44 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsi, disp := BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset }), 7⟩
private abbrev i4b : Instr := ⟨.setcc .ae (.reg .rax), 3⟩
private abbrev i4e : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev i51 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i53 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i00
  | 0x02 => some i02
  | 0x06 => some i06
  | 0x0d => some i0d
  | 0x0f => some (i0f p)
  | 0x16 => some (i16 p)
  | 0x1d => some i1d
  | 0x20 => some i20
  | 0x22 => some i22
  | 0x25 => some i25
  | 0x27 => some i27
  | 0x2c => some i2c
  | 0x2e => some i2e
  | 0x33 => some i33
  | 0x35 => some i35
  | 0x38 => some i38
  | 0x3f => some i3f
  | 0x42 => some i42
  | 0x44 => some i44
  | 0x4b => some i4b
  | 0x4e => some i4e
  | 0x51 => some i51
  | 0x53 => some i53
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

/-! ### Offset, Arithmetic & Memory Helpers -/

private theorem genesis_time_fits (p : Preset) :
    genesisTimeOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem min_genesis_time_fits :
    configMinGenesisTimeOffset + 8 ≤ configSize := by
  decide

private theorem min_genesis_active_cnt_fits :
    configMinGenesisActiveValidatorCountOffset + 8 ≤ configSize := by
  decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + off) + BitVec.ofNat 64 j) := by
  have hfit' : Fits (a.state + off) 8 := by unfold Fits at hfit ⊢; omega
  have hadd : addr (a.state + off) + BitVec.ofNat 64 j = addr (a.state + off + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_state_field_add (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  have hlt : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    {off : Nat} (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  have hfit' : Fits (a.config + off) 8 := by unfold Fits at hfit ⊢; omega
  have hadd : addr (a.config + off) + BitVec.ofNat 64 j = addr (a.config + off + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.config + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_config_field_add (a : Args) (hfit : Fits a.config configSize)
    {off : Nat} (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off + j)) := by
  have hlt : a.config + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {i : Nat} (hi : i < validatorsCount m a)
    {off : Nat} (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a i + off) + BitVec.ofNat 64 j) := by
  have hbound : validatorMemBytes * i + off + 8 ≤ validatorMemBytes * validatorsCount m a := by
    have hmul : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hfit' : Fits (validatorAddr m a i + off) 8 := by
    unfold Fits at hfit ⊢
    unfold validatorAddr validatorAddrAt validatorsPartOffset at *
    omega
  have hadd : addr (validatorAddr m a i + off) + BitVec.ofNat 64 j =
      addr (validatorAddr m a i + off + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : validatorAddr m a i + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold Fits at hfit
  unfold validatorAddr validatorAddrAt validatorsPartOffset at *
  omega

private theorem within_validator_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {i : Nat} (hi : i < validatorsCount m a)
    {off : Nat} (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a i + off + j)) := by
  have hbound : validatorMemBytes * i + off + 8 ≤ validatorMemBytes * validatorsCount m a := by
    have hmul : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hlt : validatorAddr m a i + off + j < 2 ^ 64 := by
    unfold Fits at hfit
    unfold validatorAddr validatorAddrAt validatorsPartOffset at *
    omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold validatorAddr validatorAddrAt validatorsPartOffset at *
  omega

/-! ### Step & Flag Lemmas -/

private theorem val_add_zero (x : Val) : x + 0 = x := by simp

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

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

private theorem step_mov_load_q (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_store_q (base src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some base }) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get base) (s.regs.get src) ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧ s'.regs = s.regs := by
  have h := step_mov_mem_reg .q { base := some base } src (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, ?_, rfl, rfl, rfl⟩
  simp [Ea.addr, Ea.offset, getReg_q]

private theorem step_add_reg_reg_q (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q dst src (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_reg_imm_q (dst : GPR) (imm : Val) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + imm ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q dst false (Operand.imm imm) (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, Cpu.readOperand, getReg_q, Value.writeView, Regs.get_set_same]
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
    Cc.eval .b s'.flags = decide ((s.regs.get dst).toNat < rhs.toNat) ∧
    Cc.eval .ae s'.flags = decide (rhs.toNat ≤ (s.regs.get dst).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp [Cc.eval, Flags.sub, Flags.subCF, getReg_q, uval_q]
  · simp only [Cc.eval, Flags.sub, Flags.subCF, getReg_q, uval_q]
    by_cases hlt : (s.regs.get dst).toNat < (s.mem.readSize .q (s.regs.get base + disp)).toNat
    · simp [hlt, show ¬((s.mem.readSize .q (s.regs.get base + disp)).toNat ≤ (s.regs.get dst).toNat) by omega]
    · simp [hlt, show (s.mem.readSize .q (s.regs.get base + disp)).toNat ≤ (s.regs.get dst).toNat by omega]

private theorem step_cmp_mr_imm0 (base : GPR) (disp : Val) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) :
    let lhs := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.imm 0#64), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (lhs = 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.imm 0#64), len⟩ s =
      let a := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a 0#64 s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q, BitVec.sub_zero]
  by_cases h0 : s.mem.readSize .q (s.regs.get base + disp) = 0#64
  · rw [h0]; simp
  · simp [h0]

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

private theorem step_setae_rax (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i4b s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if Cc.eval .ae s.flags then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_setcc_reg .ae .rax (len := 3) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Regs.get_set_same, hrax]
    cases Cc.eval .ae s.flags <;> decide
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
    let s' := X86.step i53 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := 1) hlive (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

/-! ### Deterministic Instruction & Access Sequences (for `PublicTrace`) -/

private def loopIterInstrs (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List Instr :=
  if validatorActivationEpoch m a idx = 0 then
    if validatorExitEpoch m a idx = 0 then
      [i22, i25, i27, i2c, i2e, i33, i38, i3f, i42]
    else
      [i22, i25, i27, i2c, i2e, i33, i35, i38, i3f, i42]
  else
    [i22, i25, i27, i2c, i38, i3f, i42]

private def loopInstrs (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List Instr
  | 0 => [i22, i25]
  | rem + 1 => loopIterInstrs m a idx ++ loopInstrs m a (idx + 1) rem

private theorem loopInstrs_len_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, (loopInstrs m a idx rem).length ≤ 2 + 10 * rem
  | 0, _ => by simp [loopInstrs]
  | rem + 1, idx => by
    have ih := loopInstrs_len_le m a rem (idx + 1)
    have hiter : (loopIterInstrs m a idx).length ≤ 10 := by
      unfold loopIterInstrs
      by_cases h1 : validatorActivationEpoch m a idx = 0 <;>
        by_cases h2 : validatorExitEpoch m a idx = 0 <;> simp [h1, h2]
    simp only [loopInstrs, List.length_append]
    omega

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  if genesisTime m a < minGenesisTime m a then
    [i00, i02, i06, i0d, i4e, i51, i53]
  else
    [i00, i02, i06, i0d, i0f a.preset, i16 a.preset, i1d, i20] ++
      loopInstrs m a 0 (validatorsCount m a) ++
      [i44, i4b, i4e, i51, i53]

private theorem fullInstrs_len_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  unfold fullInstrs stepBound
  by_cases h : genesisTime m a < minGenesisTime m a
  · rw [ite_eq_left h]; simp; omega
  · rw [ite_eq_right h]
    have hl := loopInstrs_len_le m a (validatorsCount m a) 0
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private def loopIterAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List DataAccess :=
  if validatorActivationEpoch m a idx = 0 then
    [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
     ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩]
  else
    [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 => loopIterAccesses m a idx ++ loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp : Val) : List DataAccess :=
  if genesisTime m a < minGenesisTime m a then
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, rsp, 8⟩]
  else
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ++
      loopAccesses m a 0 (validatorsCount m a) ++
      [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨false, rsp, 8⟩]

private theorem loopAccesses_readable (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)) :
    ∀ rem idx, idx + rem = validatorsCount m a →
      ∀ acc ∈ loopAccesses m a idx rem, ∀ p ∈ acc.addresses, spec.readable m a p
  | 0, _, _, acc, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, hsum, acc, ha => by
    simp only [loopAccesses, List.mem_append] at ha
    rcases ha with hiter | hrest
    · unfold loopIterAccesses at hiter
      by_cases hact : validatorActivationEpoch m a idx = 0
      · rw [ite_eq_left hact] at hiter
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hiter
        rcases hiter with rfl | rfl
        · intro p hp
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (within_validator_field m a hfit_part (by omega)
            (by unfold validatorMemBytes validatorActivationEpochOffset; omega) j hj))
        · intro p hp
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (within_validator_field m a hfit_part (by omega)
            (by unfold validatorMemBytes validatorExitEpochOffset; omega) j hj))
      · rw [ite_eq_right hact] at hiter
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hiter
        rcases hiter with rfl
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inl (within_validator_field m a hfit_part (by omega)
          (by unfold validatorMemBytes validatorActivationEpochOffset; omega) j hj))
    · exact loopAccesses_readable m a hfit_part rem (idx + 1) (by omega) acc hrest

private theorem loopAccesses_write_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, ∀ x ∈ loopAccesses m a idx rem, x.write = false
  | 0, _, x, hx => by simp [loopAccesses] at hx
  | rem + 1, idx, x, hx => by
    simp only [loopAccesses, List.mem_append] at hx
    rcases hx with hi | hr
    · unfold loopIterAccesses at hi
      by_cases hact : validatorActivationEpoch m a idx = 0
      · rw [ite_eq_left hact] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · rw [ite_eq_right hact] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl; rfl
    · exact loopAccesses_write_false m a rem (idx + 1) x hr

private theorem fullAccesses_perm (m : Lantern.Reference.Memory) (a : Args) (rsp : Val)
    (hfit_st : Fits a.state (beaconStateMinBytes a.preset))
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_cfg : Fits a.config configSize)
    (hfit_out : Fits a.out 8) :
    ∀ acc ∈ fullAccesses m a rsp,
      (acc.write = true → ∀ p ∈ acc.addresses, spec.writable m a p) ∧
      (acc.write = false → ∀ p ∈ acc.addresses,
        spec.readable m a p ∨ ∃ j < 8, p = rsp + BitVec.ofNat 64 j) := by
  intro acc hacc
  unfold fullAccesses at hacc
  by_cases hlt : genesisTime m a < minGenesisTime m a
  · rw [ite_eq_left hlt] at hacc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (genesis_time_fits a.preset) j hj))
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg min_genesis_time_fits j hj)))
    · constructor
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_of_add hfit_out hj
      · intro h; cases h
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr ⟨j, hj, rfl⟩
  · rw [ite_eq_right hlt] at hacc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with ((rfl | rfl | rfl | rfl) | hloop) | (rfl | rfl | rfl)
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (genesis_time_fits a.preset) j hj))
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg min_genesis_time_fits j hj)))
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (validators_count_offset_fits a.preset) j hj))
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_state_field a hfit_st (validators_offset_fits a.preset) j hj))
    · constructor
      · intro h
        have hwf := loopAccesses_write_false m a (validatorsCount m a) 0 acc hloop
        rw [hwf] at h; cases h
      · intro _ p hp
        exact Or.inl (loopAccesses_readable m a hfit_part (validatorsCount m a) 0 (Nat.zero_add _) acc hloop p hp)
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg min_genesis_active_cnt_fits j hj)))
    · constructor
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact within_of_add hfit_out hj
      · intro h; cases h
    · constructor
      · intro h; cases h
      · intro _ p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr ⟨j, hj, rfl⟩

/-! ### Loop Induction -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)) :
    ∀ rem idx acc s,
      idx + rem = validatorsCount m a →
      acc + rem < 2 ^ 64 →
      s.ms = none →
      s.rip = e.base + 0x22#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .r8 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) →
      s.regs.get .r9 = BitVec.ofNat 64 rem →
      s.regs.get .rcx = BitVec.ofNat 64 acc →
      s.regs.get .rsi = addr a.config →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rax = 0#64 →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ sf, sf = (loopInstrs m a idx rem).foldl (fun st i => X86.step i st) s ∧
      Run e.fetch s ((observe s (loopInstrs m a idx rem)).map fun x => (x.1.rip, x.2)) sf ∧
      sf.ms = none ∧
      sf.rip = e.base + 0x44#64 ∧
      sf.mem = e.cpu.mem ∧
      sf.flags.df = false ∧
      sf.regs.get .rcx = BitVec.ofNat 64 (countActiveRem m a idx rem acc) ∧
      sf.regs.get .rsi = addr a.config ∧
      sf.regs.get .rdx = addr a.out ∧
      sf.regs.get .rax = 0#64 ∧
      sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
      (∀ x ∈ observe s (loopInstrs m a idx rem), isCall x.2 = false ∧ isReturn x.2 = false) ∧
      (∀ x ∈ observe s (loopInstrs m a idx rem), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s (loopInstrs m a idx rem)) = loopAccesses m a idx rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s hsum hbound hlive hrip hmem hdf hr8 hr9 hrcx hrsi hrdx hrax hrsp hcs
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := hmem ▸ hload0
    have hf22 : e.fetch s = some i22 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 0x22 i22
        hload hrip rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i22 s := ⟨_, rfl⟩
    have hstep1 := step_test_self .r9 3 s hlive
    rw [← hs1] at hstep1
    rcases hstep1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_zf, hs1_regs⟩
    have hs1_rip' : s1.rip = e.base + 0x25#64 := by
      rw [hs1_rip, hrip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_zf' : s1.flags.zf = true := by
      rw [hs1_zf, hr9]; decide
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := hs1_mem ▸ hload
    have hf25 : e.fetch s1 = some i25 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x25 i25
        hs1_load hs1_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    have hcan44 : canonical (s1.rip + 2#64 + 0x1d#64) = true := by
      rw [hs1_rip', BitVec.add_assoc, BitVec.add_assoc,
        show (0x25#64 + (2#64 + 0x1d#64) : Val) = BitVec.ofNat 64 0x44 by decide]
      exact bytesLoaded_canonical_at hload 0x44 (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i25 s1 := ⟨_, rfl⟩
    have hstep2 := step_jcc_taken .e 0x1d#64 2 s1 hs1_live (by simp [Cc.eval, hs1_zf']) hcan44
    rw [← hs2] at hstep2
    rcases hstep2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_regs⟩
    have hs2_rip' : s2.rip = e.base + 0x44#64 := by
      rw [hs2_rip, hs1_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    refine ⟨s2, ?_, ?_, hs2_live, hs2_rip', hs2_mem.trans (hs1_mem.trans hmem),
      hs2_df.trans (hs1_df.trans hdf), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopInstrs, List.foldl_cons, List.foldl_nil]; rw [← hs1, ← hs2]
    · simp only [loopInstrs, observe, List.map_cons, List.map_nil]
      rw [← hs1]
      exact run_cons hlive hf22 rfl hs1 (run_cons hs1_live hf25 rfl hs2 (.nil s2))
    · rw [hs2_regs, hs1_regs, hrcx]; rfl
    · rw [hs2_regs, hs1_regs, hrsi]
    · rw [hs2_regs, hs1_regs, hrdx]
    · rw [hs2_regs, hs1_regs, hrax]
    · rw [hs2_regs, hs1_regs, hrsp]
    · intro g hg; rw [hs2_regs, hs1_regs]; exact hcs g hg
    · intro x hx
      simp only [loopInstrs, observe] at hx
      rw [← hs1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · intro x hx
      simp only [loopInstrs, observe] at hx
      rw [← hs1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hrsp
      · rw [hs1_regs, hrsp]
    · simp only [loopInstrs, accessList, observe, List.flatMap_cons, List.flatMap_nil]
      rw [← hs1]
      have ha22 : accessOf i22 s = [] := by simp [accessOf, dataAccesses, operandAccess]
      have ha25 : accessOf i25 s1 = [] := by simp [accessOf, dataAccesses]
      rw [ha22, ha25]; rfl
  | succ rem ih =>
    intro idx acc s hsum hbound hlive hrip hmem hdf hr8 hr9 hrcx hrsi hrdx hrax hrsp hcs
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := hmem ▸ hload0
    have hsmem : ∀ p, s.mem.read p = m p := by intro p; rw [hmem]; exact hmem0 p
    have hv_lt : idx < validatorsCount m a := by omega
    have hfit_vaddr : Fits (validatorAddr m a idx) validatorMemBytes := by
      unfold Fits at hfit_part ⊢
      unfold validatorAddr validatorAddrAt validatorsPartOffset at *
      have hmul : validatorMemBytes * (idx + 1) ≤ validatorMemBytes * validatorsCount m a :=
        Nat.mul_le_mul_left _ hv_lt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hfit_act : Fits (validatorAddr m a idx + validatorActivationEpochOffset) 8 := by
      unfold Fits at hfit_vaddr ⊢; unfold validatorMemBytes validatorActivationEpochOffset at *; omega
    have hfit_ex : Fits (validatorAddr m a idx + validatorExitEpochOffset) 8 := by
      unfold Fits at hfit_vaddr ⊢; unfold validatorMemBytes validatorExitEpochOffset at *; omega
    have hr8_act : s.regs.get .r8 + BitVec.ofNat 64 validatorActivationEpochOffset =
        addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
      rw [hr8]
      exact addr_add_nat _ _ (by
        unfold Fits at hfit_act
        unfold validatorAddr validatorAddrAt validatorsPartOffset at *
        omega)
    have hr8_ex : s.regs.get .r8 + BitVec.ofNat 64 validatorExitEpochOffset =
        addr (validatorAddr m a idx + validatorExitEpochOffset) := by
      rw [hr8]
      exact addr_add_nat _ _ (by
        unfold Fits at hfit_ex
        unfold validatorAddr validatorAddrAt validatorsPartOffset at *
        omega)
    have hread_act : s.mem.readSize .q (s.regs.get .r8 + BitVec.ofNat 64 validatorActivationEpochOffset) =
        BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hr8_act]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hsmem hfit_act
    have hread_ex : s.mem.readSize .q (s.regs.get .r8 + BitVec.ofNat 64 validatorExitEpochOffset) =
        BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      rw [hr8_ex]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hsmem hfit_ex
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
    have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
    have hact_zero_iff : (BitVec.ofNat 64 (validatorActivationEpoch m a idx) = 0#64) ↔
        validatorActivationEpoch m a idx = 0 := by
      constructor
      · intro h; have := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt] using this
      · intro h; rw [h]
    have hex_zero_iff : (BitVec.ofNat 64 (validatorExitEpoch m a idx) = 0#64) ↔
        validatorExitEpoch m a idx = 0 := by
      constructor
      · intro h; have := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt] using this
      · intro h; rw [h]
    -- i22 at 0x22
    have hf22 : e.fetch s = some i22 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 0x22 i22
        hload hrip rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i22 s := ⟨_, rfl⟩
    have hstep1 := step_test_self .r9 3 s hlive
    rw [← hs1] at hstep1
    rcases hstep1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_zf, hs1_regs⟩
    have hs1_rip' : s1.rip = e.base + 0x25#64 := by
      rw [hs1_rip, hrip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hr9_nz : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      have hlt_rem : rem + 1 < 2 ^ 64 := by omega
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_rem] at this
    have hs1_zf' : s1.flags.zf = false := by
      rw [hs1_zf, hr9]; simp [hr9_nz]
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := hs1_mem ▸ hload
    -- i25 at 0x25 (je not taken)
    have hf25 : e.fetch s1 = some i25 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x25 i25
        hs1_load hs1_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i25 s1 := ⟨_, rfl⟩
    have hstep2 := step_jcc_fall .e 0x1d#64 2 s1 hs1_live (by simp [Cc.eval, hs1_zf'])
    rw [← hs2] at hstep2
    rcases hstep2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_regs⟩
    have hs2_rip' : s2.rip = e.base + 0x27#64 := by
      rw [hs2_rip, hs1_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := hs2_mem ▸ hs1_load
    -- i27 at 0x27 (cmpq $0, 0x68(%r8))
    have hf27 : e.fetch s2 = some i27 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x27 i27
        hs2_load hs2_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i27 s2 := ⟨_, rfl⟩
    have hstep3 := step_cmp_mr_imm0 .r8 (BitVec.ofNat 64 validatorActivationEpochOffset) 5 s2 hs2_live
    rw [← hs3] at hstep3
    rcases hstep3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_zf, hs3_regs⟩
    have hs3_rip' : s3.rip = e.base + 0x2c#64 := by
      rw [hs3_rip, hs2_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem0 : s3.mem = s.mem := hs3_mem.trans (hs2_mem.trans hs1_mem)
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := hs3_mem ▸ hs2_load
    have hs3_zf' : s3.flags.zf = decide (validatorActivationEpoch m a idx = 0) := by
      rw [hs3_zf, hs2_mem, hs1_mem, hs2_regs, hs1_regs, hread_act, decide_eq_decide.mpr hact_zero_iff]
    -- i2c at 0x2c (jne +0xa to 0x38)
    have hf2c : e.fetch s3 = some i2c := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x2c i2c
        hs3_load hs3_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    have hcan38 : canonical (s3.rip + 2#64 + 0x0a#64) = true := by
      rw [hs3_rip', BitVec.add_assoc, BitVec.add_assoc,
        show (0x2c#64 + (2#64 + 0x0a#64) : Val) = BitVec.ofNat 64 0x38 by decide]
      exact bytesLoaded_canonical_at hload 0x38 (by rw [presetBytes_size a.preset]; decide)
    -- Step from 0x38 (i38, i3f, i42 -> 0x22) via ih
    have finish_step : ∀ (sC : Cpu) (acc' : Nat), acc' + rem < 2 ^ 64 →
        sC.ms = none → sC.rip = e.base + 0x38#64 → sC.mem = e.cpu.mem → sC.flags.df = false →
        sC.regs.get .r8 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) →
        sC.regs.get .r9 = BitVec.ofNat 64 (rem + 1) →
        sC.regs.get .rcx = BitVec.ofNat 64 acc' →
        sC.regs.get .rsi = addr a.config → sC.regs.get .rdx = addr a.out →
        sC.regs.get .rax = 0#64 → sC.regs.get .rsp = e.cpu.regs.get .rsp →
        (∀ g ∈ sysvCalleeSaved, sC.regs.get g = e.cpu.regs.get g) →
        ∃ sf, sf = ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem).foldl (fun st i => X86.step i st) sC ∧
        Run e.fetch sC ((observe sC ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem)).map fun x => (x.1.rip, x.2)) sf ∧
        sf.ms = none ∧ sf.rip = e.base + 0x44#64 ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
        sf.regs.get .rcx = BitVec.ofNat 64 (countActiveRem m a (idx + 1) rem acc') ∧
        sf.regs.get .rsi = addr a.config ∧ sf.regs.get .rdx = addr a.out ∧ sf.regs.get .rax = 0#64 ∧
        sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
        (∀ x ∈ observe sC ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem), isCall x.2 = false ∧ isReturn x.2 = false) ∧
        (∀ x ∈ observe sC ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        accessList (observe sC ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem)) =
          loopAccesses m a (idx + 1) rem := by
      intro sC acc' hacc'_bound hsC_live hsC_rip hsC_mem hsC_df hsC_r8 hsC_r9 hsC_rcx
        hsC_rsi hsC_rdx hsC_rax hsC_rsp hsC_cs
      have hsC_load : bytesLoaded (presetBytes a.preset) e.base sC.mem := hsC_mem ▸ hload0
      have hf38 : e.fetch sC = some i38 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sC 0x38 i38
          hsC_load hsC_rip rfl (by rw [presetBytes_size a.preset]; decide)
      obtain ⟨sA, hsA⟩ : ∃ sA, sA = X86.step i38 sC := ⟨_, rfl⟩
      have hstepA := step_add_reg_imm_q .r8 (BitVec.ofNat 64 validatorMemBytes) 7 sC hsC_live
      rw [← hsA] at hstepA
      rcases hstepA with ⟨hsA_live, hsA_mem, hsA_rip, hsA_df, hsA_r8, hsA_other⟩
      have hsA_rip' : sA.rip = e.base + 0x3f#64 := by
        rw [hsA_rip, hsC_rip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hsA_r8' : sA.regs.get .r8 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) := by
        rw [hsA_r8, hsC_r8]
        rw [← BitVec.ofNat_add]; apply congrArg (BitVec.ofNat 64); unfold validatorMemBytes; omega
      have hsA_load : bytesLoaded (presetBytes a.preset) e.base sA.mem := hsA_mem ▸ hsC_load
      have hf3f : e.fetch sA = some i3f := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sA 0x3f i3f
          hsA_load hsA_rip' rfl (by rw [presetBytes_size a.preset]; decide)
      obtain ⟨sB, hsB⟩ : ∃ sB, sB = X86.step i3f sA := ⟨_, rfl⟩
      have hstepB := step_dec_q .r9 3 sA hsA_live
      rw [← hsB] at hstepB
      rcases hstepB with ⟨hsB_live, hsB_mem, hsB_rip, hsB_df, hsB_r9, hsB_other⟩
      have hsB_rip' : sB.rip = e.base + 0x42#64 := by
        rw [hsB_rip, hsA_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hsB_r9' : sB.regs.get .r9 = BitVec.ofNat 64 rem := by
        rw [hsB_r9, hsA_other .r9 (by decide), hsC_r9]
        apply BitVec.eq_of_toNat_eq
        have hlt1 : rem + 1 < 2 ^ 64 := by omega
        have hlt2 : rem < 2 ^ 64 := by omega
        have hle : (1#64 : Val).toNat ≤ (BitVec.ofNat 64 (rem + 1)).toNat := by
          rw [show (1#64 : Val).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
          omega
        rw [BitVec.toNat_sub_of_le hle, show (1#64 : Val).toNat = 1 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        omega
      have hsB_load : bytesLoaded (presetBytes a.preset) e.base sB.mem := hsB_mem ▸ hsA_load
      have hf42 : e.fetch sB = some i42 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sB 0x42 i42
          hsB_load hsB_rip' rfl (by rw [presetBytes_size a.preset]; decide)
      have hcan22 : canonical (sB.rip + 2#64 + 0xffffffffffffffde#64) = true := by
        rw [hsB_rip', BitVec.add_assoc, BitVec.add_assoc,
          show (0x42#64 + (2#64 + 0xffffffffffffffde#64) : Val) = BitVec.ofNat 64 0x22 by decide]
        exact bytesLoaded_canonical_at hload 0x22 (by rw [presetBytes_size a.preset]; decide)
      obtain ⟨sN, hsN⟩ : ∃ sN, sN = X86.step i42 sB := ⟨_, rfl⟩
      have hstepN := step_jmp_inst 0xffffffffffffffde#64 2 sB hsB_live hcan22
      rw [← hsN] at hstepN
      rcases hstepN with ⟨hsN_live, hsN_mem, hsN_rip, hsN_df, hsN_regs⟩
      have hsN_rip' : sN.rip = e.base + 0x22#64 := by
        rw [hsN_rip, hsB_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hrec := ih (idx + 1) acc' sN (by omega) hacc'_bound hsN_live hsN_rip'
        (hsN_mem.trans (hsB_mem.trans (hsA_mem.trans hsC_mem)))
        (hsN_df.trans (hsB_df.trans (hsA_df.trans hsC_df)))
        (by rw [hsN_regs, hsB_other .r8 (by decide), hsA_r8'])
        (by rw [hsN_regs, hsB_r9'])
        (by rw [hsN_regs, hsB_other .rcx (by decide), hsA_other .rcx (by decide), hsC_rcx])
        (by rw [hsN_regs, hsB_other .rsi (by decide), hsA_other .rsi (by decide), hsC_rsi])
        (by rw [hsN_regs, hsB_other .rdx (by decide), hsA_other .rdx (by decide), hsC_rdx])
        (by rw [hsN_regs, hsB_other .rax (by decide), hsA_other .rax (by decide), hsC_rax])
        (by rw [hsN_regs, hsB_other .rsp (by decide), hsA_other .rsp (by decide), hsC_rsp])
        (fun g hg => by
          have hne8 : g ≠ .r8 := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne9 : g ≠ .r9 := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hsN_regs, hsB_other g hne9, hsA_other g hne8, hsC_cs g hg])
      rcases hrec with ⟨sf, hsf_eq, hrec_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rcx,
        hsf_rsi, hsf_rdx, hsf_rax, hsf_rsp, hsf_cs, hrec_noret, hrec_rsp, hrec_acc⟩
      have hobs_pre : observe sC ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) =
          (sC, i38) :: (sA, i3f) :: (sB, i42) :: observe sN (loopInstrs m a (idx + 1) rem) := by
        simp only [List.cons_append, List.nil_append, observe]
        rw [← hsA, ← hsB, ← hsN]
      refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rcx, hsf_rsi, hsf_rdx, hsf_rax,
        hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
      · rw [hsf_eq, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rw [← hsA, ← hsB, ← hsN]
      · rw [hobs_pre]
        simp only [List.map_cons]
        exact run_cons hsC_live hf38 rfl hsA
          (run_cons hsA_live hf3f rfl hsB (run_cons hsB_live hf42 rfl hsN hrec_run))
      · rw [hobs_pre]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact hrec_noret x hx
      · rw [hobs_pre]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hsC_rsp
        · rw [hsA_other .rsp (by decide), hsC_rsp]
        · rw [hsB_other .rsp (by decide), hsA_other .rsp (by decide), hsC_rsp]
        · exact hrec_rsp x hx
      · rw [hobs_pre]
        simp only [accessList, List.flatMap_cons]
        have ha1 : accessOf i38 sC = [] := by simp [accessOf, dataAccesses, operandAccess]
        have ha2 : accessOf i3f sA = [] := by simp [accessOf, dataAccesses, operandAccess]
        have ha3 : accessOf i42 sB = [] := by simp [accessOf, dataAccesses]
        rw [ha1, ha2, ha3, List.nil_append, List.nil_append, List.nil_append]
        exact hrec_acc
    -- Branch on activation_epoch = 0
    by_cases hact : validatorActivationEpoch m a idx = 0
    · have hs3_zf_true : s3.flags.zf = true := hs3_zf' ▸ decide_eq_true hact
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i2c s3 := ⟨_, rfl⟩
      have hstep4 := step_jcc_fall .ne 0x0a#64 2 s3 hs3_live (by simp [Cc.eval, hs3_zf_true])
      rw [← hs4] at hstep4
      rcases hstep4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩
      have hs4_rip' : s4.rip = e.base + 0x2e#64 := by
        rw [hs4_rip, hs3_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := hs4_mem ▸ hs3_load
      have hf2e : e.fetch s4 = some i2e := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x2e i2e
          hs4_load hs4_rip' rfl (by rw [presetBytes_size a.preset]; decide)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i2e s4 := ⟨_, rfl⟩
      have hstep5 := step_cmp_mr_imm0 .r8 (BitVec.ofNat 64 validatorExitEpochOffset) 5 s4 hs4_live
      rw [← hs5] at hstep5
      rcases hstep5 with ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, hs5_zf, hs5_regs⟩
      have hs5_rip' : s5.rip = e.base + 0x33#64 := by
        rw [hs5_rip, hs4_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := hs5_mem ▸ hs4_load
      have hs5_zf' : s5.flags.zf = decide (validatorExitEpoch m a idx = 0) := by
        rw [hs5_zf, hs4_mem, hs3_mem0, hs4_regs, hs3_regs, hs2_regs, hs1_regs, hread_ex,
          decide_eq_decide.mpr hex_zero_iff]
      have hf33 : e.fetch s5 = some i33 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x33 i33
          hs5_load hs5_rip' rfl (by rw [presetBytes_size a.preset]; decide)
      have hcan38_5 : canonical (s5.rip + 2#64 + 0x03#64) = true := by
        rw [hs5_rip', BitVec.add_assoc, BitVec.add_assoc,
          show (0x33#64 + (2#64 + 0x03#64) : Val) = BitVec.ofNat 64 0x38 by decide]
        exact bytesLoaded_canonical_at hload 0x38 (by rw [presetBytes_size a.preset]; decide)
      have hs4_r8 : s4.regs.get .r8 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr8]
      have hs4_r9 : s4.regs.get .r9 = BitVec.ofNat 64 (rem + 1) := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr9]
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 acc := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrcx]
      have hs4_rsi : s4.regs.get .rsi = addr a.config := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsi]
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrdx]
      have hs4_rax : s4.regs.get .rax = 0#64 := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrax]
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp]
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs]; exact hcs g hg
      have ha_s2 : accessOf i27 s2 =
          [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩] := by
        have hs2_r8 : s2.regs.get .r8 = s.regs.get .r8 := by rw [hs2_regs, hs1_regs]
        dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, hs2_r8, hr8_act]; rfl
      have ha_s4 : accessOf i2e s4 =
          [⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩] := by
        have hs4_r8' : s4.regs.get .r8 = s.regs.get .r8 := by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs]
        dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, hs4_r8', hr8_ex]; rfl
      by_cases hex : validatorExitEpoch m a idx = 0
      · have hs5_zf_true : s5.flags.zf = true := hs5_zf' ▸ decide_eq_true hex
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i33 s5 := ⟨_, rfl⟩
        have hstep6 := step_jcc_taken .e 0x03#64 2 s5 hs5_live (by simp [Cc.eval, hs5_zf_true]) hcan38_5
        rw [← hs6] at hstep6
        rcases hstep6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_regs⟩
        have hs6_rip' : s6.rip = e.base + 0x38#64 := by
          rw [hs6_rip, hs5_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hfin := finish_step s6 acc (by omega) hs6_live hs6_rip'
          (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem0.trans hmem))))
          (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf))))))
          (by rw [hs6_regs, hs5_regs, hs4_r8])
          (by rw [hs6_regs, hs5_regs, hs4_r9])
          (by rw [hs6_regs, hs5_regs, hs4_rcx])
          (by rw [hs6_regs, hs5_regs, hs4_rsi])
          (by rw [hs6_regs, hs5_regs, hs4_rdx])
          (by rw [hs6_regs, hs5_regs, hs4_rax])
          (by rw [hs6_regs, hs5_regs, hs4_rsp])
          (fun g hg => by rw [hs6_regs, hs5_regs]; exact hs4_cs g hg)
        rcases hfin with ⟨sf, hsf_eq, hfin_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rcx,
          hsf_rsi, hsf_rdx, hsf_rax, hsf_rsp, hsf_cs, hfin_noret, hfin_rsp, hfin_acc⟩
        have hli : loopInstrs m a idx (rem + 1) =
            [i22, i25, i27, i2c, i2e, i33] ++ ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
          simp [loopInstrs, loopIterInstrs, hact, hex]
        have hobs : observe s (loopInstrs m a idx (rem + 1)) =
            (s, i22) :: (s1, i25) :: (s2, i27) :: (s3, i2c) :: (s4, i2e) :: (s5, i33) ::
              observe s6 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
          rw [hli]; simp only [List.cons_append, List.nil_append, observe]
          rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
          simp [countActiveRem, hact, hex]
        refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, (by rw [hcnt_eq]; exact hsf_rcx), hsf_rsi, hsf_rdx,
          hsf_rax, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
        · rw [hli, List.foldl_append, hsf_eq]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
        · rw [hobs]; simp only [List.map_cons]
          exact run_cons hlive hf22 rfl hs1 (run_cons hs1_live hf25 rfl hs2
            (run_cons hs2_live hf27 rfl hs3 (run_cons hs3_live hf2c rfl hs4
              (run_cons hs4_live hf2e rfl hs5 (run_cons hs5_live hf33 rfl hs6 hfin_run)))))
        · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact hfin_noret x hx
        · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
          · exact hrsp
          · rw [hs1_regs, hrsp]
          · rw [hs2_regs, hs1_regs, hrsp]
          · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
          · exact hs4_rsp
          · rw [hs5_regs, hs4_rsp]
          · exact hfin_rsp x hx
        · rw [hobs]
          have h0 : accessOf i22 s = [] := by simp [accessOf, dataAccesses, operandAccess]
          have h1 : accessOf i25 s1 = [] := by simp [accessOf, dataAccesses]
          have h3 : accessOf i2c s3 = [] := by simp [accessOf, dataAccesses]
          have h5 : accessOf i33 s5 = [] := by simp [accessOf, dataAccesses]
          change accessOf i22 s ++ (accessOf i25 s1 ++ (accessOf i27 s2 ++ (accessOf i2c s3 ++
            (accessOf i2e s4 ++ (accessOf i33 s5 ++
              accessList (observe s6 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem))))))) = _
          rw [h0, h1, ha_s2, h3, ha_s4, h5, hfin_acc]
          simp [loopAccesses, loopIterAccesses, hact]
      · have hs5_zf_false : s5.flags.zf = false := hs5_zf' ▸ (decide_eq_false hex)
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i33 s5 := ⟨_, rfl⟩
        have hstep6 := step_jcc_fall .e 0x03#64 2 s5 hs5_live (by simp [Cc.eval, hs5_zf_false])
        rw [← hs6] at hstep6
        rcases hstep6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_regs⟩
        have hs6_rip' : s6.rip = e.base + 0x35#64 := by
          rw [hs6_rip, hs5_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := hs6_mem ▸ hs5_load
        have hf35 : e.fetch s6 = some i35 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x35 i35
            hs6_load hs6_rip' rfl (by rw [presetBytes_size a.preset]; decide)
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i35 s6 := ⟨_, rfl⟩
        have hstep7 := step_inc_q .rcx 3 s6 hs6_live
        rw [← hs7] at hstep7
        rcases hstep7 with ⟨hs7_live, hs7_mem, hs7_rip, hs7_df, hs7_rcx, hs7_other⟩
        have hs7_rip' : s7.rip = e.base + 0x38#64 := by
          rw [hs7_rip, hs6_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs7_rcx' : s7.regs.get .rcx = BitVec.ofNat 64 (acc + 1) := by
          rw [hs7_rcx, hs6_regs, hs5_regs, hs4_rcx]
          simp [BitVec.ofNat_add]
        have hfin := finish_step s7 (acc + 1) (by omega) hs7_live hs7_rip'
          (hs7_mem.trans (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem0.trans hmem)))))
          (hs7_df.trans (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf)))))))
          (by rw [hs7_other .r8 (by decide), hs6_regs, hs5_regs, hs4_r8])
          (by rw [hs7_other .r9 (by decide), hs6_regs, hs5_regs, hs4_r9])
          hs7_rcx'
          (by rw [hs7_other .rsi (by decide), hs6_regs, hs5_regs, hs4_rsi])
          (by rw [hs7_other .rdx (by decide), hs6_regs, hs5_regs, hs4_rdx])
          (by rw [hs7_other .rax (by decide), hs6_regs, hs5_regs, hs4_rax])
          (by rw [hs7_other .rsp (by decide), hs6_regs, hs5_regs, hs4_rsp])
          (fun g hg => by
            have hne : g ≠ .rcx := by
              simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [hs7_other g hne, hs6_regs, hs5_regs]; exact hs4_cs g hg)
        rcases hfin with ⟨sf, hsf_eq, hfin_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rcx,
          hsf_rsi, hsf_rdx, hsf_rax, hsf_rsp, hsf_cs, hfin_noret, hfin_rsp, hfin_acc⟩
        have hli : loopInstrs m a idx (rem + 1) =
            [i22, i25, i27, i2c, i2e, i33, i35] ++ ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
          simp [loopInstrs, loopIterInstrs, hact, hex]
        have hobs : observe s (loopInstrs m a idx (rem + 1)) =
            (s, i22) :: (s1, i25) :: (s2, i27) :: (s3, i2c) :: (s4, i2e) :: (s5, i33) :: (s6, i35) ::
              observe s7 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
          rw [hli]; simp only [List.cons_append, List.nil_append, observe]
          rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem (acc + 1) := by
          simp [countActiveRem, hact, hex]
        refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, (by rw [hcnt_eq]; exact hsf_rcx), hsf_rsi, hsf_rdx,
          hsf_rax, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
        · rw [hli, List.foldl_append, hsf_eq]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
        · rw [hobs]; simp only [List.map_cons]
          exact run_cons hlive hf22 rfl hs1 (run_cons hs1_live hf25 rfl hs2
            (run_cons hs2_live hf27 rfl hs3 (run_cons hs3_live hf2c rfl hs4
              (run_cons hs4_live hf2e rfl hs5 (run_cons hs5_live hf33 rfl hs6
                (run_cons hs6_live hf35 rfl hs7 hfin_run))))))
        · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact hfin_noret x hx
        · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
          · exact hrsp
          · rw [hs1_regs, hrsp]
          · rw [hs2_regs, hs1_regs, hrsp]
          · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
          · exact hs4_rsp
          · rw [hs5_regs, hs4_rsp]
          · rw [hs6_regs, hs5_regs, hs4_rsp]
          · exact hfin_rsp x hx
        · rw [hobs]
          have h0 : accessOf i22 s = [] := by simp [accessOf, dataAccesses, operandAccess]
          have h1 : accessOf i25 s1 = [] := by simp [accessOf, dataAccesses]
          have h3 : accessOf i2c s3 = [] := by simp [accessOf, dataAccesses]
          have h5 : accessOf i33 s5 = [] := by simp [accessOf, dataAccesses]
          have h6 : accessOf i35 s6 = [] := by simp [accessOf, dataAccesses, operandAccess]
          change accessOf i22 s ++ (accessOf i25 s1 ++ (accessOf i27 s2 ++ (accessOf i2c s3 ++
            (accessOf i2e s4 ++ (accessOf i33 s5 ++ (accessOf i35 s6 ++
              accessList (observe s7 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem)))))))) = _
          rw [h0, h1, ha_s2, h3, ha_s4, h5, h6, hfin_acc]
          simp [loopAccesses, loopIterAccesses, hact]
    · have hs3_zf_false : s3.flags.zf = false := hs3_zf' ▸ (decide_eq_false hact)
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i2c s3 := ⟨_, rfl⟩
      have hstep4 := step_jcc_taken .ne 0x0a#64 2 s3 hs3_live (by simp [Cc.eval, hs3_zf_false]) hcan38
      rw [← hs4] at hstep4
      rcases hstep4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩
      have hs4_rip' : s4.rip = e.base + 0x38#64 := by
        rw [hs4_rip, hs3_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have ha_s2 : accessOf i27 s2 =
          [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩] := by
        have hs2_r8 : s2.regs.get .r8 = s.regs.get .r8 := by rw [hs2_regs, hs1_regs]
        dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, hs2_r8, hr8_act]; rfl
      have hfin := finish_step s4 acc (by omega) hs4_live hs4_rip'
        (hs4_mem.trans (hs3_mem0.trans hmem))
        (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf))))
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr8])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hr9])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrcx])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsi])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrdx])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrax])
        (by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs, hrsp])
        (fun g hg => by rw [hs4_regs, hs3_regs, hs2_regs, hs1_regs]; exact hcs g hg)
      rcases hfin with ⟨sf, hsf_eq, hfin_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rcx,
        hsf_rsi, hsf_rdx, hsf_rax, hsf_rsp, hsf_cs, hfin_noret, hfin_rsp, hfin_acc⟩
      have hli : loopInstrs m a idx (rem + 1) =
          [i22, i25, i27, i2c] ++ ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
        simp [loopInstrs, loopIterInstrs, hact]
      have hobs : observe s (loopInstrs m a idx (rem + 1)) =
          (s, i22) :: (s1, i25) :: (s2, i27) :: (s3, i2c) ::
            observe s4 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem) := by
        rw [hli]; simp only [List.cons_append, List.nil_append, observe]
        rw [← hs1, ← hs2, ← hs3, ← hs4]
      have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
        simp [countActiveRem, hact]
      refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, (by rw [hcnt_eq]; exact hsf_rcx), hsf_rsi, hsf_rdx,
        hsf_rax, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
      · rw [hli, List.foldl_append, hsf_eq]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [← hs1, ← hs2, ← hs3, ← hs4]
      · rw [hobs]; simp only [List.map_cons]
        exact run_cons hlive hf22 rfl hs1 (run_cons hs1_live hf25 rfl hs2
          (run_cons hs2_live hf27 rfl hs3 (run_cons hs3_live hf2c rfl hs4 hfin_run)))
      · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact hfin_noret x hx
      · rw [hobs]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · exact hrsp
        · rw [hs1_regs, hrsp]
        · rw [hs2_regs, hs1_regs, hrsp]
        · rw [hs3_regs, hs2_regs, hs1_regs, hrsp]
        · exact hfin_rsp x hx
      · rw [hobs]
        have h0 : accessOf i22 s = [] := by simp [accessOf, dataAccesses, operandAccess]
        have h1 : accessOf i25 s1 = [] := by simp [accessOf, dataAccesses]
        have h3 : accessOf i2c s3 = [] := by simp [accessOf, dataAccesses]
        change accessOf i22 s ++ (accessOf i25 s1 ++ (accessOf i27 s2 ++ (accessOf i2c s3 ++
          accessList (observe s4 ([i38, i3f, i42] ++ loopInstrs m a (idx + 1) rem))))) = _
        rw [h0, h1, ha_s2, h3, hfin_acc]
        simp [loopAccesses, loopIterAccesses, hact]

/-! ### Top-Level Evaluation & Contract Proofs -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have hrec : ∀ w off, off + w ≤ 8 → readLE m₁ (a + off) w = readLE m₂ (a + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hoff
      have hb : byteAt m₁ (a + off) = byteAt m₂ (a + off) := by
        simp only [byteAt, h off (by omega)]
      have ih' := ih (off + 1) (by omega)
      have hadd : a + off + 1 = a + (off + 1) := by omega
      simp only [readLE, hb, hadd, ih']
  exact hrec 8 0 (by omega)

private theorem observe_map_snd (s : Cpu) (ins : List Instr) :
    (observe s ins).map Prod.snd = ins := by
  induction ins generalizing s with
  | nil => rfl
  | cons i rest ih => simp [observe, ih]

private theorem observe_length (s : Cpu) (ins : List Instr) :
    (observe s ins).length = ins.length := by
  induction ins generalizing s with
  | nil => rfl
  | cons i rest ih => simp [observe, ih]

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfit_st : Fits a.state (beaconStateMinBytes a.preset))
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_cfg : Fits a.config configSize)
    (hfit_out : Fits a.out 8)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hts84 : e.textSize = 84)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (sT : Cpu) (resBool : Bool) (obsPre : List (Cpu × Instr))
    (accPre : List DataAccess) (instrsPre : List Instr)
    (hsT_fold : sT = instrsPre.foldl (fun st i => X86.step i st) e.cpu)
    (hpre_run : Run e.fetch e.cpu (obsPre.map fun x => (x.1.rip, x.2)) sT)
    (hpre_obs : obsPre = observe e.cpu instrsPre)
    (hpre_acc : accessList obsPre = accPre)
    (hpre_noret : ∀ x ∈ obsPre, isCall x.2 = false ∧ isReturn x.2 = false)
    (hpre_rsp : ∀ x ∈ obsPre, x.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsT_live : sT.ms = none) (hsT_rip : sT.rip = e.base + 0x4e#64)
    (hsT_mem : sT.mem = e.cpu.mem) (hsT_df : sT.flags.df = false)
    (hsT_rax : sT.regs.get .rax = (if resBool then 1#64 else 0#64))
    (hsT_rdx : sT.regs.get .rdx = addr a.out)
    (hsT_rsp : sT.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsT_cs : ∀ g ∈ sysvCalleeSaved, sT.regs.get g = e.cpu.regs.get g)
    (hres_eq : resBool = isValidGenesisBool m a)
    (hinstrs_eq : instrsPre ++ [i4e, i51, i53] = fullInstrs m a)
    (hacc_eq : accPre ++ [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] =
      fullAccesses m a (e.cpu.regs.get .rsp)) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (pubFilter e) ∧
      (project e f trace).writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = (fullInstrs m a).length := by
  have hsT_load : bytesLoaded (presetBytes a.preset) e.base sT.mem := hsT_mem ▸ hload0
  have hf4e : e.fetch sT = some i4e := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sT 0x4e i4e
      hsT_load hsT_rip rfl (by rw [presetBytes_size a.preset]; decide)
  obtain ⟨sU, hsU⟩ : ∃ sU, sU = X86.step i4e sT := ⟨_, rfl⟩
  have hstepU := step_mov_store_q .rdx .rax 3 sT hsT_live
  rw [← hsU] at hstepU
  rcases hstepU with ⟨hsU_live, hsU_mem, hsU_rip, hsU_flags, hsU_regs⟩
  have hsU_rip' : sU.rip = e.base + 0x51#64 := by
    rw [hsU_rip, hsT_rip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hsU_mem' : sU.mem = e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64) := by
    rw [hsU_mem, hsT_mem, hsT_rdx, hsT_rax]
  have hApart_out_code : ∀ p, Within a.out 8 p → ¬code e p := fun p hp hc =>
    (hadm.dataApart p hp) hc
  have hsU_load : bytesLoaded (presetBytes a.preset) e.base sU.mem := by
    rw [hsU_mem']
    refine ⟨hload0.1, fun k => ?_⟩
    have hk : k.val < 84 := by simpa [presetBytes_size a.preset] using k.isLt
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hApart_out_code _ hw
      change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), hts84]
      exact hk
    refine ⟨(hload0.2 k).1, ?_⟩
    rw [writeSize_q_unchanged e.cpu.mem a.out _ hfit_out _ hnw]
    exact (hload0.2 k).2
  have hf51 : e.fetch sU = some i51 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sU 0x51 i51
      hsU_load hsU_rip' rfl (by rw [presetBytes_size a.preset]; decide)
  obtain ⟨sV, hsV⟩ : ∃ sV, sV = X86.step i51 sU := ⟨_, rfl⟩
  have hstepV := step_xor_zero_d .rax 2 sU hsU_live
  rw [← hsV] at hstepV
  rcases hstepV with ⟨hsV_live, hsV_mem, hsV_rip, hsV_df, hsV_rax, hsV_other⟩
  have hsV_rip' : sV.rip = e.base + 0x53#64 := by
    rw [hsV_rip, hsU_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hsV_load : bytesLoaded (presetBytes a.preset) e.base sV.mem := hsV_mem ▸ hsU_load
  have hf53 : e.fetch sV = some i53 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sV 0x53 i53
      hsV_load hsV_rip' rfl (by rw [presetBytes_size a.preset]; decide)
  have hstk : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
      (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound)).toNat < e.bound
    rw [hbound]; change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
      (e.cpu.regs.get .rsp + 8 - 8#64)).toNat < 8
    have heq : e.cpu.regs.get .rsp + 8 - 8#64 = e.cpu.regs.get .rsp := by bv_omega
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj
  have hread_rsp_eq : sV.mem.readSize .q (sV.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hsV_other .rsp (by decide), hsU_regs, hsT_rsp, hsV_mem, hsU_mem']
    have hN : ∀ n ≤ 8, ∀ off,
        (∀ j < n, (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).read
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + j)) =
          e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + j))) →
        (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).readN
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n =
        e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro hn off hagree
        simp only [Mem.readN]
        have h0 := hagree 0 (by omega)
        simp only [Nat.add_zero] at h0
        have ih' := ih (by omega) (off + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hagree (j + 1) (by omega))
        have hadd : e.cpu.regs.get .rsp + BitVec.ofNat 64 off + 1 =
            e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        rw [h0, hadd, ih']
    unfold Mem.readSize
    have h0add : e.cpu.regs.get .rsp = e.cpu.regs.get .rsp + BitVec.ofNat 64 0 :=
      (BitVec.add_zero _).symm
    rw [h0add]
    exact hN 8 (Nat.le_refl 8) 0 (fun j hj => by
      simpa only [Nat.zero_add] using
        writeSize_q_unchanged e.cpu.mem a.out _ hfit_out _ (hadm.stackApart _ (hstk j hj)).2.2)
  have hcan_ret : canonical (sV.mem.readSize .q (sV.regs.get .rsp)) = true := by
    rw [hread_rsp_eq]; exact hadm.returnCanonical
  obtain ⟨sf, hsf⟩ : ∃ sf, sf = X86.step i53 sV := ⟨_, rfl⟩
  have hstepF := step_ret_inst sV hsV_live hcan_ret
  rw [← hsf] at hstepF
  rcases hstepF with ⟨hsf_live, hsf_mem, hsf_rip, hsf_rsp, hsf_df, hsf_other⟩
  have htr_tail : Run e.fetch sT [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)] sf :=
    run_cons hsT_live hf4e rfl hsU
      (run_cons hsU_live hf51 rfl hsV (run_cons hsV_live hf53 rfl hsf (.nil sf)))
  have hfull_run : Run e.fetch e.cpu
      ((obsPre.map fun x => (x.1.rip, x.2)) ++ [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)]) sf :=
    hpre_run.append htr_tail
  have hobs_full : observe e.cpu (fullInstrs m a) =
      obsPre ++ [(sT, i4e), (sU, i51), (sV, i53)] := by
    rw [← hinstrs_eq, observe_append, ← hpre_obs, ← hsT_fold]
    simp only [observe]; rw [← hsU, ← hsV]
  have hcl : closes 0 ((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)]) = true := by
    have hnoret_map : ∀ x ∈ obsPre.map fun x => (x.1.rip, x.2), isCall x.2 = false ∧ isReturn x.2 = false := by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hpre_noret y hy
    have h1 : closes 0 (((obsPre.map fun x => (x.1.rip, x.2)) ++ [(sT.rip, i4e), (sU.rip, i51)]) ++ [(sV.rip, i53)]) = true := by
      apply closes_append_ret
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl | rfl
        · exact hnoret_map x hx
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · rfl
    simpa [List.append_assoc] using h1
  have hobs_proj : observe e.cpu (((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)]).map Prod.snd) =
      obsPre ++ [(sT, i4e), (sU, i51), (sV, i53)] := by
    have hobs_snd : obsPre.map Prod.snd = instrsPre := by
      rw [hpre_obs]; exact observe_map_snd e.cpu instrsPre
    have hm2 : ((obsPre.map fun x => (x.1.rip, x.2)) ++ [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)]).map Prod.snd =
        instrsPre ++ [i4e, i51, i53] := by
      rw [List.map_append, List.map_map]
      have h1 : obsPre.map ((fun x : Val × Instr => x.2) ∘ fun x => (x.1.rip, x.2)) =
          obsPre.map Prod.snd := rfl
      rw [h1, hobs_snd]; rfl
    exact (congrArg (observe e.cpu) (hm2.trans hinstrs_eq)).trans hobs_full
  have hacc_full : accessList (obsPre ++ [(sT, i4e), (sU, i51), (sV, i53)]) =
      fullAccesses m a (e.cpu.regs.get .rsp) := by
    have haU : accessOf i4e sT = [⟨true, addr a.out, 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, val_add_zero, hsT_rdx]; rfl
    have haV : accessOf i51 sU = [] := by simp [accessOf, dataAccesses, operandAccess]
    have haF : accessOf i53 sV = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      have hrsp_v : sV.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hsV_other .rsp (by decide), hsU_regs, hsT_rsp]
      simp only [accessOf, dataAccesses, hrsp_v]; rfl
    rw [← hacc_eq]
    simp only [accessList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change accessList obsPre ++ (accessOf i4e sT ++ (accessOf i51 sU ++ accessOf i53 sV)) = _
    rw [hpre_acc, haU, haV, haF]
    simp
  have hperm := fullAccesses_perm m a (e.cpu.regs.get .rsp) hfit_st hfit_part hfit_cfg hfit_out
  have hreads_eq : (project e sf ((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)])).reads =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
        DataAccess.addresses).filter (pubFilter e) := by
    simp only [project, dataBytes, hobs_proj, hacc_full]; rfl
  have hwrites_eq : (project e sf ((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)])).writes =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
        DataAccess.addresses).filter (pubFilter e) := by
    simp only [project, dataBytes, hobs_proj, hacc_full]; rfl
  have hcalls_eq : (project e sf ((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)])).calls = [] := by
    simp only [project, hobs_proj]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · exact (hpre_noret x hx).1
    · rfl
    · rfl
    · rfl
  have hsteps_eq : (project e sf ((obsPre.map fun x => (x.1.rip, x.2)) ++
      [(sT.rip, i4e), (sU.rip, i51), (sV.rip, i53)])).steps = (fullInstrs m a).length := by
    simp only [project, ← hinstrs_eq, List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [hpre_obs, observe_length]
  refine ⟨sf, _, hfull_run, hcl, ?_, ?_, hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := fun h => by
          exfalso; apply h
          change (sf.regs.get .rax).toNat = 0
          rw [hsf_other .rax (by decide), hsV_rax]; rfl
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls_eq] at hc; simp at hc
        stack := ?_
        steps := by rw [hsteps_eq]; exact fullInstrs_len_le m a
        effects := rfl }
    · refine ⟨?_, ?_⟩
      · change (sf.regs.get .rax).toNat = Status.OK
        rw [hsf_other .rax (by decide), hsV_rax]; rfl
      · refine ⟨by cases isValidGenesisBool m a <;> decide, ?_⟩
        have hmem_sf : ∀ p, sf.mem.read p =
            (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).read p := by
          intro p; rw [hsf_mem, hsV_mem, hsU_mem']
        rw [← hres_eq]
        change readLE sf.mem.read a.out 8 = if resBool then 1 else 0
        have hread_eq := readLE_write8 e.cpu.mem a.out (if resBool then 1#64 else 0#64) hfit_out
        have hle_sf : readLE sf.mem.read a.out 8 =
            readLE (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).read a.out 8 := by
          have hN : ∀ w off, readLE sf.mem.read (a.out + off) w =
              readLE (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).read (a.out + off) w := by
            intro w; induction w with
            | zero => intro _; rfl
            | succ w ih =>
              intro off
              have hb : byteAt sf.mem.read (a.out + off) =
                  byteAt (e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64)).read (a.out + off) := by
                simp [byteAt, hmem_sf]
              have hadd : a.out + off + 1 = a.out + (off + 1) := by omega
              simp [readLE, hb, hadd, ih (off + 1)]
          exact hN 8 0
        rw [hle_sf]
        have hwr_eq : e.cpu.mem.writeSize .q (addr a.out) (if resBool then 1#64 else 0#64) =
            e.cpu.mem.writeN (addr a.out) (if resBool then 1#64 else 0#64) 8 := rfl
        rw [hwr_eq, hread_eq]
        cases resBool <;> decide
    · intro p hp
      rw [hwrites_eq] at hp
      simp only [List.mem_filter, List.mem_flatMap] at hp
      rcases hp with ⟨⟨acc, hacc, hpa⟩, _⟩
      simp only [beq_iff_eq] at hacc
      exact Or.inl ((hperm acc hacc.1).1 hacc.2 p hpa)
    · intro p hp
      rw [hreads_eq] at hp
      simp only [List.mem_filter, List.mem_flatMap] at hp
      rcases hp with ⟨⟨acc, hacc, hpa⟩, hpf⟩
      simp only [beq_iff_eq] at hacc
      rcases (hperm acc hacc.1).2 hacc.2 p hpa with hr | ⟨j, hj, rfl⟩
      · exact Or.inl hr
      · exfalso
        have hpf' : pubFilter e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) = false := by
          simp [pubFilter, hstk j hj]
        rw [hpf'] at hpf; cases hpf
    · intro p hnw _ _
      change sf.mem.read p = m p
      rw [hsf_mem, hsV_mem, hsU_mem', writeSize_q_unchanged e.cpu.mem a.out _ hfit_out p hnw]
      exact hmem0 p
    · simp only [project, hobs_proj]
      change stackUse e (obsPre ++ [(sT, i4e), (sU, i51), (sV, i53)]) ≤ 8
      apply stackUse_le_of_all
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hrsp_x : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        rcases hx with hx | rfl | rfl | rfl
        · exact hpre_rsp x hx
        · exact hsT_rsp
        · rw [hsU_regs, hsT_rsp]
        · rw [hsV_other .rsp (by decide), hsU_regs, hsT_rsp]
      rw [hrsp_x]
      change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8
      bv_omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsf_rip, hread_rsp_eq]
    · rw [hsf_rsp, hsV_other .rsp (by decide), hsU_regs, hsT_rsp]; rfl
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsf_other g hne_rsp, hsV_other g hne_rax, hsU_regs, hsT_cs g hg]
    · rw [hsf_df, hsV_df, show sU.flags.df = sT.flags.df from by rw [hsU_flags], hsT_df]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (pubFilter e) ∧
      (project e f trace).writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = (fullInstrs m a).length := by
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, _, hfit_out, _⟩
  rcases hvm with ⟨v, hv, hvp, hts, hfetch, hload_eq, hentry0, _⟩
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv hvp
  rw [hvb] at hts hfetch hload_eq
  rw [hvp] at hfetch
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded; rwa [hload_eq] at hl
  have hts84 : e.textSize = 84 := hts.trans (presetBytes_size a.preset)
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hlive0 := hadm.live
  have hpc0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, hentry0]
  have hdf0 := hadm.direction
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have hv := hadm.argValues 0 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, sysvArgRegs] using hv
  have hrsi0 : e.cpu.regs.get .rsi = addr a.config := by
    have hv := hadm.argValues 1 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, sysvArgRegs] using hv
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    have hv := hadm.argValues 2 (by simp [argsList, IsValidGenesisState.argsList])
    simpa [argsList, IsValidGenesisState.argsList, sysvArgRegs] using hv
  have hfit_gentime : Fits (a.state + genesisTimeOffset) 8 := by
    unfold Fits at hfit_st ⊢; have := genesis_time_fits a.preset; omega
  have hfit_mintime : Fits (a.config + configMinGenesisTimeOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_time_fits; omega
  have hfit_mincnt : Fits (a.config + configMinGenesisActiveValidatorCountOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_active_cnt_fits; omega
  have hfit_voff : Fits (a.state + validatorsOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := validators_offset_fits a.preset; omega
  have hfit_vcnt : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := validators_count_offset_fits a.preset; omega
  -- Pre-branch: i00, i02, i06
  have hf00 : e.fetch e.cpu = some i00 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0x00 i00
      hload0 hpc0 rfl (by rw [presetBytes_size a.preset]; decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have hstep1 := step_xor_zero_d .rax 2 e.cpu hlive0
  rw [← hs1] at hstep1
  rcases hstep1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_rax, hs1_other⟩
  have hs1_rip' : s1.rip = e.base + 0x02#64 := by
    rw [hs1_rip, hpc0]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := hs1_mem ▸ hload0
  have hf02 : e.fetch s1 = some i02 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x02 i02
      hs1_load hs1_rip' rfl (by rw [presetBytes_size a.preset]; decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i02 s1 := ⟨_, rfl⟩
  have hstep2 := step_mov_load_q .rcx .rdi (BitVec.ofNat 64 genesisTimeOffset) 4 s1 hs1_live
  rw [← hs2] at hstep2
  rcases hstep2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_flags, hs2_rcx, hs2_other⟩
  have hs2_rip' : s2.rip = e.base + 0x06#64 := by
    rw [hs2_rip, hs1_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rcx' : s2.regs.get .rcx = BitVec.ofNat 64 (genesisTime m a) := by
    rw [hs2_rcx, hs1_mem, hs1_other .rdi (by decide), hrdi0]
    rw [addr_add_nat _ _ (by unfold Fits at hfit_gentime; omega)]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_gentime
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := hs2_mem ▸ hs1_load
  have hf06 : e.fetch s2 = some i06 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x06 i06
      hs2_load hs2_rip' rfl (by rw [presetBytes_size a.preset]; decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i06 s2 := ⟨_, rfl⟩
  have hstep3 := step_cmp_rm .rcx .rsi (BitVec.ofNat 64 configMinGenesisTimeOffset) 7 s2 hs2_live
  rw [← hs3] at hstep3
  rcases hstep3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_ccb, _, hs3_regs⟩
  have hs3_rip' : s3.rip = e.base + 0x0d#64 := by
    rw [hs3_rip, hs2_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem0 : s3.mem = e.cpu.mem := hs3_mem.trans (hs2_mem.trans hs1_mem)
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := hs3_mem ▸ hs2_load
  have hs3_rsi : s3.regs.get .rsi = addr a.config := by
    rw [hs3_regs, hs2_other .rsi (by decide), hs1_other .rsi (by decide), hrsi0]
  have hs3_rdx : s3.regs.get .rdx = addr a.out := by
    rw [hs3_regs, hs2_other .rdx (by decide), hs1_other .rdx (by decide), hrdx0]
  have hs3_rdi : s3.regs.get .rdi = addr a.state := by
    rw [hs3_regs, hs2_other .rdi (by decide), hs1_other .rdi (by decide), hrdi0]
  have hs3_rax : s3.regs.get .rax = 0#64 := by
    rw [hs3_regs, hs2_other .rax (by decide), hs1_rax]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_regs, hs2_other .rsp (by decide), hs1_other .rsp (by decide)]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .rcx ∧ g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    rw [hs3_regs, hs2_other g hne.1, hs1_other g hne.2]
  have hs2_read_min : s2.mem.readSize .q (s2.regs.get .rsi + BitVec.ofNat 64 configMinGenesisTimeOffset) =
      BitVec.ofNat 64 (minGenesisTime m a) := by
    rw [hs2_mem, hs1_mem, hs2_other .rsi (by decide), hs1_other .rsi (by decide), hrsi0]
    rw [addr_add_nat _ _ (by unfold Fits at hfit_mintime; omega)]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_mintime
  have hgent_lt : genesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hmint_lt : minGenesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hs3_ccb' : Cc.eval .b s3.flags = decide (genesisTime m a < minGenesisTime m a) := by
    rw [hs3_ccb, hs2_rcx', hs2_read_min, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hgent_lt, Nat.mod_eq_of_lt hmint_lt]
  have ha0 : accessOf i00 e.cpu = [] := by simp [accessOf, dataAccesses, operandAccess]
  have ha1 : accessOf i02 s1 = [⟨false, addr (a.state + genesisTimeOffset), 8⟩] := by
    have h : s1.regs.get .rdi + BitVec.ofNat 64 genesisTimeOffset = addr (a.state + genesisTimeOffset) := by
      rw [hs1_other .rdi (by decide), hrdi0, addr_add_nat _ _ (by unfold Fits at hfit_gentime; omega)]
    dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, h]; rfl
  have ha2 : accessOf i06 s2 = [⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩] := by
    have h : s2.regs.get .rsi + BitVec.ofNat 64 configMinGenesisTimeOffset =
        addr (a.config + configMinGenesisTimeOffset) := by
      rw [hs2_other .rsi (by decide), hs1_other .rsi (by decide), hrsi0,
        addr_add_nat _ _ (by unfold Fits at hfit_mintime; omega)]
    dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, h]; rfl
  have hf0d : e.fetch s3 = some i0d := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x0d i0d
      hs3_load hs3_rip' rfl (by rw [presetBytes_size a.preset]; decide)
  have hcan4e : canonical (s3.rip + 2#64 + 0x3f#64) = true := by
    rw [hs3_rip', BitVec.add_assoc, BitVec.add_assoc,
      show (0x0d#64 + (2#64 + 0x3f#64) : Val) = BitVec.ofNat 64 0x4e by decide]
    exact bytesLoaded_canonical_at hload0 0x4e (by rw [presetBytes_size a.preset]; decide)
  by_cases hlt_gt : genesisTime m a < minGenesisTime m a
  · have hs3_ccb_true : Cc.eval .b s3.flags = true := hs3_ccb' ▸ decide_eq_true hlt_gt
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i0d s3 := ⟨_, rfl⟩
    have hstep4 := step_jcc_taken .b 0x3f#64 2 s3 hs3_live hs3_ccb_true hcan4e
    rw [← hs4] at hstep4
    rcases hstep4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩
    have hs4_rip' : s4.rip = e.base + 0x4e#64 := by
      rw [hs4_rip, hs3_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hres_false : false = isValidGenesisBool m a := by
      rw [isValidGenesisBool_eq]
      exact (decide_eq_false (by omega)).symm
    have hpre_run : Run e.fetch e.cpu
        ([(e.cpu, i00), (s1, i02), (s2, i06), (s3, i0d)].map fun x => (x.1.rip, x.2)) s4 := by
      simp only [List.map_cons, List.map_nil]
      exact run_cons hlive0 hf00 rfl hs1 (run_cons hs1_live hf02 rfl hs2
        (run_cons hs2_live hf06 rfl hs3 (run_cons hs3_live hf0d rfl hs4 (.nil s4))))
    have hpre_obs : [(e.cpu, i00), (s1, i02), (s2, i06), (s3, i0d)] =
        observe e.cpu [i00, i02, i06, i0d] := by
      simp only [observe]; rw [← hs1, ← hs2, ← hs3]
    have hpre_acc : accessList [(e.cpu, i00), (s1, i02), (s2, i06), (s3, i0d)] =
        [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
         ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩] := by
      have ha3 : accessOf i0d s3 = [] := by simp [accessOf, dataAccesses]
      simp [accessList, List.flatMap_cons, ha0, ha1, ha2, ha3]
    exact eval_tail e m a hadm hbound hfit_st hfit_part hfit_cfg hfit_out hfetch hload0 hts84 hmem0
      s4 false [(e.cpu, i00), (s1, i02), (s2, i06), (s3, i0d)]
      [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
       ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩]
      [i00, i02, i06, i0d]
      (by simp only [List.foldl_cons, List.foldl_nil]; rw [← hs1, ← hs2, ← hs3, ← hs4])
      hpre_run hpre_obs hpre_acc
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rfl
        · exact hs1_other .rsp (by decide)
        · rw [hs2_other .rsp (by decide), hs1_other .rsp (by decide)]
        · exact hs3_rsp)
      hs4_live hs4_rip' (hs4_mem.trans hs3_mem0) (hs4_df.trans (hs3_df.trans (hs2_flags ▸ hs1_df.trans hdf0)))
      (by rw [hs4_regs, hs3_rax]; rfl)
      (by rw [hs4_regs, hs3_rdx])
      (by rw [hs4_regs, hs3_rsp])
      (fun g hg => by rw [hs4_regs]; exact hs3_cs g hg)
      hres_false
      (by unfold fullInstrs; rw [ite_eq_left hlt_gt]; rfl)
      (by unfold fullAccesses; rw [ite_eq_left hlt_gt]; rfl)
  · have hs3_ccb_false : Cc.eval .b s3.flags = false := hs3_ccb' ▸ (decide_eq_false hlt_gt)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i0d s3 := ⟨_, rfl⟩
    have hstep4 := step_jcc_fall .b 0x3f#64 2 s3 hs3_live hs3_ccb_false
    rw [← hs4] at hstep4
    rcases hstep4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩
    have hs4_rip' : s4.rip = e.base + 0x0f#64 := by
      rw [hs4_rip, hs3_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := hs4_mem ▸ hs3_load
    have hf0f : e.fetch s4 = some (i0f a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x0f (i0f a.preset)
        hs4_load hs4_rip' rfl (by rw [presetBytes_size a.preset]; simp)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step (i0f a.preset) s4 := ⟨_, rfl⟩
    have hstep5 := step_mov_load_q .r9 .rdi (BitVec.ofNat 64 (validatorsCountOffset a.preset)) 7 s4 hs4_live
    rw [← hs5] at hstep5
    rcases hstep5 with ⟨hs5_live, hs5_mem, hs5_rip, hs5_flags, hs5_r9, hs5_other⟩
    have hs5_rip' : s5.rip = e.base + 0x16#64 := by
      rw [hs5_rip, hs4_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_r9' : s5.regs.get .r9 = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs5_r9, hs4_mem, hs3_mem0, hs4_regs, hs3_rdi]
      rw [addr_add_nat _ _ (by unfold Fits at hfit_vcnt; omega)]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_vcnt
    have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := hs5_mem ▸ hs4_load
    have hf16 : e.fetch s5 = some (i16 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x16 (i16 a.preset)
        hs5_load hs5_rip' rfl (by rw [presetBytes_size a.preset]; simp)
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step (i16 a.preset) s5 := ⟨_, rfl⟩
    have hstep6 := step_mov_load_q .r8 .rdi (BitVec.ofNat 64 (validatorsOffset a.preset)) 7 s5 hs5_live
    rw [← hs6] at hstep6
    rcases hstep6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_flags, hs6_r8, hs6_other⟩
    have hs6_rip' : s6.rip = e.base + 0x1d#64 := by
      rw [hs6_rip, hs5_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_r8' : s6.regs.get .r8 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
      rw [hs6_r8, hs5_mem, hs4_mem, hs3_mem0, hs5_other .rdi (by decide), hs4_regs, hs3_rdi]
      rw [addr_add_nat _ _ (by unfold Fits at hfit_voff; omega)]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_voff
    have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := hs6_mem ▸ hs5_load
    have hf1d : e.fetch s6 = some i1d := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x1d i1d
        hs6_load hs6_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i1d s6 := ⟨_, rfl⟩
    have hstep7 := step_add_reg_reg_q .r8 .rdi 3 s6 hs6_live
    rw [← hs7] at hstep7
    rcases hstep7 with ⟨hs7_live, hs7_mem, hs7_rip, hs7_df, hs7_r8, hs7_other⟩
    have hs7_rip' : s7.rip = e.base + 0x20#64 := by
      rw [hs7_rip, hs6_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_r8' : s7.regs.get .r8 = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
      rw [hs7_r8, hs6_r8', hs6_other .rdi (by decide), hs5_other .rdi (by decide), hs4_regs, hs3_rdi]
      simp only [Nat.mul_zero, Nat.add_zero, addr, Lantern.Reference.addr, BitVec.add_comm, ← BitVec.ofNat_add]
    have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := hs7_mem ▸ hs6_load
    have hf20 : e.fetch s7 = some i20 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 0x20 i20
        hs7_load hs7_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i20 s7 := ⟨_, rfl⟩
    have hstep8 := step_xor_zero_d .rcx 2 s7 hs7_live
    rw [← hs8] at hstep8
    rcases hstep8 with ⟨hs8_live, hs8_mem, hs8_rip, hs8_df, hs8_rcx, hs8_other⟩
    have hs8_rip' : s8.rip = e.base + 0x22#64 := by
      rw [hs8_rip, hs7_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hvcnt_bound : 0 + validatorsCount m a < 2 ^ 64 := by
      unfold Fits at hfit_part; unfold validatorMemBytes at hfit_part; omega
    have hloop := loop_eval e m a hfetch hload0 hmem0 hfit_part (validatorsCount m a) 0 0 s8
      (Nat.zero_add _) hvcnt_bound hs8_live hs8_rip'
      (hs8_mem.trans (hs7_mem.trans (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans hs3_mem0)))))
      (hs8_df.trans (hs7_df.trans (hs6_flags ▸ hs5_flags ▸ hs4_df.trans (hs3_df.trans (hs2_flags ▸ hs1_df.trans hdf0)))))
      (by rw [hs8_other .r8 (by decide), hs7_r8'])
      (by rw [hs8_other .r9 (by decide), hs7_other .r9 (by decide), hs6_other .r9 (by decide), hs5_r9'])
      (by rw [hs8_rcx])
      (by rw [hs8_other .rsi (by decide), hs7_other .rsi (by decide), hs6_other .rsi (by decide), hs5_other .rsi (by decide), hs4_regs, hs3_rsi])
      (by rw [hs8_other .rdx (by decide), hs7_other .rdx (by decide), hs6_other .rdx (by decide), hs5_other .rdx (by decide), hs4_regs, hs3_rdx])
      (by rw [hs8_other .rax (by decide), hs7_other .rax (by decide), hs6_other .rax (by decide), hs5_other .rax (by decide), hs4_regs, hs3_rax])
      (by rw [hs8_other .rsp (by decide), hs7_other .rsp (by decide), hs6_other .rsp (by decide), hs5_other .rsp (by decide), hs4_regs, hs3_rsp])
      (fun g hg => by
        have hne : g ≠ .rcx ∧ g ≠ .r8 ∧ g ≠ .r9 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
        rw [hs8_other g hne.1, hs7_other g hne.2.1, hs6_other g hne.2.1, hs5_other g hne.2.2, hs4_regs]
        exact hs3_cs g hg)
    rcases hloop with ⟨sL, hsL_eq, hloop_run, hsL_live, hsL_rip, hsL_mem, hsL_df, hsL_rcx,
      hsL_rsi, hsL_rdx, hsL_rax, hsL_rsp, hsL_cs, hloop_noret, hloop_rsp, hloop_acc⟩
    have hsL_load : bytesLoaded (presetBytes a.preset) e.base sL.mem := hsL_mem ▸ hload0
    have hf44 : e.fetch sL = some i44 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sL 0x44 i44
        hsL_load hsL_rip rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨sM, hsM⟩ : ∃ sM, sM = X86.step i44 sL := ⟨_, rfl⟩
    have hstepM := step_cmp_rm .rcx .rsi (BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset) 7 sL hsL_live
    rw [← hsM] at hstepM
    rcases hstepM with ⟨hsM_live, hsM_mem, hsM_rip, hsM_df, _, hsM_ccae, hsM_regs⟩
    have hsM_rip' : sM.rip = e.base + 0x4b#64 := by
      rw [hsM_rip, hsL_rip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hsM_load : bytesLoaded (presetBytes a.preset) e.base sM.mem := hsM_mem ▸ hsL_load
    have hsL_read_mincnt : sL.mem.readSize .q (sL.regs.get .rsi + BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset) =
        BitVec.ofNat 64 (minGenesisActiveValidatorCount m a) := by
      rw [hsL_mem, hsL_rsi, addr_add_nat _ _ (by unfold Fits at hfit_mincnt; omega)]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_mincnt
    have hca_lt : countActive m a < 2 ^ 64 := by
      have h1 := countActiveRem_le m a (validatorsCount m a) 0 0
      change countActive m a ≤ 0 + validatorsCount m a at h1
      omega
    have hmc_lt : minGenesisActiveValidatorCount m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
    have hsM_ccae' : Cc.eval .ae sM.flags =
        decide (minGenesisActiveValidatorCount m a ≤ countActive m a) := by
      rw [hsM_ccae, hsL_rcx, hsL_read_mincnt]
      change decide ((BitVec.ofNat 64 (minGenesisActiveValidatorCount m a)).toNat ≤
        (BitVec.ofNat 64 (countActive m a)).toNat) = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmc_lt, Nat.mod_eq_of_lt hca_lt]
    have hf4b : e.fetch sM = some i4b := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sM 0x4b i4b
        hsM_load hsM_rip' rfl (by rw [presetBytes_size a.preset]; decide)
    obtain ⟨sN, hsN⟩ : ∃ sN, sN = X86.step i4b sM := ⟨_, rfl⟩
    have hstepN := step_setae_rax sM hsM_live (by rw [hsM_regs, hsL_rax])
    rw [← hsN] at hstepN
    rcases hstepN with ⟨hsN_live, hsN_mem, hsN_rip, hsN_df, hsN_rax, hsN_other⟩
    have hsN_rip' : sN.rip = e.base + 0x4e#64 := by
      rw [hsN_rip, hsM_rip']; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hres_eq : decide (minGenesisActiveValidatorCount m a ≤ countActive m a) = isValidGenesisBool m a := by
      rw [isValidGenesisBool_eq]
      have hge : minGenesisTime m a ≤ genesisTime m a := by omega
      simp [hge]
    have ha4 : accessOf (i0f a.preset) s4 = [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] := by
      have h : s4.regs.get .rdi + BitVec.ofNat 64 (validatorsCountOffset a.preset) =
          addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs4_regs, hs3_rdi, addr_add_nat _ _ (by unfold Fits at hfit_vcnt; omega)]
      dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, h]; rfl
    have ha5 : accessOf (i16 a.preset) s5 = [⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] := by
      have h : s5.regs.get .rdi + BitVec.ofNat 64 (validatorsOffset a.preset) =
          addr (a.state + validatorsOffset a.preset) := by
        rw [hs5_other .rdi (by decide), hs4_regs, hs3_rdi, addr_add_nat _ _ (by unfold Fits at hfit_voff; omega)]
      dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, h]; rfl
    have haM : accessOf i44 sL = [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩] := by
      have h : sL.regs.get .rsi + BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset =
          addr (a.config + configMinGenesisActiveValidatorCountOffset) := by
        rw [hsL_rsi, addr_add_nat _ _ (by unfold Fits at hfit_mincnt; omega)]
      dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD]; simp only [Bool.false_eq_true, ite_false]; rw [val_add_zero, h]; rfl
    let pre8 := [i00, i02, i06, i0d, i0f a.preset, i16 a.preset, i1d, i20]
    let obs8 := [(e.cpu, i00), (s1, i02), (s2, i06), (s3, i0d), (s4, i0f a.preset),
      (s5, i16 a.preset), (s6, i1d), (s7, i20)]
    let obsPre := obs8 ++ observe s8 (loopInstrs m a 0 (validatorsCount m a)) ++ [(sL, i44), (sM, i4b)]
    have hs8_fold : s8 = pre8.foldl (fun st i => X86.step i st) e.cpu := by
      simp only [pre8, List.foldl_cons, List.foldl_nil]
      rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7, ← hs8]
    have hsN_fold : sN = (pre8 ++ loopInstrs m a 0 (validatorsCount m a) ++ [i44, i4b]).foldl
        (fun st i => X86.step i st) e.cpu := by
      rw [List.foldl_append, List.foldl_append, ← hs8_fold, ← hsL_eq]
      simp only [List.foldl_cons, List.foldl_nil]; rw [← hsM, ← hsN]
    have hobs8 : obs8 = observe e.cpu pre8 := by
      simp only [pre8, obs8, observe]; rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
    have hobsPre : obsPre = observe e.cpu (pre8 ++ loopInstrs m a 0 (validatorsCount m a) ++ [i44, i4b]) := by
      rw [observe_append, observe_append, List.foldl_append, ← hs8_fold, ← hsL_eq, ← hobs8]
      simp only [observe]; rw [← hsM]
    have hpre8_run : Run e.fetch e.cpu (obs8.map fun x => (x.1.rip, x.2)) s8 := by
      simp only [obs8, List.map_cons, List.map_nil]
      exact run_cons hlive0 hf00 rfl hs1 (run_cons hs1_live hf02 rfl hs2
        (run_cons hs2_live hf06 rfl hs3 (run_cons hs3_live hf0d rfl hs4
          (run_cons hs4_live hf0f rfl hs5 (run_cons hs5_live hf16 rfl hs6
            (run_cons hs6_live hf1d rfl hs7 (run_cons hs7_live hf20 rfl hs8 (.nil s8))))))))
    have hpost_run : Run e.fetch sL ([(sL.rip, i44), (sM.rip, i4b)]) sN :=
      run_cons hsL_live hf44 rfl hsM (run_cons hsM_live hf4b rfl hsN (.nil sN))
    have hfull_pre_run : Run e.fetch e.cpu (obsPre.map fun x => (x.1.rip, x.2)) sN := by
      rw [show obsPre = (obs8 ++ observe s8 (loopInstrs m a 0 (validatorsCount m a))) ++ [(sL, i44), (sM, i4b)] from rfl]
      rw [List.map_append, List.map_append]
      exact (hpre8_run.append hloop_run).append hpost_run
    have hacc_pre : accessList obsPre =
        [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
         ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ++
          loopAccesses m a 0 (validatorsCount m a) ++
          [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩] := by
      simp only [obsPre, accessList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
      have ha3 : accessOf i0d s3 = [] := by simp [accessOf, dataAccesses]
      have ha6 : accessOf i1d s6 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have ha7 : accessOf i20 s7 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have haN : accessOf i4b sM = [] := by simp [accessOf, dataAccesses, operandAccess]
      change (accessOf i00 e.cpu ++ (accessOf i02 s1 ++ (accessOf i06 s2 ++ (accessOf i0d s3 ++
        (accessOf (i0f a.preset) s4 ++ (accessOf (i16 a.preset) s5 ++ (accessOf i1d s6 ++ accessOf i20 s7))))))) ++
        accessList (observe s8 (loopInstrs m a 0 (validatorsCount m a))) ++
        (accessOf i44 sL ++ accessOf i4b sM) = _
      rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hloop_acc, haM, haN]
      simp
    exact eval_tail e m a hadm hbound hfit_st hfit_part hfit_cfg hfit_out hfetch hload0 hts84 hmem0
      sN (decide (minGenesisActiveValidatorCount m a ≤ countActive m a))
      obsPre _ (pre8 ++ loopInstrs m a 0 (validatorsCount m a) ++ [i44, i4b])
      hsN_fold hfull_pre_run hobsPre hacc_pre
      (fun x hx => by
        simp only [obsPre, List.mem_append, obs8, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (hx | hx) | (rfl | rfl)
        · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        · exact hloop_noret x hx
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩)
      (fun x hx => by
        simp only [obsPre, List.mem_append, obs8, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (hx | hx) | (rfl | rfl)
        · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact hs1_other .rsp (by decide)
          · rw [hs2_other .rsp (by decide), hs1_other .rsp (by decide)]
          · exact hs3_rsp
          · rw [hs4_regs, hs3_rsp]
          · rw [hs5_other .rsp (by decide), hs4_regs, hs3_rsp]
          · rw [hs6_other .rsp (by decide), hs5_other .rsp (by decide), hs4_regs, hs3_rsp]
          · rw [hs7_other .rsp (by decide), hs6_other .rsp (by decide), hs5_other .rsp (by decide), hs4_regs, hs3_rsp]
        · exact hloop_rsp x hx
        · exact hsL_rsp
        · rw [hsM_regs, hsL_rsp])
      hsN_live hsN_rip' (hsN_mem.trans (hsM_mem.trans hsL_mem))
      (hsN_df.trans (hsM_df.trans hsL_df))
      (hsN_rax.trans (by rw [hsM_ccae']))
      (by rw [hsN_other .rdx (by decide), hsM_regs, hsL_rdx])
      (by rw [hsN_other .rsp (by decide), hsM_regs, hsL_rsp])
      (fun g hg => by
        have hne : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hsN_other g hne, hsM_regs]; exact hsL_cs g hg)
      hres_eq
      (by unfold fullInstrs; rw [ite_eq_right hlt_gt]; simp only [pre8, List.append_assoc, List.cons_append, List.nil_append])
      (by unfold fullAccesses; rw [ite_eq_right hlt_gt]; simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩
    ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f₂', tr₂', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr2 hc2
  rcases hent1 with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, _⟩
  have hgt_eq : genesisTime m₁ a = genesisTime m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (genesis_time_fits a.preset) j hj)) (fun h => h)
  have hmt_eq : minGenesisTime m₁ a = minGenesisTime m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inr (Or.inr (within_config_field_add a hfit_cfg min_genesis_time_fits j hj))) (fun h => h)
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (validators_offset_fits a.preset) j hj)) (fun h => h)
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (validators_count_offset_fits a.preset) j hj)) (fun h => h)
  have hv_act_eq : ∀ idx < validatorsCount m₁ a,
      validatorActivationEpoch m₁ a idx = validatorActivationEpoch m₂ a idx := by
    intro idx hidx
    change u64At m₁ (a.state + validatorsPartOffset m₁ a + validatorMemBytes * idx + validatorActivationEpochOffset) =
      u64At m₂ (a.state + validatorsPartOffset m₂ a + validatorMemBytes * idx + validatorActivationEpochOffset)
    rw [← hpo_eq]
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_validator_field_add m₁ a hfit_part hidx
      (by unfold validatorMemBytes validatorActivationEpochOffset; omega) j hj))) (fun h => h)
  have hv_ex_eq : ∀ idx < validatorsCount m₁ a,
      validatorExitEpoch m₁ a idx = validatorExitEpoch m₂ a idx := by
    intro idx hidx
    change u64At m₁ (a.state + validatorsPartOffset m₁ a + validatorMemBytes * idx + validatorExitEpochOffset) =
      u64At m₂ (a.state + validatorsPartOffset m₂ a + validatorMemBytes * idx + validatorExitEpochOffset)
    rw [← hpo_eq]
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_validator_field_add m₁ a hfit_part hidx
      (by unfold validatorMemBytes validatorExitEpochOffset; omega) j hj))) (fun h => h)
  have hvaddr_eq : ∀ idx, validatorAddr m₁ a idx = validatorAddr m₂ a idx := by
    intro idx
    change a.state + validatorsPartOffset m₁ a + validatorMemBytes * idx =
      a.state + validatorsPartOffset m₂ a + validatorMemBytes * idx
    rw [hpo_eq]
  have hloop_acc_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro idx hsum
      have hact := hv_act_eq idx (by omega)
      simp only [loopAccesses, loopIterAccesses, hact, hvaddr_eq, ih (idx + 1) (by omega)]
  have hloop_ins_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopInstrs m₁ a idx rem = loopInstrs m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro idx hsum
      have hact := hv_act_eq idx (by omega)
      have hex := hv_ex_eq idx (by omega)
      simp only [loopInstrs, loopIterInstrs, hact, hex, ih (idx + 1) (by omega)]
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hloop_acc0 : loopAccesses m₁ a 0 (validatorsCount m₁ a) = loopAccesses m₂ a 0 (validatorsCount m₂ a) := by
    rw [← hvc_eq]; exact hloop_acc_eq (validatorsCount m₁ a) 0 (Nat.zero_add _)
  have hloop_ins0 : loopInstrs m₁ a 0 (validatorsCount m₁ a) = loopInstrs m₂ a 0 (validatorsCount m₂ a) := by
    rw [← hvc_eq]; exact hloop_ins_eq (validatorsCount m₁ a) 0 (Nat.zero_add _)
  have hacc_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) = fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    unfold fullAccesses
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true, hrsp_eq]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, hrsp_eq, hloop_acc0]
  have hins_eq : fullInstrs m₁ a = fullInstrs m₂ a := by
    unfold fullInstrs
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, hloop_ins0]
  have hpf := pubFilter_eq hpub
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2,
    hacc_eq, hins_eq, hpf]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem readSize_q_eq_of_agree (m₁ m₂ : Mem) (p : Val)
    (h : ∀ j < 8, m₁.read (p + BitVec.ofNat 64 j) = m₂.read (p + BitVec.ofNat 64 j)) :
    m₁.readSize .q p = m₂.readSize .q p := by
  have hN : ∀ n ≤ 8, ∀ off,
      (∀ j < n, m₁.read (p + BitVec.ofNat 64 (off + j)) = m₂.read (p + BitVec.ofNat 64 (off + j))) →
      m₁.readN (p + BitVec.ofNat 64 off) n = m₂.readN (p + BitVec.ofNat 64 off) n := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off ha
      simp only [Mem.readN]
      have h0 := ha 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih' := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using ha (j + 1) (by omega))
      have hadd : p + BitVec.ofNat 64 off + 1 = p + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [h0, hadd, ih']
  unfold Mem.readSize
  have h0add : p = p + BitVec.ofNat 64 0 := (BitVec.add_zero p).symm
  rw [h0add]
  exact hN 8 (Nat.le_refl 8) 0 (fun j hj => by simpa only [Nat.zero_add] using h j hj)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x110000, 0x200000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem : Mem := mem0.writeSize .q (addr (a.state + validatorsOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let m : Lantern.Reference.Memory := mem.read
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.config)).set .rdx (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes1.size }
  let e : Env :=
    { base := base
      textSize := bytes1.size
      fetch := fetchAt bytes1 (instrAt .minimal) base
      loaded := bytesLoaded bytes1 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hmk : bytesLoaded bytes1 base mem0 :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hload : bytesLoaded bytes1 base mem := by
    refine ⟨hmk.1, fun k => ?_⟩
    have hk : k.val < 84 := by simpa [show bytes1.size = 84 by decide] using k.isLt
    have hnw : ¬Within (a.state + validatorsOffset .minimal) 8 (base + BitVec.ofNat 64 k.val) := by
      change ¬(0x100000 + 0x1128 ≤ (base + BitVec.ofNat 64 k.val).toNat ∧
        (base + BitVec.ofNat 64 k.val).toNat < 0x100000 + 0x1128 + 8)
      have hkb : (base + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
        dsimp only [base]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hkb]; omega
    refine ⟨(hmk.2 k).1, ?_⟩
    rw [show mem = mem0.writeSize .q (addr (a.state + validatorsOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) from rfl]
    rw [writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ hnw]
    exact (hmk.2 k).2
  have hmk_outside : ∀ p : Val, (∀ i : Fin bytes1.size, p ≠ base + BitVec.ofNat 64 i.val) →
      (mkCodeMem base bytes1).read p = 0#8 := by
    intro p hp
    unfold mkCodeMem Mem.read
    have hnone : ((List.finRange bytes1.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes1[i.val].toNat)).find? (fun x => x.1 == p) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_map, List.mem_finRange] at hx
      rcases hx with ⟨i, _, rfl⟩
      simp [beq_iff_eq, (hp i).symm]
    rw [hnone]; rfl
  have hpart_off : validatorsPartOffset m a = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt
    change readLE mem.read (a.state + validatorsOffset .minimal) 8 = beaconStateMinBytes .minimal
    have hwr : mem = mem0.writeN (addr (a.state + validatorsOffset .minimal))
        (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) 8 := rfl
    rw [hwr, readLE_write8 mem0 _ _ (by unfold Fits a validatorsOffset; decide)]
    decide
  have hvcnt : validatorsCount m a = 0 := by
    unfold validatorsCount validatorsCountAt
    change readLE mem.read (a.state + validatorsCountOffset .minimal) 8 = 0
    have h0 : ∀ j < 8, mem.read (addr (a.state + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      dsimp only [mem]
      have hnw : ¬Within (a.state + validatorsOffset .minimal) 8
          (addr (a.state + validatorsCountOffset .minimal + j)) := by
        unfold Within addr
        simp only [a, validatorsCountOffset, validatorsOffset]
        have hlt : 0x100000 + (0x1128 + 8) + j < 2 ^ 64 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        omega
      rw [writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ hnw]
      apply hmk_outside
      intro i heq
      have h1 := congrArg BitVec.toNat heq
      have hilt : i.val < 84 := by simpa [show bytes1.size = 84 by decide] using i.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base, addr, a, validatorsCountOffset, validatorsOffset] at h1
      omega
    have hz : ∀ w ≤ 8, ∀ off, (∀ j < w, mem.read (addr (a.state + validatorsCountOffset .minimal + off + j)) = 0#8) →
        readLE mem.read (a.state + validatorsCountOffset .minimal + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro hw off hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt mem.read (a.state + validatorsCountOffset .minimal + off)).toNat = 0 := by
          simp [byteAt, hb0]
        have hrest := ih (by omega) (off + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
        have hrest' : readLE mem.read (a.state + validatorsCountOffset .minimal + off + 1) w = 0 := by
          simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    exact hz 8 (Nat.le_refl 8) 0 (fun j hj => by simpa using h0 j hj)
  have hv : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, m, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide, ?_, ?_, ?_,
      by decide, by unfold Fits a configSize; decide, by decide, by unfold Fits a; decide,
      by unfold Apart a beaconStateMinBytes; decide, ?_, by unfold Apart a configSize; decide⟩
    · rw [hpart_off]; decide
    · rw [hpart_off]; decide
    · rw [hpart_off, hvcnt]; unfold Fits a beaconStateMinBytes; decide
    · rw [hpart_off, hvcnt]; unfold Apart a beaconStateMinBytes; decide
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, IsValidGenesisState.argsList, a] at hx
          rcases hx with h | h | h <;> rw [h] <;> decide
        argValues := fun i hi => by
          match i, hi with
          | 0, _ => simp [e, cpu, regs, argsList, IsValidGenesisState.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 1, _ => simp [e, cpu, regs, argsList, IsValidGenesisState.argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
          | 2, _ => simp [e, cpu, regs, argsList, IsValidGenesisState.argsList, a, sysvArgRegs, Regs.get_set_same]
          | _ + 3, hi => exfalso; simp [argsList, IsValidGenesisState.argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr1 : mem.readSize .q rsp = mem0.readSize .q rsp := by
            exact readSize_q_eq_of_agree mem mem0 rsp (fun j hj =>
              writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ (by
                unfold Within a validatorsOffset rsp; bv_omega))
          have hr0 : mem0.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr1, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 84
            bv_omega
          · dsimp only [spec, IsValidGenesisState.spec, readable]
            rw [hpart_off, hvcnt]
            unfold Within a beaconStateMinBytes configSize
            bv_omega
          · dsimp only [spec, IsValidGenesisState.spec, writable]
            unfold Within a; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 84
          unfold Within a at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.Proofs.X86_64.lantern_is_valid_genesis_state

namespace Lantern.X86_64.lantern_is_valid_genesis_state

abbrev machine := Lantern.Proofs.X86_64.lantern_is_valid_genesis_state.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_valid_genesis_state.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_is_valid_genesis_state.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_is_valid_genesis_state.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_is_valid_genesis_state.nonVacuity

end Lantern.X86_64.lantern_is_valid_genesis_state
