import LanternReference.InitiateBuilderExit
import LanternModels.X86_64.lantern_initiate_builder_exitImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_initiate_builder_exit` (`fork` object, 77 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_initiate_builder_exit

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_initiate_builder_exit
open Lantern.Reference
open Lantern.Reference.InitiateBuilderExit
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.InitiateBuilderExit.spec
abbrev argsList := Lantern.Reference.InitiateBuilderExit.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 77 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 : Instr :=
  ⟨.mov .q (.mem { base := some .rcx }) (.imm 0#64), 7⟩
private def i1 : Instr :=
  ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i2 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i3 : Instr :=
  ⟨.jcc .ae 0x30#64, 2⟩
private def i4 : Instr :=
  ⟨.imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes)), 4⟩
private def i5 (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private def i6 : Instr :=
  ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i7 : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := BitVec.ofNat 64 stateSlotOffset }), 4⟩
private def i8 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i9 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdx, disp := BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset }), 7⟩
private def i10 : Instr :=
  ⟨.jcc .b 0x07#64, 2⟩
private def i11 : Instr :=
  ⟨.mov .q (.mem { base := some .r9, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }) (.reg .rax), 4⟩
private abbrev i12 : Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i13 : Instr :=
  ⟨.ret, 1⟩
private def i14 : Instr :=
  ⟨.mov .q (.mem { base := some .rcx }) (.imm 4#64), 7⟩
private abbrev i15 : Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i16 : Instr :=
  ⟨.ret, 1⟩
private def i17 : Instr :=
  ⟨.mov .q (.mem { base := some .rcx }) (.imm 0x1f#64), 7⟩
private abbrev i18 : Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i19 : Instr :=
  ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x07 => some i1
  | 0x0a => some (i2 p)
  | 0x11 => some i3
  | 0x13 => some i4
  | 0x17 => some (i5 p)
  | 0x1e => some i6
  | 0x21 => some i7
  | 0x25 => some (i8 p)
  | 0x29 => some i9
  | 0x30 => some i10
  | 0x32 => some i11
  | 0x36 => some i12
  | 0x38 => some i13
  | 0x39 => some i14
  | 0x40 => some i15
  | 0x42 => some i16
  | 0x43 => some i17
  | 0x4a => some i18
  | 0x4c => some i19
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

private theorem state_slot_offset_fits (p : Preset) :
    stateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem config_delay_offset_fits :
    configMinBuilderWithdrawabilityDelayOffset + 8 ≤ CONFIG_SIZE := by
  decide

private theorem within_state_field_add (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  have h1 : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (a.state + off) j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem within_config_field_add (a : Args)
    (hfit : Fits a.config CONFIG_SIZE)
    (j : Nat) (hj : j < 8) :
    Within a.config CONFIG_SIZE
      (addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j) := by
  have h1 : a.config + configMinBuilderWithdrawabilityDelayOffset + j < 2 ^ 64 := by
    unfold Fits at hfit; have := config_delay_offset_fits; omega
  rw [addr_add_nat (a.config + configMinBuilderWithdrawabilityDelayOffset) j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have := config_delay_offset_fits; omega

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr a + BitVec.ofNat 64 j) = m₂ (addr a + BitVec.ofNat 64 j)) :
    u64At m₁ a = u64At m₂ a := by
  have hN : ∀ n ≤ 8, ∀ off,
      (∀ j < n, m₁ (addr (a + off) + BitVec.ofNat 64 j) =
        m₂ (addr (a + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (a + off) n = readLE m₂ (a + off) n := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 : byteAt m₁ (a + off) = byteAt m₂ (a + off) := by
        have hb := hsub 0 (by omega)
        simp only [BitVec.add_zero] at hb
        exact congrArg UInt8.ofBitVec hb
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have heq : addr (a + (off + 1)) + BitVec.ofNat 64 j =
            addr (a + off) + BitVec.ofNat 64 (j + 1) := by
          simp only [addr]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [heq]
        exact hsub (j + 1) (by omega))
      have hrest' : readLE m₁ (a + off + 1) n = readLE m₂ (a + off + 1) n := by
        simpa [Nat.add_assoc] using hrest
      unfold readLE
      rw [h0, hrest']
  simpa [u64At] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem readSize_eq_of_agree {mem₁ mem₂ : Mem} {a : Val}
    (h : ∀ j < 8, mem₁.read (a + BitVec.ofNat 64 j) = mem₂.read (a + BitVec.ofNat 64 j)) :
    mem₁.readSize .q a = mem₂.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off,
      (∀ j < n, mem₁.read (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        mem₂.read (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j)) →
      mem₁.readN (a + BitVec.ofNat 64 off) n = mem₂.readN (a + BitVec.ofNat 64 off) n := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 : mem₁.read (a + BitVec.ofNat 64 off) = mem₂.read (a + BitVec.ofNat 64 off) := by
        simpa using hsub 0 (by omega)
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have had : a + BitVec.ofNat 64 (off + 1) + BitVec.ofNat 64 j =
            a + BitVec.ofNat 64 off + BitVec.ofNat 64 (j + 1) := by
          bv_omega
        rw [had]
        exact hsub (j + 1) (by omega))
      have had : a + BitVec.ofNat 64 off + (1 : Val) = a + BitVec.ofNat 64 (off + 1) := by
        bv_omega
      simp only [Mem.readN, h0]
      rw [had, hrest]
  have h0 : a + BitVec.ofNat 64 0 = a := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem stack_slot_of_add {e : Env} (hbound : e.bound = 8)
    (_hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {k : Nat} (hk : k < 8) :
    stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
  unfold stack stackLow
  rw [hbound]
  have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 k - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
      BitVec.ofNat 64 k := by
    have h8 : (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = e.cpu.regs.get .rsp := by
      change (e.cpu.regs.get .rsp + 8#64 - 8#64) = e.cpu.regs.get .rsp
      exact BitVec.add_sub_cancel _ _
    rw [h8, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

private theorem readSize_q_writeSize_q_rsp (mem : Mem) (e : Env) (m : Lantern.Reference.Memory)
    (a : Args) (b : Nat) (v : Val)
    (hfit : Fits b 8)
    (hbound : e.bound = 8)
    (hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hsub : ∀ p, Within b 8 p → spec.writable m a p) :
    (mem.writeSize .q (addr b) v).readSize .q (e.cpu.regs.get .rsp) = mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readSize_eq_of_agree
  intro j hj
  have hnw : ¬Within b 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro hw
    exact (hstackApart _ (stack_slot_of_add hbound hfirs hj)).2.2 (hsub _ hw)
  exact writeSize_q_unchanged mem b v hfit _ hnw

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hload : bytesLoaded bytes base mem)
    (hfit : Fits a 8)
    (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  have hfit_b := hload.1
  refine ⟨hfit_b, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have hlt := k.isLt; omega)]
    exact k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

/-! ### Instruction Step & Flag Lemmas -/

private theorem step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Value.writeView_q] using h

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [getReg_q] using h

private theorem step_mov_mem_imm_q (s : Cpu) (ea : Ea) (v : Val) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) v,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, hlock, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
    Operand.isMem, wellFormed2, Cpu.setRip]

private theorem step_imul_r9_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 builderMemBytes)).1 ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes))
    (len := 4) hlive (by decide) rfl
  dsimp [i4]
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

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

private theorem step_add_reg_mem_q (s : Cpu) (dst base : GPR) (disp : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    let rhs := s.mem.readSize .q (s.regs.get base + disp)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get dst).toNat + rhs.toNat) ∧
    s'.regs.get dst = s.regs.get dst + rhs ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q dst)
          (s.mem.readSize .q (s.regs.get base + disp)) s.flags)).setReg .q dst
        (Flags.addResult .q (s.getReg .q dst)
          (s.mem.readSize .q (s.regs.get base + disp)))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Ea.addr,
      Ea.offset, Operand.isMem, wellFormed2]
  rw [heq]
  simp only [getReg_q, Flags.add, Flags.addResult, Flags.addCF, trunc_q, uval_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_shr_q_nz (s : Cpu) (r : GPR) (c : BitVec 8) (len : Nat)
    (hlive : s.ms = none) (hc_nz : c.toNat % 64 ≠ 0) :
    let s' := X86.step ⟨.shift .shr .q (.reg r) (.imm8 c), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r >>> (c.toNat % 64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hcnt : Flags.shiftCount .q c ≠ 0 := by
    simpa [Flags.shiftCount, Size.bits] using hc_nz
  have hstep := step_shift_reg_nonzero .shr .q r c (s := s) (len := len) (by simp [Live, hlive]) hcnt
  rw [hstep]
  dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q, Flags.shiftCount]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).ms = none ∧
    (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).mem = s.mem ∧
    (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).rip = s.rip + BitVec.ofNat 64 len ∧
    (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).flags.df = s.flags.df ∧
    (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).regs.get r = 0#64 ∧
    (∀ g, g ≠ r → (X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s).regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
    rw [BitVec.xor_self]
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set r (Value.writeView .d (s.regs.get r) _)).get r = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub .q (s.regs.get r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, hlock, Cpu.readOperand, Cpu.readMem, getReg_q, wellFormed2,
    Operand.isMem, Cpu.setFlags, Cpu.setRip]

private theorem step_jcc_ae (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcan : !s.flags.cf = true → canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jcc .ae disp, len⟩ s =
      { s with rip := if !s.flags.cf then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len } := by
  exact step_jcc .ae disp (s := s) (len := len) (by simp [Live, hlive]) (by simpa [Cc.eval] using hcan)

private theorem step_jcc_b (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jcc .b disp, len⟩ s =
      { s with rip := if s.flags.cf then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len } := by
  exact step_jcc .b disp (s := s) (len := len) (by simp [Live, hlive]) (by simpa [Cc.eval] using hcan)

private theorem flags_sub_q_cf (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, uval_q]

private theorem project_status (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).status = (f.regs.get .rax).toNat := rfl

private theorem project_after (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).after = f.mem.read := rfl

private theorem project_reads (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).reads = dataBytes e false (observe e.cpu (tr.map Prod.snd)) := rfl

private theorem project_writes (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).writes = dataBytes e true (observe e.cpu (tr.map Prod.snd)) := rfl

private theorem project_calls (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).calls = calls e (observe e.cpu (tr.map Prod.snd)) := rfl

private theorem project_stack (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).stack = stackUse e (observe e.cpu (tr.map Prod.snd)) := rfl

private theorem project_steps (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).steps = tr.length := rfl

private theorem calleeSaved_ne_rsp {r : GPR} (h : r ∈ sysvCalleeSaved) : r ≠ .rsp := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem calleeSaved_ne_rax {r : GPR} (h : r ∈ sysvCalleeSaved) : r ≠ .rax := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem calleeSaved_ne_rsi {r : GPR} (h : r ∈ sysvCalleeSaved) : r ≠ .rsi := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem calleeSaved_ne_r9 {r : GPR} (h : r ∈ sysvCalleeSaved) : r ≠ .r9 := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Trace & DataAccess Invariants -/

private def runInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  if buildersCount m a ≤ builderIndexVal m a then
    [i0, i1, i2 a.preset, i3, i17, i18, i19]
  else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
    [i0, i1, i2 a.preset, i3, i4, i5 a.preset, i6, i7, i8 a.preset, i9, i10, i14, i15, i16]
  else
    [i0, i1, i2 a.preset, i3, i4, i5 a.preset, i6, i7, i8 a.preset, i9, i10, i11, i12, i13]

private def runAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  let idx := builderIndexVal m a
  if buildersCount m a ≤ idx then
    [⟨true, addr a.result, 8⟩,
     ⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨true, addr a.result, 8⟩,
     ⟨false, rsp0, 8⟩]
  else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
    [⟨true, addr a.result, 8⟩,
     ⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + stateSlotOffset), 8⟩,
     ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩,
     ⟨true, addr a.result, 8⟩,
     ⟨false, rsp0, 8⟩]
  else
    [⟨true, addr a.result, 8⟩,
     ⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + stateSlotOffset), 8⟩,
     ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩,
     ⟨true, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩,
     ⟨false, rsp0, 8⟩]

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) |>.flatMap
          DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) |>.flatMap
          DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = (runInstrs m a).length := by
  rcases hvm with ⟨v, hv, hv_preset, hts, hfetch, hload_fn, hentryOff, _hvalid⟩
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv hv_preset
  rw [hvb] at hts hfetch hload_fn
  rw [hv_preset] at hfetch
  have hsz : (presetBytes a.preset).size = 77 := presetBytes_size a.preset
  have hlive0 : e.cpu.ms = none := hadm.live
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded; rwa [hload_fn] at hl
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentryOff]
  have hargs_len : (argsList a).length = 4 := rfl
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have hv0 := hadm.argValues 0 (by simp [hargs_len])
    simpa [argsList, InitiateBuilderExit.argsList, sysvArgRegs] using hv0
  have hrsi0 : e.cpu.regs.get .rsi = addr a.builderIndex := by
    have hv1 := hadm.argValues 1 (by simp [hargs_len])
    simpa [argsList, InitiateBuilderExit.argsList, sysvArgRegs] using hv1
  have hrdx0 : e.cpu.regs.get .rdx = addr a.config := by
    have hv2 := hadm.argValues 2 (by simp [hargs_len])
    simpa [argsList, InitiateBuilderExit.argsList, sysvArgRegs] using hv2
  have hrcx0 : e.cpu.regs.get .rcx = addr a.result := by
    have hv3 := hadm.argValues 3 (by simp [hargs_len])
    simpa [argsList, InitiateBuilderExit.argsList, sysvArgRegs] using hv3
  have hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hstack_fits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 :=
    hadm.stackFits
  have hbound8 : e.bound = 8 := hbound
  rcases hent with ⟨_hal_st, hfit_st, _hal_part, hle_part, hfit_part, _hal_idx, hfit_idx,
    _hal_cfg, hfit_cfg, _hal_res, hfit_res, hap_res_st, hap_res_part, hap_res_idx,
    hap_res_cfg, hap_st_idx, hap_st_cfg, hap_part_idx, hap_part_cfg⟩
  have hrsp_eq : ∀ q : Val, (q = e.cpu.regs.get .rsp) →
      (e.cpu.regs.get .rsp + 8 - q).toNat = 8 := fun q hq => by
    subst hq
    have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h8]; rfl
  -- Instruction 0: movq $0, (%rcx) at 0x00 (len 7)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0 rfl (by dsimp [i0]; rw [hsz]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { e.cpu with
      mem := e.cpu.mem.writeSize .q (addr a.result) 0#64,
      rip := e.cpu.rip + 7#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_mem_imm_q e.cpu { base := some .rcx } 0#64 7 hlive0 rfl]
    simp [Ea.addr, Ea.offset, hrcx0]
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hlive0
  have hs1_mem : s1.mem = e.cpu.mem.writeSize .q (addr a.result) 0#64 := by rw [hs1_eq]
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0x07 := by rw [hs1_eq]; dsimp only; rw [hrip0, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = e.cpu.flags.df := by rw [hs1_eq]
  have hs1_regs : s1.regs = e.cpu.regs := by rw [hs1_eq]
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hs1_mem]
    exact bytesLoaded_of_writeSize_q hload0 hfit_res fun p hp hc =>
      hadm.dataApart p (Or.inl hp) (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
  have hs1_acc : accessOf i0 e.cpu = [⟨true, addr a.result, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset, hrcx0]
  -- Helper: s1.mem agrees with e.cpu.mem on any byte disjoint from a.result
  have hm1_apart : ∀ b n, Fits b n → Apart a.result 8 b n →
      ∀ j < n, s1.mem.read (addr (b + j)) = e.cpu.mem.read (addr (b + j)) := by
    intro b n hfn hap j hj
    have h1 : b + j < 2 ^ 64 := by unfold Fits at hfn; omega
    have hnw : ¬Within a.result 8 (addr (b + j)) := by
      intro hw
      dsimp only [Within, addr] at hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
      rcases hap with h | h <;> omega
    rw [hs1_mem, writeSize_q_unchanged e.cpu.mem a.result 0#64 hfit_res _ hnw]
  have hm1_u64_apart : ∀ b, Fits b 8 → Apart a.result 8 b 8 →
      s1.mem.readSize .q (addr b) = BitVec.ofNat 64 (u64At m b) := by
    intro b hfb hap
    have heq : s1.mem.readSize .q (addr b) = e.cpu.mem.readSize .q (addr b) := by
      apply readSize_eq_of_agree
      intro j hj
      have h1 : b + j < 2 ^ 64 := by unfold Fits at hfb; omega
      rw [addr_add_nat b j h1]
      exact hm1_apart b 8 hfb hap j hj
    rw [heq]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m b hmem0 hfb
  -- Instruction 1: mov (%rsi), %rsi at 0x07 (len 3)
  have hf1 : e.fetch s1 = some i1 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x07 i1
      hload1 hs1_rip rfl (by dsimp [i1]; rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = { s1 with
      regs := s1.regs.set .rsi (s1.mem.readSize .q (addr a.builderIndex)),
      rip := s1.rip + 3#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_mov_reg_mem_q s1 .rsi { base := some .rsi } 3 hs1_live rfl]
    simp [Ea.addr, Ea.offset, hs1_regs, hrsi0]
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 0x0a := by rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_df : s2.flags.df = e.cpu.flags.df := by rw [hs2_eq]; exact hs1_df
  have hs2_rsi : s2.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs2_eq, regs_set_same]
    exact hm1_u64_apart a.builderIndex hfit_idx hap_res_idx
  have hs2_other : ∀ g, g ≠ .rsi → s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs2_eq, regs_set_ne _ _ _ (Ne.symm hg), hs1_regs]
  have hs2_acc : accessOf i1 s1 = [⟨false, addr a.builderIndex, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i1, Ea.addr, Ea.offset, hs1_regs, hrsi0]
  -- Instruction 2: cmp buildersCountOffset(%rdi), %rsi at 0x0a (len 7)
  have hf2 : e.fetch s2 = some (i2 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x0a (i2 a.preset)
      (by rwa [hs2_mem]) hs2_rip rfl (by dsimp [i2]; rw [hsz]; decide)
  have hrdi_s2 : s2.regs.get .rdi = addr a.state := by rw [hs2_other .rdi (by decide), hrdi0]
  have hcnt_fit : Fits (a.state + buildersCountOffset a.preset) 8 := by
    have := builders_count_offset_fits a.preset; unfold Fits at *; omega
  have hcnt_apart : Apart a.result 8 (a.state + buildersCountOffset a.preset) 8 := by
    have := builders_count_offset_fits a.preset
    rcases hap_res_st with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcnt_addr : s2.regs.get .rdi + BitVec.ofNat 64 (buildersCountOffset a.preset) =
      addr (a.state + buildersCountOffset a.preset) := by
    rw [hrdi_s2]; exact addr_add_nat a.state (buildersCountOffset a.preset) (by unfold Fits at hcnt_fit; omega)
  have hcnt_ea : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
      s2 (s2.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hcnt_addr]
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i2 a.preset) s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = { s2 with
      flags := Flags.sub .q (s2.regs.get .rsi) (s2.mem.readSize .q (addr (a.state + buildersCountOffset a.preset))) s2.flags,
      rip := s2.rip + 7#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    rw [step_cmp_reg_mem_q s2 .rsi _ 7 hs2_live rfl, hcnt_ea]
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq, hs2_mem]
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 0x11 := by rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
  have hs3_df : s3.flags.df = e.cpu.flags.df := by rw [hs3_eq]; exact hs2_df
  have hs3_regs : s3.regs = s2.regs := by rw [hs3_eq]
  have hs3_cf : s3.flags.cf = decide (builderIndexVal m a < buildersCount m a) := by
    rw [hs3_eq]; dsimp only
    rw [flags_sub_q_cf, hs2_rsi, hs2_mem, hm1_u64_apart _ hcnt_fit hcnt_apart]
    have hidx_lt : builderIndexVal m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m a.builderIndex
    have hcnt_lt : u64At m (a.state + buildersCountOffset a.preset) < 2 ^ 64 :=
      InitiateBuilderExit.u64At_lt m (a.state + buildersCountOffset a.preset)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt]; rfl
  have hs3_acc : accessOf (i2 a.preset) s2 = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i2, Ea.addr, Ea.offset, hcnt_addr]
  -- Instruction 3: jae 0x30 at 0x11 (len 2)
  have hf3 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x11 i3
      (by rwa [hs3_mem]) hs3_rip rfl (by dsimp [i3]; rw [hsz]; decide)
  have hcan_i3 : canonical (s3.rip + 2#64 + 0x30#64) = true := by
    rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hload0 0x43 (by rw [hsz]; decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = { s3 with
      rip := if !s3.flags.cf then s3.rip + 2#64 + 0x30#64 else s3.rip + 2#64 } := by
    rw [hs4_raw]; dsimp only [i3]; exact step_jcc_ae s3 0x30#64 2 hs3_live (fun _ => hcan_i3)
  have hs4_live : s4.ms = none := by rw [hs4_eq]; exact hs3_live
  have hs4_mem : s4.mem = s1.mem := by rw [hs4_eq, hs3_mem]
  have hs4_df : s4.flags.df = e.cpu.flags.df := by rw [hs4_eq]; exact hs3_df
  have hs4_regs : s4.regs = s2.regs := by rw [hs4_eq, hs3_regs]
  have hs4_acc : accessOf i3 s3 = [] := by simp [accessOf, dataAccesses, i3]
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · -- Branch 1: builder_index >= builders.count -> INVALID_VALIDATOR_INDEX
    have hcf_false : s3.flags.cf = false := by
      rw [hs3_cf]; simp [show ¬(builderIndexVal m a < buildersCount m a) from by omega]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x43 := by
      rw [hs4_eq]; dsimp only; rw [hcf_false]; simp only [Bool.not_false, ↓reduceIte]
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    -- Instruction 17: movq $0x1f, (%rcx) at 0x43 (len 7)
    have hf17 : e.fetch s4 = some i17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x43 i17
        (by rwa [hs4_mem]) hs4_rip rfl (by dsimp [i17]; rw [hsz]; decide)
    have hrcx_s4 : s4.regs.get .rcx = addr a.result := by
      rw [hs4_regs, hs2_other .rcx (by decide), hrcx0]
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = { s4 with
        mem := s4.mem.writeSize .q (addr a.result) 0x1f#64,
        rip := s4.rip + 7#64 } := by
      rw [hs5_raw]; dsimp only [i17]
      rw [step_mov_mem_imm_q s4 { base := some .rcx } 0x1f#64 7 hs4_live rfl]
      simp [Ea.addr, Ea.offset, hrcx_s4]
    have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_live
    have hs5_mem : s5.mem = (e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q (addr a.result) 0x1f#64 := by
      rw [hs5_eq, hs4_mem, hs1_mem]
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 0x4a := by rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
    have hs5_df : s5.flags.df = e.cpu.flags.df := by rw [hs5_eq]; exact hs4_df
    have hs5_regs : s5.regs = s2.regs := by rw [hs5_eq, hs4_regs]
    have hload5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by
      rw [hs5_mem, ← hs1_mem]
      exact bytesLoaded_of_writeSize_q hload1 hfit_res fun p hp hc =>
        hadm.dataApart p (Or.inl hp) (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
    have hs5_acc : accessOf i17 s4 = [⟨true, addr a.result, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i17, Ea.addr, Ea.offset, hrcx_s4]
    -- Instruction 18: xor %eax, %eax at 0x4a (len 2)
    have hf18 : e.fetch s5 = some i18 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x4a i18
        hload5 hs5_rip rfl (by dsimp [i18]; rw [hsz]; decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    have hi18_step := step_xor_d_self s5 .rax 2 hs5_live
    have hs6_live : s6.ms = none := hs6_raw ▸ hi18_step.1
    have hs6_mem : s6.mem = s5.mem := hs6_raw ▸ hi18_step.2.1
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 0x4c := by
      rw [hs6_raw, hi18_step.2.2.1, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_df : s6.flags.df = e.cpu.flags.df := by
      rw [hs6_raw]; exact hi18_step.2.2.2.1.trans hs5_df
    have hs6_rax : s6.regs.get .rax = 0#64 := by rw [hs6_raw]; dsimp only [i18]; exact hi18_step.2.2.2.2.1
    have hs6_other : ∀ g, g ≠ .rax → s6.regs.get g = s2.regs.get g := by
      intro g hg; rw [hs6_raw]; dsimp only [i18]; rw [hi18_step.2.2.2.2.2 g hg, hs5_regs]
    have hs6_acc : accessOf i18 s5 = [] := by simp only [accessOf, dataAccesses, operandAccess, List.append_nil]; rfl
    -- Instruction 19: ret at 0x4c (len 1)
    have hf19 : e.fetch s6 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x4c i19
        (by rwa [hs6_mem]) hs6_rip rfl (by dsimp [i19]; rw [hsz]; decide)
    have hrsp_s6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs6_other .rsp (by decide), hs2_other .rsp (by decide)]
    have hret_mem_s6 : s6.mem.readSize .q (s6.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs6_mem, hs5_mem, hrsp_s6]
      have hw2 : ((e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q (addr a.result) 0x1f#64).readSize .q (e.cpu.regs.get .rsp) =
          (e.cpu.mem.writeSize .q (addr a.result) 0#64).readSize .q (e.cpu.regs.get .rsp) :=
        readSize_q_writeSize_q_rsp _ e m a a.result 0x1f#64 hfit_res hbound8 hstack_fits hadm.stackApart
          (fun _ hp => Or.inl hp)
      rw [hw2]
      exact readSize_q_writeSize_q_rsp e.cpu.mem e m a a.result 0#64 hfit_res hbound8 hstack_fits hadm.stackApart
        (fun _ hp => Or.inl hp)
    have hcan_s6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hret_mem_s6]; exact hret_can
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i19 s6 := ⟨_, rfl⟩
    have hf_eq : f = (s6.setReg .q .rsp (s6.regs.get .rsp + 8#64)).setRip
        (s6.mem.readSize .q (s6.regs.get .rsp)) := by
      rw [hf_raw]; dsimp only [i19]
      exact step_ret_taken (by simp [Live, hs6_live]) (by simpa [Cpu.readMem] using hcan_s6)
    have hf_acc : accessOf i19 s6 = [⟨false, s6.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i19]
    let instrs := [i0, i1, i2 a.preset, i3, i17, i18, i19]
    let tr : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3),
       (s4.rip, i17), (s5.rip, i18), (s6.rip, i19)]
    have hobs : observe e.cpu instrs =
        [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i17), (s5, i18), (s6, i19)] := by
      simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
    have hr6 : Run e.fetch s6 [(s6.rip, i19)] f := hf_raw ▸ .step hs6_live hf19 (.nil _)
    have hr5 : Run e.fetch s5 [(s5.rip, i18), (s6.rip, i19)] f := .step hs5_live hf18 (hs6_raw ▸ hr6)
    have hr4 : Run e.fetch s4 [(s4.rip, i17), (s5.rip, i18), (s6.rip, i19)] f := .step hs4_live hf17 (hs5_raw ▸ hr5)
    have hr3 : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i17), (s5.rip, i18), (s6.rip, i19)] f :=
      .step hs3_live hf3 (hs4_raw ▸ hr4)
    have hr2 : Run e.fetch s2 [(s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i17), (s5.rip, i18), (s6.rip, i19)] f :=
      .step hs2_live hf2 (hs3_raw ▸ hr3)
    have hr1 : Run e.fetch s1 [(s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i17), (s5.rip, i18), (s6.rip, i19)] f :=
      .step hs1_live hf1 (hs2_raw ▸ hr2)
    have hrun : Run e.fetch e.cpu tr f := .step hlive0 hf0 (hs1_raw ▸ hr1)
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, i0, i1, i2, i3, i17, i19]
    have hobs_full : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i17), (s5, i18), (s6, i19)] := hobs
    have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
        runAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hs1_acc, hs2_acc, hs3_acc, hs4_acc, hs5_acc, hs6_acc, hf_acc, hrsp_s6, runAccesses, hge, ↓reduceIte]
      rfl
    have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hf_eq]; simp only [Cpu.setRip_rip, hret_mem_s6]
    have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
      rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s6, regs_set_same]
    have hf_rax : f.regs.get .rax = 0#64 := by
      rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
      rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs6_rax]
    have hf_mem : f.mem = s5.mem := by rw [hf_eq]; exact hs6_mem
    have hst : (project e f tr).status = Status.OK := by rw [project_status, hf_rax]; rfl
    have haft_res : HoldsU64 (project e f tr).after a.result Status.INVALID_VALIDATOR_INDEX := by
      refine ⟨by decide, ?_⟩
      rw [project_after, hf_mem, hs5_mem]
      exact readLE_writeN _ a.result 8 0x1f#64 hfit_res (by decide)
    have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f tr).after p = m p := by
      intro p hp
      rw [project_after, hf_mem, hs5_mem,
        writeSize_q_unchanged _ a.result 0x1f#64 hfit_res p hp,
        writeSize_q_unchanged _ a.result 0#64 hfit_res p hp, hmem0 p]
    have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
      rw [spec_result_eq_outOfRange hge]
      refine ⟨hst, haft_res, ?_, ?_⟩
      · intro i hi
        apply haft_unchanged
        have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
        intro hw; dsimp only [Within, addr] at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
        rcases hap_res_st with h | h <;> omega
      · intro i hi
        apply haft_unchanged
        have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
        intro hw; dsimp only [Within, addr] at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
        rcases hap_res_part with h | h <;> omega
    have hguar_writes : ∀ p ∈ (project e f tr).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) =
          [⟨true, addr a.result, 8⟩, ⟨true, addr a.result, 8⟩] := by
        simp [runAccesses, hge]
      rw [project_writes, dataBytes, hacc_all, hfil] at hp
      simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨da, rfl | rfl, hp_da⟩, _⟩ <;>
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_of_add hfit_res hj))
    have hguar_reads : ∀ p ∈ (project e f tr).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) =
          [⟨false, addr a.builderIndex, 8⟩,
           ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
           ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [runAccesses, hge]
      rw [project_reads, dataBytes, hacc_all, hfil] at hp
      simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨da, rfl | rfl | rfl, hp_da⟩, hpred⟩ <;>
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          first
          | exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
          | exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
          | (exfalso; have hstk := stack_slot_of_add hbound8 hstack_fits hj; simp [hstk] at hpred)
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e f tr).after p = m p := by
      intro p hnw _ _
      exact haft_unchanged p (fun hw => hnw (Or.inl hw))
    have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
        (project e f tr).after p = m p := fun hne => absurd hst hne
    have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun hne => absurd hst hne
    have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
      intro c hc; rw [project_calls, hobs_full] at hc
      rw [calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
      simp at hc
    have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
      rw [project_stack, hobs_full]
      have hsu := stackUse_eq_of_const e
        [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i17), (s5, i18), (s6, i19)] 8 (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrsp_eq _ rfl
        · exact hrsp_eq _ (by rw [hs1_regs])
        · exact hrsp_eq _ (hs2_other .rsp (by decide))
        · exact hrsp_eq _ (by rw [hs3_regs]; exact hs2_other .rsp (by decide))
        · exact hrsp_eq _ (by rw [hs4_regs]; exact hs2_other .rsp (by decide))
        · exact hrsp_eq _ (by rw [hs5_regs]; exact hs2_other .rsp (by decide))
        · exact hrsp_eq _ hrsp_s6) (by simp)
      rw [hsu]; simp [spec, InitiateBuilderExit.spec]
    have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
      rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
    have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
      { result := hguar_result
        writes := hguar_writes
        reads := hguar_reads
        unchanged := hguar_unchanged
        rollback := hguar_rollback
        noFailedEffects := hguar_noFailed
        calls := hguar_calls
        stack := hguar_stack
        steps := hguar_steps
        effects := rfl }
    have hret : Returned e f := by
      refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
      · intro r hr
        have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
        have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
        have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
        rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q]
        rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs6_other r hnrax, hs2_other r hnrsi]
      · rw [hf_eq]; exact hs6_df.trans hadm.direction
    have hproj_reads : (project e f tr).reads =
        ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) |>.flatMap
          DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [project_reads]; simp [dataBytes, hacc_all]
    have hproj_writes : (project e f tr).writes =
        ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) |>.flatMap
          DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [project_writes]; simp [dataBytes, hacc_all]
    have hproj_calls : (project e f tr).calls = [] := by
      rw [project_calls, hobs_full]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
      rw [project_steps]; dsimp only [tr, runInstrs]; simp only [hge, ↓reduceIte, List.length_cons, List.length_nil]
    exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩
  · -- Branch 2 & 3: builder_index < builders.count
    have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hcf_true : s3.flags.cf = true := by
      rw [hs3_cf]; simp [hlt]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x13 := by
      rw [hs4_eq]; dsimp only; rw [hcf_true]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hs3_rip, BitVec.add_assoc]; rfl
    -- Instruction 4: imulq $0x60, %rsi, %r9 at 0x13 (len 4)
    have hf4 : e.fetch s4 = some i4 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x13 i4
        (by rwa [hs4_mem]) hs4_rip rfl (by dsimp [i4]; rw [hsz]; decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
    have hi4_step := step_imul_r9_rsi s4 hs4_live
    have hs5_live : s5.ms = none := hs5_raw ▸ hi4_step.1
    have hs5_mem : s5.mem = s1.mem := by rw [hs5_raw, hi4_step.2.1, hs4_mem]
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 0x17 := by
      rw [hs5_raw, hi4_step.2.2.1, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_df : s5.flags.df = e.cpu.flags.df := by
      rw [hs5_raw]; exact hi4_step.2.2.2.1.trans hs4_df
    have hmul_bound : builderMemBytes * builderIndexVal m a + builderMemBytes ≤
        builderMemBytes * buildersCount m a := by
      calc builderMemBytes * builderIndexVal m a + builderMemBytes
          = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
        _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
    have hidx_lt63 : builderIndexVal m a < 2 ^ 63 := by
      have hfit_part' : a.state + buildersPartOffset m a + 96 * buildersCount m a ≤ 2 ^ 64 := hfit_part
      have hmul' : 96 * builderIndexVal m a + 96 ≤ 96 * buildersCount m a := hmul_bound
      omega
    have hs5_r9 : s5.regs.get .r9 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
      rw [hs5_raw, hi4_step.2.2.2.2.1, hs4_regs, hs2_rsi]
      rw [imulPair_q_of_small _ _ hidx_lt63 (by decide), Nat.mul_comm]
    have hs5_other : ∀ g, g ≠ .r9 → s5.regs.get g = s2.regs.get g := by
      intro g hg; rw [hs5_raw, hi4_step.2.2.2.2.2 g hg, hs4_regs]
    have hs5_acc : accessOf i4 s4 = [] := by simp [accessOf, dataAccesses, operandAccess, i4]
    -- Instruction 5: addq buildersOffset(%rdi), %r9 at 0x17 (len 7)
    have hf5 : e.fetch s5 = some (i5 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x17 (i5 a.preset)
        (by rwa [hs5_mem]) hs5_rip rfl (by dsimp [i5]; rw [hsz]; decide)
    have hrdi_s5 : s5.regs.get .rdi = addr a.state := by
      rw [hs5_other .rdi (by decide), hrdi_s2]
    have hboff_fit : Fits (a.state + buildersOffset a.preset) 8 := by
      have := builders_offset_fits a.preset; unfold Fits at *; omega
    have hboff_apart : Apart a.result 8 (a.state + buildersOffset a.preset) 8 := by
      have := builders_offset_fits a.preset
      rcases hap_res_st with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hboff_addr : s5.regs.get .rdi + BitVec.ofNat 64 (buildersOffset a.preset) =
        addr (a.state + buildersOffset a.preset) := by
      rw [hrdi_s5]; exact addr_add_nat a.state (buildersOffset a.preset) (by unfold Fits at hboff_fit; omega)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step (i5 a.preset) s5 := ⟨_, rfl⟩
    have hi5_step := step_add_reg_mem_q s5 .r9 .rdi (BitVec.ofNat 64 (buildersOffset a.preset)) 7 hs5_live
    have hs6_live : s6.ms = none := hs6_raw ▸ hi5_step.1
    have hs6_mem : s6.mem = s1.mem := by rw [hs6_raw]; dsimp [i5]; rw [hi5_step.2.1, hs5_mem]
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 0x1e := by
      rw [hs6_raw]; dsimp only [i5]; rw [hi5_step.2.2.1, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_df : s6.flags.df = e.cpu.flags.df := by
      rw [hs6_raw]; dsimp only [i5]; exact hi5_step.2.2.2.1.trans hs5_df
    have hs6_r9 : s6.regs.get .r9 =
        BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a + buildersPartOffset m a) := by
      rw [hs6_raw]; dsimp only [i5]; rw [hi5_step.2.2.2.2.2.1]
      rw [hs5_r9, hboff_addr, hs5_mem, hm1_u64_apart _ hboff_fit hboff_apart, ← BitVec.ofNat_add]; rfl
    have hs6_other : ∀ g, g ≠ .r9 → s6.regs.get g = s2.regs.get g := by
      intro g hg; rw [hs6_raw]; dsimp only [i5]; rw [hi5_step.2.2.2.2.2.2 g hg, hs5_other g hg]
    have hs6_acc : accessOf (i5 a.preset) s5 = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i5, Ea.addr, Ea.offset, hboff_addr]
    -- Instruction 6: addq %rdi, %r9 at 0x1e (len 3)
    have hf6 : e.fetch s6 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x1e i6
        (by rwa [hs6_mem]) hs6_rip rfl (by dsimp [i6]; rw [hsz]; decide)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i6 s6 := ⟨_, rfl⟩
    have hi6_step := step_add_reg_reg_q s6 .r9 .rdi 3 hs6_live
    have hs7_live : s7.ms = none := hs7_raw ▸ hi6_step.1
    have hs7_mem : s7.mem = s1.mem := by rw [hs7_raw]; dsimp only [i6]; rw [hi6_step.2.1, hs6_mem]
    have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 0x21 := by
      rw [hs7_raw]; dsimp only [i6]; rw [hi6_step.2.2.1, hs6_rip, BitVec.add_assoc]; rfl
    have hs7_df : s7.flags.df = e.cpu.flags.df := by
      rw [hs7_raw]; dsimp only [i6]; exact hi6_step.2.2.2.1.trans hs6_df
    have hs7_r9 : s7.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs7_raw]; dsimp only [i6]; rw [hi6_step.2.2.2.2.1, hs6_r9, hs6_other .rdi (by decide), hrdi_s2]
      dsimp only [addr, builderAddr]
      rw [← BitVec.ofNat_add, show builderMemBytes * builderIndexVal m a + buildersPartOffset m a + a.state =
        a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a by omega]
    have hs7_other : ∀ g, g ≠ .r9 → s7.regs.get g = s2.regs.get g := by
      intro g hg; rw [hs7_raw]; dsimp only [i6]; rw [hi6_step.2.2.2.2.2 g hg, hs6_other g hg]
    have hs7_acc : accessOf i6 s6 = [] := by
      simp only [accessOf, dataAccesses, operandAccess, i6, List.append_nil]; rfl
    -- Instruction 7: movq 0x30(%rdi), %rax at 0x21 (len 4)
    have hf7 : e.fetch s7 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 0x21 i7
        (by rwa [hs7_mem]) hs7_rip rfl (by dsimp [i7]; rw [hsz]; decide)
    have hrdi_s7 : s7.regs.get .rdi = addr a.state := by
      rw [hs7_other .rdi (by decide), hrdi_s2]
    have hslot_fit : Fits (a.state + stateSlotOffset) 8 := by
      have := state_slot_offset_fits a.preset; unfold Fits at *; omega
    have hslot_apart : Apart a.result 8 (a.state + stateSlotOffset) 8 := by
      have := state_slot_offset_fits a.preset
      rcases hap_res_st with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hslot_addr : s7.regs.get .rdi + BitVec.ofNat 64 stateSlotOffset =
        addr (a.state + stateSlotOffset) := by
      rw [hrdi_s7]; exact addr_add_nat a.state stateSlotOffset (by unfold Fits at hslot_fit; omega)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i7 s7 := ⟨_, rfl⟩
    have hs8_eq : s8 = { s7 with
        regs := s7.regs.set .rax (s7.mem.readSize .q (addr (a.state + stateSlotOffset))),
        rip := s7.rip + 4#64 } := by
      rw [hs8_raw]; dsimp only [i7]
      rw [step_mov_reg_mem_q s7 .rax _ 4 hs7_live rfl]
      simp [Ea.addr, Ea.offset, hslot_addr]
    have hs8_live : s8.ms = none := by rw [hs8_eq]; exact hs7_live
    have hs8_mem : s8.mem = s1.mem := by rw [hs8_eq, hs7_mem]
    have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 0x25 := by rw [hs8_eq]; dsimp only; rw [hs7_rip, BitVec.add_assoc]; rfl
    have hs8_df : s8.flags.df = e.cpu.flags.df := by rw [hs8_eq]; exact hs7_df
    have hs8_rax : s8.regs.get .rax = BitVec.ofNat 64 (stateSlot m a) := by
      rw [hs8_eq, regs_set_same, hs7_mem]
      exact hm1_u64_apart (a.state + stateSlotOffset) hslot_fit hslot_apart
    have hs8_r9 : s8.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs8_eq, regs_set_ne _ _ _ (by decide : GPR.rax ≠ .r9), hs7_r9]
    have hs8_other : ∀ g, g ≠ .rax → g ≠ .r9 → s8.regs.get g = s2.regs.get g := by
      intro g hga hgr9; rw [hs8_eq, regs_set_ne _ _ _ hga.symm, hs7_other g hgr9]
    have hs8_acc : accessOf i7 s7 = [⟨false, addr (a.state + stateSlotOffset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i7, Ea.addr, Ea.offset, hslot_addr]
    -- Instruction 8: shrq $log2SlotsPerEpoch(p), %rax at 0x25 (len 4)
    have hf8 : e.fetch s8 = some (i8 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 0x25 (i8 a.preset)
        (by rwa [hs8_mem]) hs8_rip rfl (by dsimp [i8]; rw [hsz]; decide)
    have hlog_nz : (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)).toNat % 64 ≠ 0 := by
      cases a.preset <;> decide
    have hlog_mod : (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)).toNat % 64 =
        log2SlotsPerEpoch a.preset := by
      cases a.preset <;> decide
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step (i8 a.preset) s8 := ⟨_, rfl⟩
    have hi8_step := step_shr_q_nz s8 .rax (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)) 4 hs8_live hlog_nz
    have hs9_live : s9.ms = none := hs9_raw ▸ hi8_step.1
    have hs9_mem : s9.mem = s1.mem := by rw [hs9_raw]; dsimp only [i8]; rw [hi8_step.2.1, hs8_mem]
    have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 0x29 := by
      rw [hs9_raw]; dsimp only [i8]; rw [hi8_step.2.2.1, hs8_rip, BitVec.add_assoc]; rfl
    have hs9_df : s9.flags.df = e.cpu.flags.df := by
      rw [hs9_raw]; dsimp only [i8]; exact hi8_step.2.2.2.1.trans hs8_df
    have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs9_raw]; dsimp only [i8]
      rw [hi8_step.2.2.2.2.1, hs8_rax, hlog_mod]
      apply BitVec.eq_of_toNat_eq
      have hslot_lt : stateSlot m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a),
        ← currentEpoch_eq_shiftRight]
    have hs9_r9 : s9.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs9_raw]; dsimp only [i8]; rw [hi8_step.2.2.2.2.2 .r9 (by decide), hs8_r9]
    have hs9_other : ∀ g, g ≠ .rax → g ≠ .r9 → s9.regs.get g = s2.regs.get g := by
      intro g hga hgr9; rw [hs9_raw]; dsimp only [i8]; rw [hi8_step.2.2.2.2.2 g hga, hs8_other g hga hgr9]
    have hs9_acc : accessOf (i8 a.preset) s8 = [] := by simp [accessOf, dataAccesses, operandAccess, i8]
    -- Instruction 9: addq 0x520(%rdx), %rax at 0x29 (len 7)
    have hf9 : e.fetch s9 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 0x29 i9
        (by rwa [hs9_mem]) hs9_rip rfl (by dsimp [i9]; rw [hsz]; decide)
    have hrdx_s9 : s9.regs.get .rdx = addr a.config := by
      rw [hs9_other .rdx (by decide) (by decide), hs2_other .rdx (by decide), hrdx0]
    have hcfg_fit : Fits (a.config + configMinBuilderWithdrawabilityDelayOffset) 8 := by
      have := config_delay_offset_fits; unfold Fits at *; omega
    have hcfg_apart : Apart a.result 8 (a.config + configMinBuilderWithdrawabilityDelayOffset) 8 := by
      have := config_delay_offset_fits
      rcases hap_res_cfg with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hcfg_addr : s9.regs.get .rdx + BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset =
        addr (a.config + configMinBuilderWithdrawabilityDelayOffset) := by
      rw [hrdx_s9]
      exact addr_add_nat a.config configMinBuilderWithdrawabilityDelayOffset (by unfold Fits at hcfg_fit; omega)
    obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i9 s9 := ⟨_, rfl⟩
    have hi9_step := step_add_reg_mem_q s9 .rax .rdx (BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset) 7 hs9_live
    have hs10_live : s10.ms = none := hs10_raw ▸ hi9_step.1
    have hs10_mem : s10.mem = s1.mem := by rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.1, hs9_mem]
    have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 0x30 := by
      rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.2.1, hs9_rip, BitVec.add_assoc]; rfl
    have hs10_df : s10.flags.df = e.cpu.flags.df := by
      rw [hs10_raw]; dsimp only [i9]; exact hi9_step.2.2.2.1.trans hs9_df
    have hcfg_read : s9.mem.readSize .q (s9.regs.get .rdx + BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset) =
        BitVec.ofNat 64 (minBuilderWithdrawabilityDelay m a) := by
      rw [hcfg_addr, hs9_mem]
      exact hm1_u64_apart _ hcfg_fit hcfg_apart
    have hs10_cf : s10.flags.cf =
        decide (2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.2.2.2.1, hs9_rax, hcfg_read]
      have hdelay_lt : minBuilderWithdrawabilityDelay m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdelay_lt]
    have hs10_rax : s10.regs.get .rax =
        BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.2.2.2.2.1, hs9_rax, hcfg_read, ← BitVec.ofNat_add]
    have hs10_r9 : s10.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.2.2.2.2.2 .r9 (by decide), hs9_r9]
    have hs10_other : ∀ g, g ≠ .rax → g ≠ .r9 → s10.regs.get g = s2.regs.get g := by
      intro g hga hgr9; rw [hs10_raw]; dsimp only [i9]; rw [hi9_step.2.2.2.2.2.2 g hga, hs9_other g hga hgr9]
    have hs10_acc : accessOf i9 s9 =
        [⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i9, Ea.addr, Ea.offset, hcfg_addr]
    -- Instruction 10: jb 0x07 at 0x30 (len 2)
    have hf10 : e.fetch s10 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 0x30 i10
        (by rwa [hs10_mem]) hs10_rip rfl (by dsimp [i10]; rw [hsz]; decide)
    have hcan_i10 : canonical (s10.rip + 2#64 + 0x07#64) = true := by
      rw [hs10_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact bytesLoaded_canonical_at hload0 0x39 (by rw [hsz]; decide)
    obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i10 s10 := ⟨_, rfl⟩
    have hs11_eq : s11 = { s10 with
        rip := if s10.flags.cf then s10.rip + 2#64 + 0x07#64 else s10.rip + 2#64 } := by
      rw [hs11_raw]; dsimp only [i10]; exact step_jcc_b s10 0x07#64 2 hs10_live (fun _ => hcan_i10)
    have hs11_live : s11.ms = none := by rw [hs11_eq]; exact hs10_live
    have hs11_mem : s11.mem = s1.mem := by rw [hs11_eq, hs10_mem]
    have hs11_df : s11.flags.df = e.cpu.flags.df := by rw [hs11_eq]; exact hs10_df
    have hs11_rax : s11.regs.get .rax =
        BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      rw [hs11_eq]; exact hs10_rax
    have hs11_r9 : s11.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs11_eq]; exact hs10_r9
    have hs11_other : ∀ g, g ≠ .rax → g ≠ .r9 → s11.regs.get g = s2.regs.get g := by
      intro g hga hgr9; rw [hs11_eq]; exact hs10_other g hga hgr9
    have hs11_acc : accessOf i10 s10 = [] := by simp [accessOf, dataAccesses, i10]
    by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
    · -- Branch 2: overflow -> INVALID_OVERFLOW
      have hcf_true' : s10.flags.cf = true := by rw [hs10_cf]; simp [hov]
      have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 0x39 := by
        rw [hs11_eq]; simp only [hcf_true', ↓reduceIte, hs10_rip, BitVec.add_assoc]; rfl
      -- Instruction 14: movq $4, (%rcx) at 0x39 (len 7)
      have hf14 : e.fetch s11 = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 0x39 i14
          (by rwa [hs11_mem]) hs11_rip rfl (by dsimp [i14]; rw [hsz]; decide)
      have hrcx_s11 : s11.regs.get .rcx = addr a.result := by
        rw [hs11_other .rcx (by decide) (by decide), hs2_other .rcx (by decide), hrcx0]
      obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i14 s11 := ⟨_, rfl⟩
      have hs12_eq : s12 = { s11 with
          mem := s11.mem.writeSize .q (addr a.result) 4#64,
          rip := s11.rip + 7#64 } := by
        rw [hs12_raw]; dsimp only [i14]
        rw [step_mov_mem_imm_q s11 { base := some .rcx } 4#64 7 hs11_live rfl]
        simp [Ea.addr, Ea.offset, hrcx_s11]
      have hs12_live : s12.ms = none := by rw [hs12_eq]; exact hs11_live
      have hs12_mem : s12.mem = (e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q (addr a.result) 4#64 := by
        rw [hs12_eq, hs11_mem, hs1_mem]
      have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x40 := by rw [hs12_eq]; dsimp only; rw [hs11_rip, BitVec.add_assoc]; rfl
      have hs12_df : s12.flags.df = e.cpu.flags.df := by rw [hs12_eq]; exact hs11_df
      have hs12_regs : s12.regs = s11.regs := by rw [hs12_eq]
      have hload12 : bytesLoaded (presetBytes a.preset) e.base s12.mem := by
        rw [hs12_mem, ← hs1_mem]
        exact bytesLoaded_of_writeSize_q hload1 hfit_res fun p hp hc =>
          hadm.dataApart p (Or.inl hp) (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
      have hs12_acc : accessOf i14 s11 = [⟨true, addr a.result, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, i14, Ea.addr, Ea.offset, hrcx_s11]
      -- Instruction 15: xor %eax, %eax at 0x40 (len 2)
      have hf15 : e.fetch s12 = some i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s12 0x40 i15
          hload12 hs12_rip rfl (by dsimp [i15]; rw [hsz]; decide)
      obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i15 s12 := ⟨_, rfl⟩
      have hi15_step := step_xor_d_self s12 .rax 2 hs12_live
      have hs13_live : s13.ms = none := hs13_raw ▸ hi15_step.1
      have hs13_mem : s13.mem = s12.mem := hs13_raw ▸ hi15_step.2.1
      have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 0x42 := by
        rw [hs13_raw, hi15_step.2.2.1, hs12_rip, BitVec.add_assoc]; rfl
      have hs13_df : s13.flags.df = e.cpu.flags.df := by
        rw [hs13_raw]; exact hi15_step.2.2.2.1.trans hs12_df
      have hs13_rax : s13.regs.get .rax = 0#64 := by rw [hs13_raw]; dsimp only [i15]; exact hi15_step.2.2.2.2.1
      have hs13_other : ∀ g, g ≠ .rax → g ≠ .r9 → s13.regs.get g = s2.regs.get g := by
        intro g hga hgr9; rw [hs13_raw]; dsimp only [i15]; rw [hi15_step.2.2.2.2.2 g hga, hs12_regs, hs11_other g hga hgr9]
      have hs13_acc : accessOf i15 s12 = [] := by simp only [accessOf, dataAccesses, operandAccess, List.append_nil]; rfl
      -- Instruction 16: ret at 0x42 (len 1)
      have hf16 : e.fetch s13 = some i16 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s13 0x42 i16
          (by rwa [hs13_mem]) hs13_rip rfl (by dsimp [i16]; rw [hsz]; decide)
      have hrsp_s13 : s13.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs13_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)]
      have hret_mem_s13 : s13.mem.readSize .q (s13.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hs13_mem, hs12_mem, hrsp_s13]
        have hw2 : ((e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q (addr a.result) 4#64).readSize .q (e.cpu.regs.get .rsp) =
            (e.cpu.mem.writeSize .q (addr a.result) 0#64).readSize .q (e.cpu.regs.get .rsp) :=
          readSize_q_writeSize_q_rsp _ e m a a.result 4#64 hfit_res hbound8 hstack_fits hadm.stackApart
            (fun _ hp => Or.inl hp)
        rw [hw2]
        exact readSize_q_writeSize_q_rsp e.cpu.mem e m a a.result 0#64 hfit_res hbound8 hstack_fits hadm.stackApart
          (fun _ hp => Or.inl hp)
      have hcan_s13 : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
        rw [hret_mem_s13]; exact hret_can
      obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i16 s13 := ⟨_, rfl⟩
      have hf_eq : f = (s13.setReg .q .rsp (s13.regs.get .rsp + 8#64)).setRip
          (s13.mem.readSize .q (s13.regs.get .rsp)) := by
        rw [hf_raw]; dsimp only [i16]
        exact step_ret_taken (by simp [Live, hs13_live]) (by simpa [Cpu.readMem] using hcan_s13)
      have hf_acc : accessOf i16 s13 = [⟨false, s13.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, i16]
      let instrs := [i0, i1, i2 a.preset, i3, i4, i5 a.preset, i6, i7, i8 a.preset, i9, i10, i14, i15, i16]
      let tr : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4),
         (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9),
         (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)]
      have hobs : observe e.cpu instrs =
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i14), (s12, i15), (s13, i16)] := by
        simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
          ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw, ← hs13_raw]
      have hr13 : Run e.fetch s13 [(s13.rip, i16)] f := hf_raw ▸ .step hs13_live hf16 (.nil _)
      have hr12 : Run e.fetch s12 [(s12.rip, i15), (s13.rip, i16)] f := .step hs12_live hf15 (hs13_raw ▸ hr13)
      have hr11 : Run e.fetch s11 [(s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f := .step hs11_live hf14 (hs12_raw ▸ hr12)
      have hr10 : Run e.fetch s10 [(s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs10_live hf10 (hs11_raw ▸ hr11)
      have hr9 : Run e.fetch s9 [(s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs9_live hf9 (hs10_raw ▸ hr10)
      have hr8 : Run e.fetch s8 [(s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs8_live hf8 (hs9_raw ▸ hr9)
      have hr7 : Run e.fetch s7 [(s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs7_live hf7 (hs8_raw ▸ hr8)
      have hr6 : Run e.fetch s6 [(s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs6_live hf6 (hs7_raw ▸ hr7)
      have hr5 : Run e.fetch s5 [(s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs5_live hf5 (hs6_raw ▸ hr6)
      have hr4 : Run e.fetch s4 [(s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs4_live hf4 (hs5_raw ▸ hr5)
      have hr3 : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs3_live hf3 (hs4_raw ▸ hr4)
      have hr2 : Run e.fetch s2 [(s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs2_live hf2 (hs3_raw ▸ hr3)
      have hr1 : Run e.fetch s1 [(s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i14), (s12.rip, i15), (s13.rip, i16)] f :=
        .step hs1_live hf1 (hs2_raw ▸ hr2)
      have hrun : Run e.fetch e.cpu tr f := .step hlive0 hf0 (hs1_raw ▸ hr1)
      have hcl : closes 0 tr = true := by
        simp [tr, closes, isReturn, isCall, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i14, i16]
      have hobs_full : observe e.cpu (tr.map Prod.snd) =
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i14), (s12, i15), (s13, i16)] := hobs
      have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
          runAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hs1_acc, hs2_acc, hs3_acc, hs4_acc, hs5_acc, hs6_acc, hs7_acc, hs8_acc,
          hs9_acc, hs10_acc, hs11_acc, hs12_acc, hs13_acc, hf_acc, hrsp_s13,
          runAccesses, hge, hov, ↓reduceIte]
        rfl
      have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hf_eq]; simp only [Cpu.setRip_rip, hret_mem_s13]
      have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
        rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s13, regs_set_same]
      have hf_rax : f.regs.get .rax = 0#64 := by
        rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
        rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs13_rax]
      have hf_mem : f.mem = s12.mem := by rw [hf_eq]; exact hs13_mem
      have hst : (project e f tr).status = Status.OK := by rw [project_status, hf_rax]; rfl
      have haft_res : HoldsU64 (project e f tr).after a.result Status.INVALID_OVERFLOW := by
        refine ⟨by decide, ?_⟩
        rw [project_after, hf_mem, hs12_mem]
        exact readLE_writeN _ a.result 8 4#64 hfit_res (by decide)
      have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f tr).after p = m p := by
        intro p hp
        rw [project_after, hf_mem, hs12_mem,
          writeSize_q_unchanged _ a.result 4#64 hfit_res p hp,
          writeSize_q_unchanged _ a.result 0#64 hfit_res p hp, hmem0 p]
      have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
        rw [spec_result_eq_overflow hlt hov]
        refine ⟨hst, haft_res, ?_, ?_⟩
        · intro i hi
          apply haft_unchanged
          have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
          intro hw; dsimp only [Within, addr] at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          rcases hap_res_st with h | h <;> omega
        · intro i hi
          apply haft_unchanged
          have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
          intro hw; dsimp only [Within, addr] at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          rcases hap_res_part with h | h <;> omega
      have hguar_writes : ∀ p ∈ (project e f tr).writes,
          spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) =
            [⟨true, addr a.result, 8⟩, ⟨true, addr a.result, 8⟩] := by
          simp [runAccesses, hge, hov]
        rw [project_writes, dataBytes, hacc_all, hfil] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, rfl | rfl, hp_da⟩, _⟩ <;>
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
            rcases hp_da with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_of_add hfit_res hj))
      have hguar_reads : ∀ p ∈ (project e f tr).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) =
            [⟨false, addr a.builderIndex, 8⟩,
             ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
             ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
             ⟨false, addr (a.state + stateSlotOffset), 8⟩,
             ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩,
             ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
          simp [runAccesses, hge, hov]
        rw [project_reads, dataBytes, hacc_all, hfil] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, rfl | rfl | rfl | rfl | rfl | rfl, hp_da⟩, hpred⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (state_slot_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (Or.inr (within_config_field_add a hfit_cfg j hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exfalso; have hstk := stack_slot_of_add hbound8 hstack_fits hj; simp [hstk] at hpred
      have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
          (project e f tr).after p = m p := by
        intro p hnw _ _; exact haft_unchanged p (fun hw => hnw (Or.inl hw))
      have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
          (project e f tr).after p = m p := fun hne => absurd hst hne
      have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun hne => absurd hst hne
      have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
        intro c hc; rw [project_calls, hobs_full] at hc
        rw [calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
        simp at hc
      have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
        rw [project_stack, hobs_full]
        have hsu := stackUse_eq_of_const e
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i14), (s12, i15), (s13, i16)] 8
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp_eq _ rfl
            · exact hrsp_eq _ (by rw [hs1_regs])
            · exact hrsp_eq _ (hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs3_regs]; exact hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs4_regs]; exact hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs5_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs6_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs7_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs8_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs9_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs10_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs11_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs12_regs, hs11_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ hrsp_s13) (by simp)
        rw [hsu]; simp [spec, InitiateBuilderExit.spec]
      have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
        rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
      have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
        { result := hguar_result
          writes := hguar_writes
          reads := hguar_reads
          unchanged := hguar_unchanged
          rollback := hguar_rollback
          noFailedEffects := hguar_noFailed
          calls := hguar_calls
          stack := hguar_stack
          steps := hguar_steps
          effects := rfl }
      have hret : Returned e f := by
        refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
        · intro r hr
          have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
          have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
          have hnr9 : r ≠ .r9 := calleeSaved_ne_r9 hr
          have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
          rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q]
          rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs13_other r hnrax hnr9, hs2_other r hnrsi]
        · rw [hf_eq]; exact hs13_df.trans hadm.direction
      have hproj_reads : (project e f tr).reads =
          ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) |>.flatMap
            DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [project_reads]; simp [dataBytes, hacc_all]
      have hproj_writes : (project e f tr).writes =
          ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) |>.flatMap
            DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [project_writes]; simp [dataBytes, hacc_all]
      have hproj_calls : (project e f tr).calls = [] := by
        rw [project_calls, hobs_full]
        exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
        rw [project_steps]; dsimp only [tr, runInstrs]
        simp only [hge, hov, ↓reduceIte, List.length_cons, List.length_nil]
      exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩
    · -- Branch 3: valid, no overflow -> update withdrawable_epoch
      have hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64 := Nat.lt_of_not_le hov
      have hcf_false : s10.flags.cf = false := by rw [hs10_cf]; simp [hov]
      have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 0x32 := by
        rw [hs11_eq]; dsimp only; rw [hcf_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs10_rip, BitVec.add_assoc]; rfl
      -- Instruction 11: movq %rax, 0x58(%r9) at 0x32 (len 4)
      have hf11 : e.fetch s11 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 0x32 i11
          (by rwa [hs11_mem]) hs11_rip rfl (by dsimp [i11]; rw [hsz]; decide)
      have hwe_fit : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        unfold builderAddr Fits at *; omega
      have hwe_addr : s11.regs.get .r9 + BitVec.ofNat 64 builderWithdrawableEpochOffset =
          addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        rw [hs11_r9]; exact addr_add_nat _ _ (by unfold Fits at hwe_fit; omega)
      have hwe_ea : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }
          s11 (s11.rip + 4#64) = addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        simp [Ea.addr, Ea.offset, hwe_addr]
      obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i11 s11 := ⟨_, rfl⟩
      have hs12_eq : s12 = { s11 with
          mem := s11.mem.writeSize .q (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
            (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)),
          rip := s11.rip + 4#64 } := by
        rw [hs12_raw]; dsimp only [i11]
        rw [step_mov_mem_reg_q s11 _ .rax 4 hs11_live rfl, hwe_ea, hs11_rax]
      have hs12_live : s12.ms = none := by rw [hs12_eq]; exact hs11_live
      have hs12_mem : s12.mem =
          (e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q
            (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
            (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) := by
        rw [hs12_eq, hs11_mem, hs1_mem]
      have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x36 := by rw [hs12_eq]; dsimp only; rw [hs11_rip, BitVec.add_assoc]; rfl
      have hs12_df : s12.flags.df = e.cpu.flags.df := by rw [hs12_eq]; exact hs11_df
      have hs12_regs : s12.regs = s11.regs := by rw [hs12_eq]
      have hload12 : bytesLoaded (presetBytes a.preset) e.base s12.mem := by
        rw [hs12_mem, ← hs1_mem]
        exact bytesLoaded_of_writeSize_q hload1 hwe_fit fun p hp hc =>
          hadm.dataApart p (Or.inr ⟨hlt, hp⟩) (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
      have hs12_acc : accessOf i11 s11 =
          [⟨true, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, i11, Ea.addr, Ea.offset, hwe_addr]
      -- Instruction 12: xor %eax, %eax at 0x36 (len 2)
      have hf12 : e.fetch s12 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s12 0x36 i12
          hload12 hs12_rip rfl (by dsimp [i12]; rw [hsz]; decide)
      obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i12 s12 := ⟨_, rfl⟩
      have hi12_step := step_xor_d_self s12 .rax 2 hs12_live
      have hs13_live : s13.ms = none := hs13_raw ▸ hi12_step.1
      have hs13_mem : s13.mem = s12.mem := hs13_raw ▸ hi12_step.2.1
      have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 0x38 := by
        rw [hs13_raw, hi12_step.2.2.1, hs12_rip, BitVec.add_assoc]; rfl
      have hs13_df : s13.flags.df = e.cpu.flags.df := by
        rw [hs13_raw]; exact hi12_step.2.2.2.1.trans hs12_df
      have hs13_rax : s13.regs.get .rax = 0#64 := by rw [hs13_raw]; dsimp only [i12]; exact hi12_step.2.2.2.2.1
      have hs13_other : ∀ g, g ≠ .rax → g ≠ .r9 → s13.regs.get g = s2.regs.get g := by
        intro g hga hgr9; rw [hs13_raw]; dsimp only [i12]; rw [hi12_step.2.2.2.2.2 g hga, hs12_regs, hs11_other g hga hgr9]
      have hs13_acc : accessOf i12 s12 = [] := by simp only [accessOf, dataAccesses, operandAccess, List.append_nil]; rfl
      -- Instruction 13: ret at 0x38 (len 1)
      have hf13 : e.fetch s13 = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s13 0x38 i13
          (by rwa [hs13_mem]) hs13_rip rfl (by dsimp [i13]; rw [hsz]; decide)
      have hrsp_s13 : s13.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs13_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)]
      have hret_mem_s13 : s13.mem.readSize .q (s13.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hs13_mem, hs12_mem, hrsp_s13]
        have hw2 := readSize_q_writeSize_q_rsp (e.cpu.mem.writeSize .q (addr a.result) 0#64) e m a
          (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
          (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a))
          hwe_fit hbound8 hstack_fits hadm.stackApart (fun _ hp => Or.inr ⟨hlt, hp⟩)
        rw [hw2]
        exact readSize_q_writeSize_q_rsp e.cpu.mem e m a a.result 0#64 hfit_res hbound8 hstack_fits hadm.stackApart
          (fun _ hp => Or.inl hp)
      have hcan_s13 : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
        rw [hret_mem_s13]; exact hret_can
      obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i13 s13 := ⟨_, rfl⟩
      have hf_eq : f = (s13.setReg .q .rsp (s13.regs.get .rsp + 8#64)).setRip
          (s13.mem.readSize .q (s13.regs.get .rsp)) := by
        rw [hf_raw]; dsimp only [i13]
        exact step_ret_taken (by simp [Live, hs13_live]) (by simpa [Cpu.readMem] using hcan_s13)
      have hf_acc : accessOf i13 s13 = [⟨false, s13.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, i13]
      let instrs := [i0, i1, i2 a.preset, i3, i4, i5 a.preset, i6, i7, i8 a.preset, i9, i10, i11, i12, i13]
      let tr : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4),
         (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9),
         (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)]
      have hobs : observe e.cpu instrs =
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11), (s12, i12), (s13, i13)] := by
        simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
          ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw, ← hs13_raw]
      have hr13 : Run e.fetch s13 [(s13.rip, i13)] f := hf_raw ▸ .step hs13_live hf13 (.nil _)
      have hr12 : Run e.fetch s12 [(s12.rip, i12), (s13.rip, i13)] f := .step hs12_live hf12 (hs13_raw ▸ hr13)
      have hr11 : Run e.fetch s11 [(s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f := .step hs11_live hf11 (hs12_raw ▸ hr12)
      have hr10 : Run e.fetch s10 [(s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs10_live hf10 (hs11_raw ▸ hr11)
      have hr9 : Run e.fetch s9 [(s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs9_live hf9 (hs10_raw ▸ hr10)
      have hr8 : Run e.fetch s8 [(s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs8_live hf8 (hs9_raw ▸ hr9)
      have hr7 : Run e.fetch s7 [(s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs7_live hf7 (hs8_raw ▸ hr8)
      have hr6 : Run e.fetch s6 [(s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs6_live hf6 (hs7_raw ▸ hr7)
      have hr5 : Run e.fetch s5 [(s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs5_live hf5 (hs6_raw ▸ hr6)
      have hr4 : Run e.fetch s4 [(s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs4_live hf4 (hs5_raw ▸ hr5)
      have hr3 : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs3_live hf3 (hs4_raw ▸ hr4)
      have hr2 : Run e.fetch s2 [(s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs2_live hf2 (hs3_raw ▸ hr3)
      have hr1 : Run e.fetch s1 [(s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5 a.preset), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13)] f :=
        .step hs1_live hf1 (hs2_raw ▸ hr2)
      have hrun : Run e.fetch e.cpu tr f := .step hlive0 hf0 (hs1_raw ▸ hr1)
      have hcl : closes 0 tr = true := by
        simp [tr, closes, isReturn, isCall, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i13]
      have hobs_full : observe e.cpu (tr.map Prod.snd) =
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11), (s12, i12), (s13, i13)] := hobs
      have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
          runAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hs1_acc, hs2_acc, hs3_acc, hs4_acc, hs5_acc, hs6_acc, hs7_acc, hs8_acc,
          hs9_acc, hs10_acc, hs11_acc, hs12_acc, hs13_acc, hf_acc, hrsp_s13,
          runAccesses, hge, hov, ↓reduceIte]
        rfl
      have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hf_eq]; simp only [Cpu.setRip_rip, hret_mem_s13]
      have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
        rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s13, regs_set_same]
      have hf_rax : f.regs.get .rax = 0#64 := by
        rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
        rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs13_rax]
      have hf_mem : f.mem = s12.mem := by rw [hf_eq]; exact hs13_mem
      have hst : (project e f tr).status = Status.OK := by rw [project_status, hf_rax]; rfl
      have haft_res : HoldsU64 (project e f tr).after a.result validResult := by
        refine ⟨by decide, ?_⟩
        rw [project_after, hf_mem, hs12_mem]
        have hnw : ∀ j < 8,
            ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8
              (addr (a.result + j)) := by
          intro j hj hw
          have h1 : a.result + j < 2 ^ 64 := by unfold Fits at hfit_res; omega
          dsimp only [Within, addr] at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
          unfold builderAddr at hw
          rcases hap_res_part with h | h <;> omega
        have hread : readLE (((e.cpu.mem.writeSize .q (addr a.result) 0#64).writeSize .q
            (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
            (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a))).read) a.result 8 =
            readLE ((e.cpu.mem.writeSize .q (addr a.result) 0#64).read) a.result 8 := by
          apply u64At_eq_of_agree
          intro j hj
          have h1 : a.result + j < 2 ^ 64 := by unfold Fits at hfit_res; omega
          rw [addr_add_nat a.result j h1]
          exact writeSize_q_unchanged _ _ _ hwe_fit _ (hnw j hj)
        change readLE _ a.result 8 = validResult
        rw [hread]
        exact readLE_writeN _ a.result 8 0#64 hfit_res (by decide)
      have haft_we : HoldsU64 (project e f tr).after
          (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
          (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
        refine ⟨hok, ?_⟩
        rw [project_after, hf_mem, hs12_mem]
        change readLE ((e.cpu.mem.writeSize .q (addr a.result) 0#64).writeN
            (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset))
            (BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)) 8).read
            (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 = _
        rw [readLE_write8 _ _ _ hwe_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok]
      have haft_unchanged : ∀ p, ¬Within a.result 8 p →
          ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 p →
          (project e f tr).after p = m p := by
        intro p hnr hnw
        rw [project_after, hf_mem, hs12_mem,
          writeSize_q_unchanged _ _ _ hwe_fit p hnw,
          writeSize_q_unchanged _ a.result 0#64 hfit_res p hnr, hmem0 p]
      have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
        rw [spec_result_eq_ok hlt hok]
        refine ⟨hst, haft_res, haft_we, ?_, ?_⟩
        · intro i hi
          apply haft_unchanged
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hw; dsimp only [Within, addr] at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            rcases hap_res_st with h | h <;> omega
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hw; dsimp only [Within, addr] at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            unfold builderAddr at hw; omega
        · intro i hi hnot
          apply haft_unchanged
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hw; dsimp only [Within, addr] at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            rcases hap_res_part with h | h <;> omega
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hw; dsimp only [Within, addr] at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            unfold builderAddr at hw; omega
      have hguar_writes : ∀ p ∈ (project e f tr).writes,
          spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) =
            [⟨true, addr a.result, 8⟩,
             ⟨true, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩] := by
          simp [runAccesses, hge, hov]
        rw [project_writes, dataBytes, hacc_all, hfil] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, rfl | rfl, hp_da⟩, _⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_of_add hfit_res hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr ⟨hlt, within_of_add hwe_fit hj⟩)
      have hguar_reads : ∀ p ∈ (project e f tr).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        have hfil : (runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) =
            [⟨false, addr a.builderIndex, 8⟩,
             ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
             ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
             ⟨false, addr (a.state + stateSlotOffset), 8⟩,
             ⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩,
             ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
          simp [runAccesses, hge, hov]
        rw [project_reads, dataBytes, hacc_all, hfil] at hp
        simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, rfl | rfl | rfl | rfl | rfl | rfl, hp_da⟩, hpred⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (state_slot_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (Or.inr (within_config_field_add a hfit_cfg j hj))))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
          rcases hp_da with ⟨j, hj, rfl⟩
          exfalso; have hstk := stack_slot_of_add hbound8 hstack_fits hj; simp [hstk] at hpred
      have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
          (project e f tr).after p = m p := by
        intro p hnw _ _
        exact haft_unchanged p (fun hw => hnw (Or.inl hw)) (fun hw => hnw (Or.inr ⟨hlt, hw⟩))
      have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
          (project e f tr).after p = m p := fun hne => absurd hst hne
      have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun hne => absurd hst hne
      have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
        intro c hc; rw [project_calls, hobs_full] at hc
        rw [calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
        simp at hc
      have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
        rw [project_stack, hobs_full]
        have hsu := stackUse_eq_of_const e
          [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5 a.preset),
           (s6, i6), (s7, i7), (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11), (s12, i12), (s13, i13)] 8
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp_eq _ rfl
            · exact hrsp_eq _ (by rw [hs1_regs])
            · exact hrsp_eq _ (hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs3_regs]; exact hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs4_regs]; exact hs2_other .rsp (by decide))
            · exact hrsp_eq _ (by rw [hs5_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs6_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs7_other .rsp (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs8_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs9_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs10_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs11_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ (by rw [hs12_regs, hs11_other .rsp (by decide) (by decide), hs2_other .rsp (by decide)])
            · exact hrsp_eq _ hrsp_s13) (by simp)
        rw [hsu]; simp [spec, InitiateBuilderExit.spec]
      have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
        rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
      have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
        { result := hguar_result
          writes := hguar_writes
          reads := hguar_reads
          unchanged := hguar_unchanged
          rollback := hguar_rollback
          noFailedEffects := hguar_noFailed
          calls := hguar_calls
          stack := hguar_stack
          steps := hguar_steps
          effects := rfl }
      have hret : Returned e f := by
        refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
        · intro r hr
          have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
          have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
          have hnr9 : r ≠ .r9 := calleeSaved_ne_r9 hr
          have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
          rw [hf_eq]; simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView_q]
          rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs13_other r hnrax hnr9, hs2_other r hnrsi]
        · rw [hf_eq]; exact hs13_df.trans hadm.direction
      have hproj_reads : (project e f tr).reads =
          ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == false) |>.flatMap
            DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [project_reads]; simp [dataBytes, hacc_all]
      have hproj_writes : (project e f tr).writes =
          ((runAccesses m a (e.cpu.regs.get .rsp)).filter (·.write == true) |>.flatMap
            DataAccess.addresses |>.filter fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [project_writes]; simp [dataBytes, hacc_all]
      have hproj_calls : (project e f tr).calls = [] := by
        rw [project_calls, hobs_full]
        exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
        rw [project_steps]; dsimp only [tr, runInstrs]
        simp only [hge, hov, ↓reduceIte, List.length_cons, List.length_nil]
      exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', tr1', hrun1, hcl1, hguar1, _, hrds1, hwrs1, hcls1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f2', tr2', hrun2, hcl2, hguar2, _, hrds2, hwrs2, hcls2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr1, hr1, hc1, hp1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2 hc2
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent1.2.2.2.2.2.2.1
  have hfit_cfg : Fits a.config CONFIG_SIZE := hent1.2.2.2.2.2.2.2.2.1
  have hagree_field : ∀ off, off + 8 ≤ beaconStateMinBytes a.preset →
      u64At m₁ (a.state + off) = u64At m₂ (a.state + off) := by
    intro off hoff
    refine u64At_eq_of_agree (fun j hj => hnonsec _ (Or.inl (within_state_field_add a hfit_st hoff j hj)) not_false)
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a :=
    hagree_field (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
  have hboff_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a :=
    hagree_field (buildersOffset a.preset) (builders_offset_fits a.preset)
  have hslot_eq : stateSlot m₁ a = stateSlot m₂ a :=
    hagree_field stateSlotOffset (state_slot_offset_fits a.preset)
  have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    simp only [currentEpoch, hslot_eq]
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    refine u64At_eq_of_agree (fun j hj => ?_)
    have h1 : a.builderIndex + j < 2 ^ 64 := by unfold Fits at hfit_idx; omega
    have hw : Within a.builderIndex 8 (addr a.builderIndex + BitVec.ofNat 64 j) := by
      rw [addr_add_nat a.builderIndex j h1]
      dsimp only [Within, addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact ⟨Nat.le_add_right _ _, by omega⟩
    exact hnonsec _ (Or.inr (Or.inr (Or.inl hw))) not_false
  have hdelay_eq : minBuilderWithdrawabilityDelay m₁ a = minBuilderWithdrawabilityDelay m₂ a :=
    u64At_eq_of_agree (fun j hj => hnonsec _ (Or.inr (Or.inr (Or.inr (within_config_field_add a hfit_cfg j hj)))) not_false)
  have hacc_eq : runAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      runAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
    simp only [runAccesses, hcnt_eq, hidx_eq, hepoch_eq, hdelay_eq, hrsp_eq, builderAddr, hboff_eq]
  have hinst_eq : (runInstrs m₁ a).length = (runInstrs m₂ a).length := by
    simp only [runInstrs, hcnt_eq, hidx_eq, hepoch_eq, hdelay_eq]
  have hpf := pubFilter_eq hpub
  change r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps
  rw [hp1, hp2]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, hguar1.effects.trans hguar2.effects.symm, ?_⟩
  · change (project e₁ f1' tr1').reads = (project e₂ f2' tr2').reads
    rw [hrds1, hrds2, hacc_eq]
    change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
    rw [hpf]
  · change (project e₁ f1' tr1').writes = (project e₂ f2' tr2').writes
    rw [hwrs1, hwrs2, hacc_eq]
    change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
    rw [hpf]
  · change (project e₁ f1' tr1').steps = (project e₂ f2' tr2').steps
    rw [hstp1, hstp2, hinst_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x400000, 0x500000, 0x600000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := (mkCodeMem base bytes1).writeSize .q (addr (a.state + buildersOffset .minimal)) 0x2988#64
  let regs : Regs := (((((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi
    (addr a.builderIndex)).set .rdx (addr a.config)).set .rcx (addr a.result))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.result 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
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
  have hfit_part_off : Fits (a.state + buildersOffset .minimal) 8 := by
    unfold Fits a buildersOffset; decide
  have hload0 : bytesLoaded bytes1 base (mkCodeMem base bytes1) :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hload : bytesLoaded bytes1 base mem := by
    refine bytesLoaded_of_writeSize_q hload0 hfit_part_off fun p hp hc => ?_
    unfold Within buildersOffset at hp
    dsimp only [a, base] at hp hc
    have hsz77 : bytes1.size = 77 := by decide
    rw [hsz77] at hc
    bv_omega
  have hpart_off : buildersPartOffset mem.read a = 0x2988 := by
    unfold buildersPartOffset
    exact readLE_writeN _ (a.state + buildersOffset .minimal) 8 0x2988#64 hfit_part_off (by decide)
  have hpart_cnt : buildersCount mem.read a = 0 := by
    unfold buildersCount
    have hnw : ∀ j < 8, ¬Within (a.state + buildersOffset .minimal) 8
        (addr (a.state + buildersCountOffset .minimal + j)) := by
      intro j hj hw
      unfold Within buildersOffset buildersCountOffset addr at hw
      dsimp only [a, buildersOffset] at hw
      have hlt : 1048576 + (10616 + 8) + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hw
      omega
    have hagree : u64At mem.read (a.state + buildersCountOffset .minimal) =
        u64At (mkCodeMem base bytes1).read (a.state + buildersCountOffset .minimal) := by
      apply u64At_eq_of_agree
      intro j hj
      have h1 : a.state + buildersCountOffset .minimal + j < 2 ^ 64 := by
        unfold buildersCountOffset buildersOffset; dsimp only [a]; omega
      rw [addr_add_nat _ j h1]
      exact writeSize_q_unchanged _ _ _ hfit_part_off _ (hnw j hj)
    rw [hagree]
    decide
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes buildersCountOffset buildersOffset; decide,
      by rw [hpart_off],
      by rw [hpart_off]; unfold beaconStateMinBytes buildersCountOffset buildersOffset; decide,
      by rw [hpart_off, hpart_cnt]; unfold Fits a; decide,
      by decide, by unfold Fits a; decide,
      by decide, by unfold Fits a CONFIG_SIZE; decide,
      by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide),
      by rw [hpart_off, hpart_cnt]; exact Or.inr (by unfold a; decide),
      Or.inr (by unfold a; decide),
      Or.inr (by unfold a CONFIG_SIZE; decide),
      Or.inl (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide),
      Or.inl (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide),
      by rw [hpart_off, hpart_cnt]; exact Or.inl (by unfold a; decide),
      by rw [hpart_off, hpart_cnt]; exact Or.inl (by unfold a; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx; simp [argsList, InitiateBuilderExit.argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := by
          intro i hi
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, InitiateBuilderExit.argsList, a, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr : mem.readSize .q rsp = 0#64 := by
            have h0 : (mkCodeMem base bytes1).readSize .q rsp = 0#64 := by decide
            rw [← h0]
            apply readSize_eq_of_agree
            intro j hj
            have hnw : ¬Within (a.state + buildersOffset .minimal) 8 (rsp + BitVec.ofNat 64 j) := by
              unfold Within buildersOffset a rsp; bv_omega
            exact writeSize_q_unchanged _ _ _ hfit_part_off _ hnw
          change canonical (mem.readSize .q rsp) = true
          rw [hr]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [stack, stackLow, e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 77
            bv_omega
          · dsimp only [spec, InitiateBuilderExit.spec, readable]
            rw [hpart_off, hpart_cnt]
            unfold Within a beaconStateMinBytes buildersCountOffset buildersOffset CONFIG_SIZE
            bv_omega
          · dsimp only [spec, InitiateBuilderExit.spec, writable]
            rw [hpart_cnt]
            unfold Within a
            bv_omega
        dataApart := fun p hp => by
          dsimp only [spec, InitiateBuilderExit.spec, writable] at hp
          rw [hpart_cnt] at hp
          rcases hp with hp | ⟨hlt, _⟩
          · change ¬(p - 0x10000#64).toNat < 77
            unfold Within a at hp
            bv_omega
          · omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hp => by
          dsimp only [spec, InitiateBuilderExit.spec, writable] at hp
          rw [hpart_cnt] at hp
          rcases hp with hp | ⟨hlt, _⟩
          · exact ⟨trivial, Or.inl hp⟩
          · omega }

end Lantern.X86_64.lantern_initiate_builder_exit
