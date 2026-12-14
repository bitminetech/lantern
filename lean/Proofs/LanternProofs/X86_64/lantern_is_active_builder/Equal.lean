import LanternReference.IsActiveBuilder
import LanternModels.X86_64.lantern_is_active_builderImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_active_builder` (`fork` object, 68 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_is_active_builder

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_active_builder
open Lantern.Reference
open Lantern.Reference.IsActiveBuilder
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsActiveBuilder.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 68 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 : Instr :=
  ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i2 : Instr :=
  ⟨.jcc .ae 0x32#64, 2⟩
private def i3 : Instr :=
  ⟨.imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes)), 4⟩
private def i4 (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private def i5 : Instr :=
  ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i6 : Instr :=
  ⟨.mov .q (.mem { base := some .rdx }) (.imm 0#64), 7⟩
private def i7 : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .r9, disp := BitVec.ofNat 64 builderDepositEpochOffset }), 4⟩
private def i8 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (finalizedCheckpointEpochOffset p) }), 7⟩
private def i9 : Instr :=
  ⟨.jcc .ae 0x0d#64, 2⟩
private def i10 : Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i11 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .r9, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset })
    (.imm 0xffffffffffffffff#64), 5⟩
private def i12 : Instr :=
  ⟨.setcc .e (.reg .rax), 3⟩
private def i13 : Instr :=
  ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i14 : Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i15 : Instr :=
  ⟨.ret, 1⟩
private def i16 : Instr :=
  ⟨.mov .d (.reg .rax) (.imm 0x1f#64), 5⟩
private def i17 : Instr :=
  ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x03 => some (i1 p)
  | 0x0a => some i2
  | 0x0c => some i3
  | 0x10 => some (i4 p)
  | 0x17 => some i5
  | 0x1a => some i6
  | 0x21 => some i7
  | 0x25 => some (i8 p)
  | 0x2c => some i9
  | 0x2e => some i10
  | 0x30 => some i11
  | 0x35 => some i12
  | 0x38 => some i13
  | 0x3b => some i14
  | 0x3d => some i15
  | 0x3e => some i16
  | 0x43 => some i17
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

private theorem finalized_offset_fits (p : Preset) :
    finalizedCheckpointEpochOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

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

private theorem within_builder_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {i : Nat} (hi : i < buildersCount m a) {off : Nat} (hoff : off + 8 ≤ builderMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a i + off) + BitVec.ofNat 64 j) := by
  have hmul : builderMemBytes * i + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    calc builderMemBytes * i + builderMemBytes
        = builderMemBytes * (i + 1) := by rw [Nat.mul_succ]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hi
  have h1 : builderAddr m a i + off + j < 2 ^ 64 := by
    unfold builderAddr Fits at *; omega
  rw [addr_add_nat (builderAddr m a i + off) j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  dsimp only [builderAddr]
  omega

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

private theorem step_mov_reg_imm_d (s : Cpu) (r : GPR) (v : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = Value.writeView .d (s.regs.get r) (Value.trunc .d v) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s =
      (s.setReg .d r (Value.trunc .d v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.readOperand, Cpu.writeOperand, Operand.isMem, wellFormed2]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_imul_r9_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 builderMemBytes)).1 ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes))
    (len := 4) hlive (by decide) rfl
  dsimp [i3]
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
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.mem.readSize .q (s.regs.get base + disp) ∧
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
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, getReg_q, Flags.addResult]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ _ _ (Ne.symm hg)]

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

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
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
        flags := Flags.sub .q (s.regs.get r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, hlock, Cpu.readOperand, Cpu.readMem, getReg_q, wellFormed2,
    Operand.isMem, Cpu.setFlags, Cpu.setRip]

private theorem step_cmp_mem_imm_q (s : Cpu) (ea : Ea) (v : Val) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.mem ea) (.imm v), len⟩ s =
      { s with
        flags := Flags.sub .q
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) v s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, hlock, Cpu.readOperand, Cpu.readMem, wellFormed2,
    Operand.isMem, Cpu.setFlags, Cpu.setRip]

private theorem step_setcc_e_reg (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.setcc .e (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = Value.writeView .b (s.regs.get r) (if Cc.eval .e s.flags then 1#64 else 0#64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.setcc .e (.reg r), len⟩ s =
      (s.setReg .b r (if Cc.eval .e s.flags then 1#64 else 0#64)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ _ _ (Ne.symm hg)]

private theorem writeView_b_zero_reg (v : BitVec 64) (b : Bool) (h0 : v = 0#64) :
    Value.writeView .b v (if b then 1#64 else 0#64) = if b then 1#64 else 0#64 := by
  subst h0
  cases b <;> decide

private theorem cc_ae_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem cc_e_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h0 : (a - b).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_sub] at h0
    apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    omega
  · intro h; subst h; simp

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

/-! ### Trace & DataAccess Invariants -/

private def runInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  let idx := builderIndexVal m a
  if buildersCount m a ≤ idx then
    [i0, i1 a.preset, i2, i16, i17]
  else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a idx then
    [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8 a.preset, i9, i14, i15]
  else
    [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8 a.preset, i9, i10, i11, i12, i13, i14, i15]

private def runAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  let idx := builderIndexVal m a
  if buildersCount m a ≤ idx then
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, rsp0, 8⟩]
  else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a idx then
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, addr (builderAddr m a idx + builderDepositEpochOffset), 8⟩,
     ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩,
     ⟨false, rsp0, 8⟩]
  else
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, addr (builderAddr m a idx + builderDepositEpochOffset), 8⟩,
     ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩,
     ⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, rsp0, 8⟩]

private theorem writeView_d_31 (old : Val) :
    Value.writeView .d old (Value.trunc .d 0x1f#64) = 31#64 := by
  simp [Value.writeView, Value.trunc]
  decide

private theorem project_status (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).status = (f.regs.get .rax).toNat := rfl

private theorem project_after (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).after = f.mem.read := rfl

private theorem builderIndexVal_lt (m : Lantern.Reference.Memory) (a : Args) :
    builderIndexVal m a < 2 ^ 64 := Mem.u64At_lt m _

private theorem buildersCount_lt (m : Lantern.Reference.Memory) (a : Args) :
    buildersCount m a < 2 ^ 64 := Mem.u64At_lt m _

private theorem builderDepositEpoch_lt (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    builderDepositEpoch m a i < 2 ^ 64 := Mem.u64At_lt m _

private theorem finalizedCheckpointEpoch_lt (m : Lantern.Reference.Memory) (a : Args) :
    finalizedCheckpointEpoch m a < 2 ^ 64 := Mem.u64At_lt m _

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
  have hsz : (presetBytes a.preset).size = 68 := presetBytes_size a.preset
  have hlive0 : e.cpu.ms = none := hadm.live
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rwa [hload_fn] at hl
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentryOff]
  have hargs_len : (argsList a).length = 3 := rfl
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have hv0 := hadm.argValues 0 (by simp [hargs_len])
    simpa [argsList, sysvArgRegs] using hv0
  have hrsi0 : e.cpu.regs.get .rsi = addr a.builderIndex := by
    have hv1 := hadm.argValues 1 (by simp [hargs_len])
    simpa [argsList, sysvArgRegs] using hv1
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    have hv2 := hadm.argValues 2 (by simp [hargs_len])
    simpa [argsList, sysvArgRegs] using hv2
  have hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hstack_fits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 :=
    hadm.stackFits
  have hbound8 : e.bound = 8 := hbound
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hapart_out_st : Apart a.out 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.1
  have hapart_out_part : Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.2.2.2.2.2.2.1
  have hrsp_eq : ∀ q : Val, (q = e.cpu.regs.get .rsp) →
      (e.cpu.regs.get .rsp + 8 - q).toNat = 8 := fun q hq => by
    subst hq
    have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h8]; rfl
  -- Instruction 0: mov (%rsi), %rsi at 0x00 (len 3)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0 rfl (by dsimp [i0]; rw [hsz]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { e.cpu with
      regs := e.cpu.regs.set .rsi (e.cpu.mem.readSize .q (e.cpu.regs.get .rsi + 0#64)),
      rip := e.cpu.rip + 3#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    simpa [Ea.addr, Ea.offset] using step_mov_reg_mem_q e.cpu .rsi { base := some .rsi } 3 hlive0 rfl
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hlive0
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0x03 := by rw [hs1_eq]; dsimp only; rw [hrip0, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = e.cpu.flags.df := by rw [hs1_eq]
  have hs1_rsi : s1.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs1_eq, regs_set_same, hrsi0, BitVec.add_zero]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.builderIndex hmem0 hfit_idx
  have hs1_other : ∀ g, g ≠ .rsi → s1.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs1_eq]; exact regs_set_ne _ _ _ (Ne.symm hg) _
  have hs1_acc : accessOf i0 e.cpu = [⟨false, addr a.builderIndex, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset, hrsi0]
  -- Instruction 1: cmpq buildersCountOffset(%rdi), %rsi at 0x03 (len 7)
  have hf1 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x03 (i1 a.preset)
      (by rwa [hs1_mem]) hs1_rip rfl (by dsimp [i1]; rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hrdi_s1 : s1.regs.get .rdi = addr a.state := by rw [hs1_other .rdi (by decide), hrdi0]
  have hrdx_s1 : s1.regs.get .rdx = addr a.out := by rw [hs1_other .rdx (by decide), hrdx0]
  have hrsp_s1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_other .rsp (by decide)
  have hcnt_addr : s1.regs.get .rdi + BitVec.ofNat 64 (buildersCountOffset a.preset) =
      addr (a.state + buildersCountOffset a.preset) := by
    rw [hrdi_s1]
    exact addr_add_nat a.state (buildersCountOffset a.preset)
      (by have := builders_count_offset_fits a.preset; unfold Fits at hfit_st; omega)
  have hcnt_ea : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
      s1 (s1.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hcnt_addr]
  have hs2_eq : s2 = { s1 with
      flags := Flags.sub .q (s1.regs.get .rsi)
        (s1.mem.readSize .q (addr (a.state + buildersCountOffset a.preset))) s1.flags,
      rip := s1.rip + 7#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_cmp_reg_mem_q s1 .rsi
      { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } 7 hs1_live rfl,
      hcnt_ea]
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, hs1_mem]
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 0x0a := by rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_df : s2.flags.df = e.cpu.flags.df := by rw [hs2_eq]; exact hs1_df
  have hs2_regs : s2.regs = s1.regs := by rw [hs2_eq]
  have hcnt_read : s1.mem.readSize .q (addr (a.state + buildersCountOffset a.preset)) =
      BitVec.ofNat 64 (buildersCount m a) := by
    rw [hs1_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + buildersCountOffset a.preset) hmem0
      (by have := builders_count_offset_fits a.preset; unfold Fits at *; omega)
  have hs2_ae : Cc.eval .ae s2.flags = decide (buildersCount m a ≤ builderIndexVal m a) := by
    rw [hs2_eq]; dsimp only
    rw [hs1_rsi, hcnt_read, cc_ae_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (buildersCount_lt m a), Nat.mod_eq_of_lt (builderIndexVal_lt m a)]
  have hs2_acc : accessOf (i1 a.preset) s1 =
      [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i1, Ea.addr, Ea.offset, hcnt_addr]
  -- Instruction 2: jae +0x32 at 0x0a (len 2) -> 0x3e if ae else 0x0c
  have hf2 : e.fetch s2 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x0a i2
      (by rwa [hs2_mem]) hs2_rip rfl (by dsimp [i2]; rw [hsz]; decide)
  have hcan_i2 : canonical (s2.rip + 2#64 + 0x32#64) = true := by
    rw [hs2_rip, show e.base + BitVec.ofNat 64 0x0a + 2#64 + 0x32#64 = e.base + BitVec.ofNat 64 0x3e by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact bytesLoaded_canonical_at hload0 0x3e (by omega)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = { s2 with
      rip := if Cc.eval .ae s2.flags = true then s2.rip + 2#64 + 0x32#64 else s2.rip + 2#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    exact step_jcc .ae 0x32#64 (s := s2) (len := 2) (by simp [Live, hs2_live]) (fun _ => hcan_i2)
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_df : s3.flags.df = e.cpu.flags.df := by rw [hs3_eq]; exact hs2_df
  have hs3_regs : s3.regs = s1.regs := by rw [hs3_eq]; exact hs2_regs
  have hs3_acc : accessOf i2 s2 = [] := by simp [accessOf, dataAccesses, i2]
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · -- Branch 1: invalid builder index -> movl $0x1f, %eax; ret
    have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 0x3e := by
      rw [hs3_eq]; dsimp only
      simp only [hs2_ae, hge, decide_true, ↓reduceIte, hs2_rip]
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hf16 : e.fetch s3 = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x3e i16
        (by rwa [hs3_mem]) hs3_rip rfl (by dsimp [i16]; rw [hsz]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i16 s3 := ⟨_, rfl⟩
    have h16 : s4.ms = none ∧ s4.mem = s3.mem ∧ s4.rip = s3.rip + 5#64 ∧
        s4.flags = s3.flags ∧
        s4.regs.get .rax = Value.writeView .d (s3.regs.get .rax) (Value.trunc .d 0x1f#64) ∧
        (∀ g, g ≠ .rax → s4.regs.get g = s3.regs.get g) := by
      rw [hs4_raw]; dsimp only [i16]
      exact step_mov_reg_imm_d s3 .rax 0x1f#64 5 hs3_live
    have hs4_live : s4.ms = none := h16.1
    have hs4_mem : s4.mem = e.cpu.mem := by rw [h16.2.1, hs3_mem]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x43 := by
      rw [h16.2.2.1, hs3_rip, BitVec.add_assoc]; rfl
    have hs4_df : s4.flags.df = e.cpu.flags.df := by rw [h16.2.2.2.1]; exact hs3_df
    have hs4_rax : s4.regs.get .rax = 31#64 := by
      rw [h16.2.2.2.2.1]; exact writeView_d_31 _
    have hs4_other : ∀ g, g ≠ .rax → s4.regs.get g = s1.regs.get g := by
      intro g hg; rw [h16.2.2.2.2.2 g hg, hs3_regs]
    have hs4_acc : accessOf i16 s3 = [] := by simp [accessOf, dataAccesses, operandAccess, i16]
    have hf17 : e.fetch s4 = some i17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x43 i17
        (by rwa [hs4_mem]) hs4_rip rfl (by dsimp [i17]; rw [hsz]; decide)
    have hrsp_s4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_other .rsp (by decide), hrsp_s1]
    have hcan_s4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_mem, hrsp_s4]; exact hret_can
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i17 s4 := ⟨_, rfl⟩
    have hf_eq : f = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
        rip := s4.mem.readSize .q (s4.regs.get .rsp) } := by
      rw [hf_raw]; dsimp only [i17]
      exact step_ret_taken (by simp [Live, hs4_live]) (by simpa [Cpu.readMem] using hcan_s4)
    have hf_acc : accessOf i17 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i17, hrsp_s4]
    let instrs : List Instr := [i0, i1 a.preset, i2, i16, i17]
    let tr : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i16), (s4.rip, i17)]
    have hobs : observe e.cpu instrs =
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i16), (s4, i17)] := by
      simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
    have hr4 : Run e.fetch s4 [(s4.rip, i17)] f := hf_raw ▸ .step hs4_live hf17 (.nil _)
    have hr3 : Run e.fetch s3 [(s3.rip, i16), (s4.rip, i17)] f := .step hs3_live hf16 (hs4_raw ▸ hr4)
    have hr2 : Run e.fetch s2 [(s2.rip, i2), (s3.rip, i16), (s4.rip, i17)] f := .step hs2_live hf2 (hs3_raw ▸ hr3)
    have hr1 : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i16), (s4.rip, i17)] f :=
      .step hs1_live hf1 (hs2_raw ▸ hr2)
    have hrun : Run e.fetch e.cpu tr f := by
      exact .step hlive0 hf0 (hs1_raw ▸ hr1)
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, i0, i1, i2, i16, i17]
    have hmap_snd : tr.map Prod.snd = instrs := rfl
    have hobs_full : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i16), (s4, i17)] := by
      rw [hmap_snd, hobs]
    have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
        runAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hs1_acc, hs2_acc, hs3_acc, hs4_acc, hf_acc, runAccesses, hge, ↓reduceIte]
      rfl
    have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hf_eq]; simp only [hs4_mem, hrsp_s4]
    have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
      rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s4]; exact regs_set_same _ _ _
    have hf_rax : f.regs.get .rax = 31#64 := by
      rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]; rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs4_rax]
    have hf_mem : f.mem = e.cpu.mem := by rw [hf_eq]; exact hs4_mem
    have hst : (project e f tr).status = Status.INVALID_VALIDATOR_INDEX := by
      rw [project_status, hf_rax]; rfl
    have haft : (project e f tr).after = m := by
      rw [project_after, hf_mem]; funext p; exact hmem0 p
    have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
      rw [hst, haft, spec_result_eq_error hge]
      exact ⟨rfl, fun _ _ => rfl⟩
    have hguar_writes : ∀ p ∈ (project e f tr).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [project_writes] at hp
      simp only [dataBytes, hacc_all, runAccesses, hge, ↓reduceIte,
        List.filter_cons, List.filter_nil] at hp
      simp at hp
    have hguar_reads : ∀ p ∈ (project e f tr).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [project_reads] at hp
      simp only [dataBytes, hacc_all, runAccesses, hge, ↓reduceIte,
        List.filter_cons, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, beq_self_eq_true, ↓reduceIte, List.mem_filter, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hpred⟩
      · exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
      · exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
      · exfalso
        have hstk := stack_slot_of_add hbound8 hstack_fits hj
        simp [hstk] at hpred
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e f tr).after p = m p := by
      intro p _ _ _; rw [project_after, hf_mem]; exact hmem0 p
    have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
        (project e f tr).after p = m p := fun _ p hst' => False.elim hst'
    have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun _ => rfl
    have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
      intro c hc
      rw [project_calls, hobs_full] at hc
      rw [calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
      simp at hc
    have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
      rw [project_stack, hobs_full]
      have hsu := stackUse_eq_of_const e
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i16), (s4, i17)] 8 (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hrsp_eq _ rfl
        · exact hrsp_eq _ hrsp_s1
        · exact hrsp_eq _ (by rw [hs2_regs]; exact hrsp_s1)
        · exact hrsp_eq _ (by rw [hs3_regs]; exact hrsp_s1)
        · exact hrsp_eq _ hrsp_s4) (by simp)
      rw [hsu]; simp [spec, IsActiveBuilder.spec]
    have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
      rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
    have hguar_effects : spec.effects m a (project e f tr).status (project e f tr).effects := rfl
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
        effects := hguar_effects }
    have hret : Returned e f := by
      refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
      · intro r hr
        have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
        have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
        have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
        rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
        rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs4_other r hnrax, hs1_other r hnrsi]
      · rw [hf_eq]; exact hs4_df.trans hadm.direction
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
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
      rw [project_steps]; dsimp only [tr, runInstrs]; simp only [hge, ↓reduceIte, List.length_cons, List.length_nil]
    exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩
  · -- Branch 2 & 3: idx < buildersCount m a
    have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 0x0c := by
      rw [hs3_eq]; dsimp only
      simp only [hs2_ae, hge, decide_false, Bool.false_eq_true, ↓reduceIte, hs2_rip]
      rw [BitVec.add_assoc]; rfl
    -- Instruction 3: imulq $0x60, %rsi, %r9 at 0x0c (len 4)
    have hf3 : e.fetch s3 = some i3 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x0c i3
        (by rwa [hs3_mem]) hs3_rip rfl (by dsimp [i3]; rw [hsz]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
    have hi3_step : s4.ms = none ∧ s4.mem = s3.mem ∧ s4.rip = s3.rip + 4#64 ∧
        s4.flags.df = s3.flags.df ∧
        s4.regs.get .r9 = (Value.imulPair .q (s3.regs.get .rsi) (BitVec.ofNat 64 builderMemBytes)).1 ∧
        (∀ g, g ≠ .r9 → s4.regs.get g = s3.regs.get g) := by
      rw [hs4_raw]; exact step_imul_r9_rsi s3 hs3_live
    have hs4_live : s4.ms = none := hi3_step.1
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hi3_step.2.1, hs3_mem]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x10 := by
      rw [hi3_step.2.2.1, hs3_rip, BitVec.add_assoc]; rfl
    have hs4_df : s4.flags.df = e.cpu.flags.df := by rw [hi3_step.2.2.2.1]; exact hs3_df
    have hmul_bound : builderMemBytes * builderIndexVal m a + builderMemBytes ≤
        builderMemBytes * buildersCount m a := by
      calc builderMemBytes * builderIndexVal m a + builderMemBytes
          = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
        _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
    have hidx_lt63 : builderIndexVal m a < 2 ^ 63 := by
      have hfit_part' : a.state + buildersPartOffset m a + 96 * buildersCount m a ≤ 2 ^ 64 := hfit_part
      have hmul' : 96 * builderIndexVal m a + 96 ≤ 96 * buildersCount m a := hmul_bound
      omega
    have hs4_r9 : s4.regs.get .r9 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
      rw [hi3_step.2.2.2.2.1, hs3_regs, hs1_rsi,
        imulPair_q_of_small (builderIndexVal m a) builderMemBytes hidx_lt63 (by decide),
        Nat.mul_comm]
    have hs4_other : ∀ g, g ≠ .r9 → s4.regs.get g = s1.regs.get g := by
      intro g hg; rw [hi3_step.2.2.2.2.2 g hg, hs3_regs]
    have hs4_acc : accessOf i3 s3 = [] := by simp [accessOf, dataAccesses, operandAccess, i3]
    -- Instruction 4: addq buildersOffset(%rdi), %r9 at 0x10 (len 7)
    have hf4 : e.fetch s4 = some (i4 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x10 (i4 a.preset)
        (by rwa [hs4_mem]) hs4_rip rfl (by dsimp [i4]; rw [hsz]; decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (i4 a.preset) s4 := ⟨_, rfl⟩
    have hi4_step : s5.ms = none ∧ s5.mem = s4.mem ∧ s5.rip = s4.rip + 7#64 ∧
        s5.flags.df = s4.flags.df ∧
        s5.regs.get .r9 = s4.regs.get .r9 +
          s4.mem.readSize .q (s4.regs.get .rdi + BitVec.ofNat 64 (buildersOffset a.preset)) ∧
        (∀ g, g ≠ .r9 → s5.regs.get g = s4.regs.get g) := by
      rw [hs5_raw]; dsimp only [i4]
      exact step_add_reg_mem_q s4 .r9 .rdi (BitVec.ofNat 64 (buildersOffset a.preset)) 7 hs4_live
    have hs5_live : s5.ms = none := hi4_step.1
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hi4_step.2.1, hs4_mem]
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 0x17 := by
      rw [hi4_step.2.2.1, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_df : s5.flags.df = e.cpu.flags.df := by rw [hi4_step.2.2.2.1]; exact hs4_df
    have hrdi_s4 : s4.regs.get .rdi = addr a.state := by rw [hs4_other .rdi (by decide), hrdi_s1]
    have hbo_addr : s4.regs.get .rdi + BitVec.ofNat 64 (buildersOffset a.preset) =
        addr (a.state + buildersOffset a.preset) := by
      rw [hrdi_s4]
      exact addr_add_nat a.state (buildersOffset a.preset)
        (by have := builders_offset_fits a.preset; unfold Fits at hfit_st; omega)
    have hbo_read : s4.mem.readSize .q (s4.regs.get .rdi + BitVec.ofNat 64 (buildersOffset a.preset)) =
        BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs4_mem, hbo_addr]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + buildersOffset a.preset) hmem0
        (by have := builders_offset_fits a.preset; unfold Fits at *; omega)
    have hs5_r9 : s5.regs.get .r9 =
        BitVec.ofNat 64 (buildersPartOffset m a + builderMemBytes * builderIndexVal m a) := by
      rw [hi4_step.2.2.2.2.1, hs4_r9, hbo_read, ← BitVec.ofNat_add, Nat.add_comm]
    have hs5_other : ∀ g, g ≠ .r9 → s5.regs.get g = s1.regs.get g := by
      intro g hg; rw [hi4_step.2.2.2.2.2 g hg, hs4_other g hg]
    have hs5_acc : accessOf (i4 a.preset) s4 =
        [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i4, Ea.addr, Ea.offset, hbo_addr]
    -- Instruction 5: addq %rdi, %r9 at 0x17 (len 3)
    have hf5 : e.fetch s5 = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x17 i5
        (by rwa [hs5_mem]) hs5_rip rfl (by dsimp [i5]; rw [hsz]; decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
    have hi5_step : s6.ms = none ∧ s6.mem = s5.mem ∧ s6.rip = s5.rip + 3#64 ∧
        s6.flags.df = s5.flags.df ∧
        s6.regs.get .r9 = s5.regs.get .r9 + s5.regs.get .rdi ∧
        (∀ g, g ≠ .r9 → s6.regs.get g = s5.regs.get g) := by
      rw [hs6_raw]; dsimp only [i5]
      exact step_add_reg_reg_q s5 .r9 .rdi 3 hs5_live
    have hs6_live : s6.ms = none := hi5_step.1
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hi5_step.2.1, hs5_mem]
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 0x1a := by
      rw [hi5_step.2.2.1, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_df : s6.flags.df = e.cpu.flags.df := by rw [hi5_step.2.2.2.1]; exact hs5_df
    have hrdi_s5 : s5.regs.get .rdi = addr a.state := by rw [hs5_other .rdi (by decide), hrdi_s1]
    have hs6_r9 : s6.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hi5_step.2.2.2.2.1, hs5_r9, hrdi_s5]
      change BitVec.ofNat 64 (buildersPartOffset m a + builderMemBytes * builderIndexVal m a) +
          BitVec.ofNat 64 a.state =
        BitVec.ofNat 64 (a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a)
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs6_other : ∀ g, g ≠ .r9 → s6.regs.get g = s1.regs.get g := by
      intro g hg; rw [hi5_step.2.2.2.2.2 g hg, hs5_other g hg]
    have hs6_acc : accessOf i5 s5 = [] := by simp [accessOf, dataAccesses, operandAccess, i5]
    -- Instruction 6: movq $0, (%rdx) at 0x1a (len 7)
    have hf6 : e.fetch s6 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x1a i6
        (by rwa [hs6_mem]) hs6_rip rfl (by dsimp [i6]; rw [hsz]; decide)
    have hrdx_s6 : s6.regs.get .rdx = addr a.out := by rw [hs6_other .rdx (by decide), hrdx_s1]
    have hout_ea : Ea.addr { base := some .rdx } s6 (s6.rip + 7#64) = addr a.out := by
      simp [Ea.addr, Ea.offset, hrdx_s6]
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i6 s6 := ⟨_, rfl⟩
    have hs7_eq : s7 = { s6 with
        mem := s6.mem.writeSize .q (addr a.out) 0#64,
        rip := s6.rip + 7#64 } := by
      rw [hs7_raw]; dsimp only [i6]
      rw [step_mov_mem_imm_q s6 { base := some .rdx } 0#64 7 hs6_live rfl, hout_ea]
    have hs7_live : s7.ms = none := by rw [hs7_eq]; exact hs6_live
    have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 0x21 := by rw [hs7_eq]; dsimp only; rw [hs6_rip, BitVec.add_assoc]; rfl
    have hs7_df : s7.flags.df = e.cpu.flags.df := by rw [hs7_eq]; exact hs6_df
    have hs7_regs : s7.regs = s6.regs := by rw [hs7_eq]
    have hs7_mem : s7.mem = e.cpu.mem.writeSize .q (addr a.out) 0#64 := by
      rw [hs7_eq, hs6_mem]
    have hload7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by
      rw [hs7_mem]
      exact bytesLoaded_of_writeSize_q hload0 hfit_out fun p hp hc =>
        hadm.dataApart p hp (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
    have hs7_acc : accessOf i6 s6 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i6, Ea.addr, Ea.offset, hrdx_s6]
    -- Instruction 7: movq 0x50(%r9), %rax at 0x21 (len 4)
    have hf7 : e.fetch s7 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 0x21 i7
        hload7 hs7_rip rfl (by dsimp [i7]; rw [hsz]; decide)
    have hr9_s7 : s7.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs7_regs, hs6_r9]
    have hdep_fit : Fits (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) 8 := by
      have := hmul_bound; have : builderDepositEpochOffset + 8 ≤ builderMemBytes := by decide
      unfold builderAddr Fits at *; omega
    have hdep_addr : s7.regs.get .r9 + BitVec.ofNat 64 builderDepositEpochOffset =
        addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      rw [hr9_s7]
      exact addr_add_nat _ _ (by unfold Fits at hdep_fit; omega)
    have hdep_ea : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 builderDepositEpochOffset }
        s7 (s7.rip + 4#64) = addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      simp [Ea.addr, Ea.offset, hdep_addr]
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i7 s7 := ⟨_, rfl⟩
    have hs8_eq : s8 = { s7 with
        regs := s7.regs.set .rax (s7.mem.readSize .q
          (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset))),
        rip := s7.rip + 4#64 } := by
      rw [hs8_raw]; dsimp only [i7]
      rw [step_mov_reg_mem_q s7 .rax _ 4 hs7_live rfl, hdep_ea]
    have hs8_live : s8.ms = none := by rw [hs8_eq]; exact hs7_live
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]
    have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 0x25 := by rw [hs8_eq]; dsimp only; rw [hs7_rip, BitVec.add_assoc]; rfl
    have hs8_df : s8.flags.df = e.cpu.flags.df := by rw [hs8_eq]; exact hs7_df
    have hdep_read : s7.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) =
        BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      have hread_eq : s7.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) =
          e.cpu.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) := by
        apply readSize_eq_of_agree
        intro j hj
        have h1 : builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset + j < 2 ^ 64 := by
          unfold Fits at hdep_fit; omega
        rw [addr_add_nat _ j h1]
        have hnw : ¬Within a.out 8 (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset + j)) := by
          intro hw
          dsimp only [Within, addr] at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          have := hmul_bound; have : builderDepositEpochOffset + 8 ≤ builderMemBytes := by decide
          unfold builderAddr at hw
          rcases hapart_out_part with h | h <;> omega
        rw [hs7_mem, writeSize_q_unchanged e.cpu.mem a.out 0#64 hfit_out _ hnw]
      rw [hread_eq, readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hdep_fit]; rfl
    have hs8_rax : s8.regs.get .rax = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs8_eq, regs_set_same, hdep_read]
    have hs8_other : ∀ g, g ≠ .rax → s8.regs.get g = s6.regs.get g := by
      intro g hg; rw [hs8_eq, regs_set_ne _ _ _ (Ne.symm hg), hs7_regs]
    have hs8_acc : accessOf i7 s7 =
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i7, Ea.addr, Ea.offset, hdep_addr]
    -- Instruction 8: cmpq finalizedCheckpointEpochOffset(%rdi), %rax at 0x25 (len 7)
    have hf8 : e.fetch s8 = some (i8 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 0x25 (i8 a.preset)
        (by rwa [hs8_mem]) hs8_rip rfl (by dsimp [i8]; rw [hsz]; decide)
    have hrdi_s8 : s8.regs.get .rdi = addr a.state := by rw [hs8_other .rdi (by decide), hs6_other .rdi (by decide), hrdi_s1]
    have hfin_fit : Fits (a.state + finalizedCheckpointEpochOffset a.preset) 8 := by
      have := finalized_offset_fits a.preset; unfold Fits at *; omega
    have hfin_addr : s8.regs.get .rdi + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset) =
        addr (a.state + finalizedCheckpointEpochOffset a.preset) := by
      rw [hrdi_s8]; exact addr_add_nat _ _ (by unfold Fits at hfin_fit; omega)
    have hfin_ea : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset) }
        s8 (s8.rip + 7#64) = addr (a.state + finalizedCheckpointEpochOffset a.preset) := by
      simp [Ea.addr, Ea.offset, hfin_addr]
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step (i8 a.preset) s8 := ⟨_, rfl⟩
    have hs9_eq : s9 = { s8 with
        flags := Flags.sub .q (s8.regs.get .rax)
          (s8.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset))) s8.flags,
        rip := s8.rip + 7#64 } := by
      rw [hs9_raw]; dsimp only [i8]
      rw [step_cmp_reg_mem_q s8 .rax _ 7 hs8_live rfl, hfin_ea]
    have hs9_live : s9.ms = none := by rw [hs9_eq]; exact hs8_live
    have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq, hs8_mem]
    have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 0x2c := by rw [hs9_eq]; dsimp only; rw [hs8_rip, BitVec.add_assoc]; congr 1
    have hs9_df : s9.flags.df = e.cpu.flags.df := by rw [hs9_eq]; exact hs8_df
    have hs9_regs : s9.regs = s8.regs := by rw [hs9_eq]
    have hfin_read : s8.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
        BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
      rw [hs8_mem]
      have hread_eq : s7.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
          e.cpu.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset)) := by
        apply readSize_eq_of_agree
        intro j hj
        have h1 : a.state + finalizedCheckpointEpochOffset a.preset + j < 2 ^ 64 := by
          unfold Fits at hfin_fit; omega
        rw [addr_add_nat _ j h1]
        have hnw : ¬Within a.out 8 (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) := by
          intro hw
          dsimp only [Within, addr] at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          have := finalized_offset_fits a.preset
          rcases hapart_out_st with h | h <;> omega
        rw [hs7_mem, writeSize_q_unchanged e.cpu.mem a.out 0#64 hfit_out _ hnw]
      rw [hread_eq, readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfin_fit]; rfl
    have hs9_ae : Cc.eval .ae s9.flags =
        decide (finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs9_eq]; dsimp only
      rw [hs8_rax, hfin_read, cc_ae_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (finalizedCheckpointEpoch_lt m a),
        Nat.mod_eq_of_lt (builderDepositEpoch_lt m a (builderIndexVal m a))]
    have hs9_acc : accessOf (i8 a.preset) s8 =
        [⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i8, Ea.addr, Ea.offset, hfin_addr]
    -- Instruction 9: jae +0x0d at 0x2c (len 2) -> 0x3b if ae else 0x2e
    have hf9 : e.fetch s9 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 0x2c i9
        (by rwa [hs9_mem]) hs9_rip rfl (by dsimp [i9]; rw [hsz]; decide)
    have hcan_i9 : canonical (s9.rip + 2#64 + 0x0d#64) = true := by
      rw [hs9_rip, show e.base + BitVec.ofNat 64 0x2c + 2#64 + 0x0d#64 = e.base + BitVec.ofNat 64 0x3b by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      exact bytesLoaded_canonical_at hload0 0x3b (by omega)
    obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i9 s9 := ⟨_, rfl⟩
    have hs10_eq : s10 = { s9 with
        rip := if Cc.eval .ae s9.flags = true then s9.rip + 2#64 + 0x0d#64 else s9.rip + 2#64 } := by
      rw [hs10_raw]; dsimp only [i9]
      exact step_jcc .ae 0x0d#64 (s := s9) (len := 2) (by simp [Live, hs9_live]) (fun _ => hcan_i9)
    have hs10_live : s10.ms = none := by rw [hs10_eq]; exact hs9_live
    have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq]; exact hs9_mem
    have hs10_df : s10.flags.df = e.cpu.flags.df := by rw [hs10_eq]; exact hs9_df
    have hs10_regs : s10.regs = s8.regs := by rw [hs10_eq]; exact hs9_regs
    have hs10_acc : accessOf i9 s9 = [] := by simp [accessOf, dataAccesses, i9]
    have hrsp_s6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs6_other .rsp (by decide), hrsp_s1]
    by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
    · -- Branch 2: depositEpoch >= finalizedCheckpointEpoch -> xor eax, eax; ret (out = 0)
      have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 0x3b := by
        rw [hs10_eq]; dsimp only
        simp only [hs9_ae, hdep_ge, decide_true, ↓reduceIte, hs9_rip]
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hf14 : e.fetch s10 = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 0x3b i14
          (by rwa [hs10_mem]) hs10_rip rfl (by dsimp [i14]; rw [hsz]; decide)
      obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i14 s10 := ⟨_, rfl⟩
      have h14 : s11.ms = none ∧ s11.mem = s10.mem ∧ s11.rip = s10.rip + 2#64 ∧
          s11.flags.df = s10.flags.df ∧ s11.regs.get .rax = 0#64 ∧
          (∀ g, g ≠ .rax → s11.regs.get g = s10.regs.get g) := by
        rw [hs11_raw]; dsimp only [i14]
        exact step_xor_d_self s10 .rax 2 hs10_live
      have hs11_live : s11.ms = none := h14.1
      have hs11_mem : s11.mem = s7.mem := by rw [h14.2.1, hs10_mem]
      have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 0x3d := by
        rw [h14.2.2.1, hs10_rip, BitVec.add_assoc]; rfl
      have hs11_df : s11.flags.df = e.cpu.flags.df := by rw [h14.2.2.2.1]; exact hs10_df
      have hs11_rax : s11.regs.get .rax = 0#64 := h14.2.2.2.2.1
      have hs11_other : ∀ g, g ≠ .rax → s11.regs.get g = s6.regs.get g := by
        intro g hg; rw [h14.2.2.2.2.2 g hg, hs10_regs, hs8_other g hg]
      have hs11_acc : accessOf i14 s10 = [] := by simp [accessOf, dataAccesses, operandAccess, i14]
      have hf15 : e.fetch s11 = some i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 0x3d i15
          (by rwa [hs11_mem]) hs11_rip rfl (by dsimp [i15]; rw [hsz]; decide)
      have hrsp_s11 : s11.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs11_other .rsp (by decide), hrsp_s6]
      have hrsp_read : s7.mem.readSize .q (e.cpu.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hs7_mem]
        exact readSize_q_writeSize_q_rsp e.cpu.mem e m a a.out 0#64 hfit_out hbound8 hstack_fits
          hadm.stackApart (fun _ hw => hw)
      have hcan_s11 : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
        rw [hs11_mem, hrsp_s11, hrsp_read]; exact hret_can
      obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i15 s11 := ⟨_, rfl⟩
      have hf_eq : f = { s11.setReg .q .rsp (s11.regs.get .rsp + 8) with
          rip := s11.mem.readSize .q (s11.regs.get .rsp) } := by
        rw [hf_raw]; dsimp only [i15]
        exact step_ret_taken (by simp [Live, hs11_live]) (by simpa [Cpu.readMem] using hcan_s11)
      have hf_acc : accessOf i15 s11 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, i15, hrsp_s11]
      let instrs : List Instr :=
        [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8 a.preset, i9, i14, i15]
      let tr : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3),
         (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7),
         (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)]
      have hobs : observe e.cpu instrs =
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i14), (s11, i15)] := by
        simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
          ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw]
      have hr11 : Run e.fetch s11 [(s11.rip, i15)] f := hf_raw ▸ .step hs11_live hf15 (.nil _)
      have hr10 : Run e.fetch s10 [(s10.rip, i14), (s11.rip, i15)] f := .step hs10_live hf14 (hs11_raw ▸ hr11)
      have hr9  : Run e.fetch s9 [(s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f := .step hs9_live hf9 (hs10_raw ▸ hr10)
      have hr8  : Run e.fetch s8 [(s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs8_live hf8 (hs9_raw ▸ hr9)
      have hr7  : Run e.fetch s7 [(s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs7_live hf7 (hs8_raw ▸ hr8)
      have hr6  : Run e.fetch s6 [(s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs6_live hf6 (hs7_raw ▸ hr7)
      have hr5  : Run e.fetch s5 [(s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs5_live hf5 (hs6_raw ▸ hr6)
      have hr4  : Run e.fetch s4 [(s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs4_live hf4 (hs5_raw ▸ hr5)
      have hr3  : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs3_live hf3 (hs4_raw ▸ hr4)
      have hr2  : Run e.fetch s2 [(s2.rip, i2), (s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs2_live hf2 (hs3_raw ▸ hr3)
      have hr1  : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i14), (s11.rip, i15)] f :=
        .step hs1_live hf1 (hs2_raw ▸ hr2)
      have hrun : Run e.fetch e.cpu tr f := by
        exact .step hlive0 hf0 (hs1_raw ▸ hr1)
      have hcl : closes 0 tr = true := by
        simp [tr, closes, isReturn, isCall, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i14, i15]
      have hmap_snd : tr.map Prod.snd = instrs := rfl
      have hobs_full : observe e.cpu (tr.map Prod.snd) =
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i14), (s11, i15)] := by
        rw [hmap_snd, hobs]
      have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
          runAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hs1_acc, hs2_acc, hs3_acc, hs4_acc, hs5_acc, hs6_acc, hs7_acc, hs8_acc,
          hs9_acc, hs10_acc, hs11_acc, hf_acc, runAccesses, hge, hdep_ge, ↓reduceIte]
        rfl
      have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hf_eq]; simp only [hs11_mem, hrsp_s11, hrsp_read]
      have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
        rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s11]; exact regs_set_same _ _ _
      have hf_rax : f.regs.get .rax = 0#64 := by
        rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]; rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs11_rax]
      have hf_mem : f.mem = e.cpu.mem.writeSize .q (addr a.out) 0#64 := by
        rw [hf_eq]; dsimp only [Cpu.setReg]; rw [hs11_mem, hs7_mem]
      have hst : (project e f tr).status = Status.OK := by
        rw [project_status, hf_rax]; rfl
      have haft : (project e f tr).after = (e.cpu.mem.writeSize .q (addr a.out) 0#64).read := by
        rw [project_after, hf_mem]
      have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
        rw [hst, haft, spec_result_eq_ok hlt]
        have hnot_lt : ¬(builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
            builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch) := by omega
        simp only [hnot_lt, ↓reduceIte]
        refine ⟨trivial, by decide, ?_⟩
        exact (readLE_write8 e.cpu.mem a.out 0#64 hfit_out).trans (by decide)
      have hguar_writes : ∀ p ∈ (project e f tr).writes,
          spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [project_writes] at hp
        simp only [dataBytes, hacc_all, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, _⟩
        simp only [runAccesses, hge, hdep_ge, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
        rcases hacc_mem with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hw⟩
        · simp at hw
        · simp at hw
        · simp at hw
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
        · simp at hw
        · simp at hw
        · simp at hw
      have hguar_reads : ∀ p ∈ (project e f tr).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [project_reads] at hp
        simp only [dataBytes, hacc_all, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, hpred⟩
        simp only [runAccesses, hge, hdep_ge, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
        rcases hacc_mem with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hr⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
        · simp at hr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field_add m a hfit_part hlt (by decide) j hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (finalized_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exfalso
          have hstk := stack_slot_of_add hbound8 hstack_fits hj
          simp [hstk] at hpred
      have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
          (project e f tr).after p = m p := by
        intro p hnw _ _
        rw [project_after, hf_mem]
        rw [writeSize_q_unchanged e.cpu.mem a.out 0#64 hfit_out p hnw]
        exact hmem0 p
      have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
          (project e f tr).after p = m p := by
        intro hne; rw [project_status, hf_rax] at hne; exact absurd rfl hne
      have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun _ => rfl
      have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
        intro c hc
        rw [project_calls, hobs_full] at hc
        rw [calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
        simp at hc
      have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
        rw [project_stack, hobs_full]
        have hsu := stackUse_eq_of_const e
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i14), (s11, i15)] 8 (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp_eq _ rfl
          · exact hrsp_eq _ hrsp_s1
          · exact hrsp_eq _ (by rw [hs2_regs]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs3_regs]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs4_other .rsp (by decide)]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs5_other .rsp (by decide)]; exact hrsp_s1)
          · exact hrsp_eq _ hrsp_s6
          · exact hrsp_eq _ (by rw [hs7_regs]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs9_regs, hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs10_regs, hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ hrsp_s11) (by simp)
        rw [hsu]; simp [spec, IsActiveBuilder.spec]
      have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
        rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
      have hguar_effects : spec.effects m a (project e f tr).status (project e f tr).effects := rfl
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
          effects := hguar_effects }
      have hret : Returned e f := by
        refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
        · intro r hr
          have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
          have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
          have hnr9 : r ≠ .r9 := calleeSaved_ne_r9 hr
          have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
          rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
          rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs11_other r hnrax, hs6_other r hnr9, hs1_other r hnrsi]
        · rw [hf_eq]; exact hs11_df.trans hadm.direction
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
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
        rw [project_steps]; dsimp only [tr, runInstrs]; simp only [hge, hdep_ge, ↓reduceIte, List.length_cons, List.length_nil]
      exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩
    · -- Branch 3: depositEpoch < finalizedCheckpointEpoch -> check withdrawable_epoch == -1
      have hdep_lt : builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a :=
        Nat.lt_of_not_le hdep_ge
      have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 0x2e := by
        rw [hs10_eq]; dsimp only
        simp only [hs9_ae, hdep_ge, decide_false, Bool.false_eq_true, ↓reduceIte, hs9_rip]
        rw [BitVec.add_assoc]; rfl
      -- Instruction 10: xor eax, eax at 0x2e (len 2)
      have hf10 : e.fetch s10 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 0x2e i10
          (by rwa [hs10_mem]) hs10_rip rfl (by dsimp [i10]; rw [hsz]; decide)
      obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i10 s10 := ⟨_, rfl⟩
      have hi10_step : s11.ms = none ∧ s11.mem = s10.mem ∧ s11.rip = s10.rip + 2#64 ∧
          s11.flags.df = s10.flags.df ∧ s11.regs.get .rax = 0#64 ∧
          (∀ g, g ≠ .rax → s11.regs.get g = s10.regs.get g) := by
        rw [hs11_raw]; dsimp only [i10]
        exact step_xor_d_self s10 .rax 2 hs10_live
      have hs11_live : s11.ms = none := hi10_step.1
      have hs11_mem : s11.mem = s7.mem := by rw [hi10_step.2.1, hs10_mem]
      have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 0x30 := by
        rw [hi10_step.2.2.1, hs10_rip, BitVec.add_assoc]; rfl
      have hs11_df : s11.flags.df = e.cpu.flags.df := by rw [hi10_step.2.2.2.1]; exact hs10_df
      have hs11_rax : s11.regs.get .rax = 0#64 := hi10_step.2.2.2.2.1
      have hs11_other : ∀ g, g ≠ .rax → s11.regs.get g = s6.regs.get g := by
        intro g hg; rw [hi10_step.2.2.2.2.2 g hg, hs10_regs, hs8_other g hg]
      have hs11_acc : accessOf i10 s10 = [] := by simp [accessOf, dataAccesses, operandAccess, i10]
      -- Instruction 11: cmpq $-1, 0x58(%r9) at 0x30 (len 5)
      have hf11 : e.fetch s11 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 0x30 i11
          (by rwa [hs11_mem]) hs11_rip rfl (by dsimp [i11]; rw [hsz]; decide)
      have hr9_s11 : s11.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
        rw [hs11_other .r9 (by decide), hs6_r9]
      have hwe_fit : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        unfold builderAddr Fits at *; omega
      have hwe_addr : s11.regs.get .r9 + BitVec.ofNat 64 builderWithdrawableEpochOffset =
          addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        rw [hr9_s11]; exact addr_add_nat _ _ (by unfold Fits at hwe_fit; omega)
      have hwe_ea : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }
          s11 (s11.rip + 5#64) = addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        simp [Ea.addr, Ea.offset, hwe_addr]
      obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i11 s11 := ⟨_, rfl⟩
      have hs12_eq : s12 = { s11 with
          flags := Flags.sub .q (s11.mem.readSize .q
            (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)))
            0xffffffffffffffff#64 s11.flags,
          rip := s11.rip + 5#64 } := by
        rw [hs12_raw]; dsimp only [i11]
        rw [step_cmp_mem_imm_q s11
          { base := some .r9, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }
          0xffffffffffffffff#64 5 hs11_live rfl, hwe_ea]
      have hs12_live : s12.ms = none := by rw [hs12_eq]; exact hs11_live
      have hs12_mem : s12.mem = s7.mem := by rw [hs12_eq, hs11_mem]
      have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x35 := by rw [hs12_eq]; dsimp only; rw [hs11_rip, BitVec.add_assoc]; rfl
      have hs12_df : s12.flags.df = e.cpu.flags.df := by rw [hs12_eq]; exact hs11_df
      have hs12_regs : s12.regs = s11.regs := by rw [hs12_eq]
      have hwe_read : s11.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) =
          BitVec.ofNat 64 (builderWithdrawableEpoch m a (builderIndexVal m a)) := by
        rw [hs11_mem]
        have hread_eq : s7.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) =
            e.cpu.mem.readSize .q (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) := by
          apply readSize_eq_of_agree
          intro j hj
          have h1 : builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset + j < 2 ^ 64 := by
            unfold Fits at hwe_fit; omega
          rw [addr_add_nat _ j h1]
          have hnw : ¬Within a.out 8 (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset + j)) := by
            intro hw
            dsimp only [Within, addr] at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
            unfold builderAddr at hw
            rcases hapart_out_part with h | h <;> omega
          rw [hs7_mem, writeSize_q_unchanged e.cpu.mem a.out 0#64 hfit_out _ hnw]
        rw [hread_eq, readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hwe_fit]; rfl
      have hs12_e : Cc.eval .e s12.flags =
          decide (builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch) := by
        rw [hs12_eq]; dsimp only
        rw [hwe_read, cc_e_of_sub_q]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro heq
          have ht := congrArg BitVec.toNat heq
          dsimp only [builderWithdrawableEpoch] at ht ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mem.u64At_lt m _)] at ht
          rw [ht]; decide
        · intro heq
          apply BitVec.eq_of_toNat_eq
          dsimp only [builderWithdrawableEpoch] at heq ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mem.u64At_lt m _), heq]
          decide
      have hs12_acc : accessOf i11 s11 =
          [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, i11, Ea.addr, Ea.offset, hwe_addr]
      -- Instruction 12: sete %al at 0x35 (len 3)
      have hf12 : e.fetch s12 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s12 0x35 i12
          (by rwa [hs12_mem]) hs12_rip rfl (by dsimp [i12]; rw [hsz]; decide)
      obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i12 s12 := ⟨_, rfl⟩
      have hi12_step : s13.ms = none ∧ s13.mem = s12.mem ∧ s13.rip = s12.rip + 3#64 ∧
          s13.flags = s12.flags ∧
          s13.regs.get .rax = Value.writeView .b (s12.regs.get .rax)
            (if Cc.eval .e s12.flags then 1#64 else 0#64) ∧
          (∀ g, g ≠ .rax → s13.regs.get g = s12.regs.get g) := by
        rw [hs13_raw]; dsimp only [i12]
        exact step_setcc_e_reg s12 .rax 3 hs12_live
      have hs13_live : s13.ms = none := hi12_step.1
      have hs13_mem : s13.mem = s7.mem := by rw [hi12_step.2.1, hs12_mem]
      have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 0x38 := by
        rw [hi12_step.2.2.1, hs12_rip, BitVec.add_assoc]; rfl
      have hs13_df : s13.flags.df = e.cpu.flags.df := by rw [hi12_step.2.2.2.1]; exact hs12_df
      let outVal : Val :=
        if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64
      have hs13_rax : s13.regs.get .rax = outVal := by
        rw [hi12_step.2.2.2.2.1, writeView_b_zero_reg _ _ (by rw [hs12_regs, hs11_rax]), hs12_e]
        simp [outVal]
      have hs13_other : ∀ g, g ≠ .rax → s13.regs.get g = s6.regs.get g := by
        intro g hg; rw [hi12_step.2.2.2.2.2 g hg, hs12_regs, hs11_other g hg]
      have hs13_acc : accessOf i12 s12 = [] := by simp [accessOf, dataAccesses, operandAccess, i12]
      -- Instruction 13: movq %rax, (%rdx) at 0x38 (len 3)
      have hf13 : e.fetch s13 = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s13 0x38 i13
          (by rwa [hs13_mem]) hs13_rip rfl (by dsimp [i13]; rw [hsz]; decide)
      have hrdx_s13 : s13.regs.get .rdx = addr a.out := by
        rw [hs13_other .rdx (by decide), hrdx_s6]
      have hout13_ea : Ea.addr { base := some .rdx } s13 (s13.rip + 3#64) = addr a.out := by
        simp [Ea.addr, Ea.offset, hrdx_s13]
      obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i13 s13 := ⟨_, rfl⟩
      have hs14_eq : s14 = { s13 with
          mem := s13.mem.writeSize .q (addr a.out) outVal,
          rip := s13.rip + 3#64 } := by
        rw [hs14_raw]; dsimp only [i13]
        rw [step_mov_mem_reg_q s13 { base := some .rdx } .rax 3 hs13_live rfl, hout13_ea, hs13_rax]
      have hs14_live : s14.ms = none := by rw [hs14_eq]; exact hs13_live
      have hs14_rip : s14.rip = e.base + BitVec.ofNat 64 0x3b := by rw [hs14_eq]; dsimp only; rw [hs13_rip, BitVec.add_assoc]; rfl
      have hs14_df : s14.flags.df = e.cpu.flags.df := by rw [hs14_eq]; exact hs13_df
      have hs14_regs : s14.regs = s13.regs := by rw [hs14_eq]
      have hs14_mem : s14.mem = s7.mem.writeSize .q (addr a.out) outVal := by
        rw [hs14_eq, hs13_mem]
      have hload14 : bytesLoaded (presetBytes a.preset) e.base s14.mem := by
        rw [hs14_mem]
        exact bytesLoaded_of_writeSize_q hload7 hfit_out fun p hp hc =>
          hadm.dataApart p hp (by change (p - e.base).toNat < e.textSize; rw [hts]; simpa [hsz] using hc)
      have hs14_acc : accessOf i13 s13 = [⟨true, addr a.out, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, i13, Ea.addr, Ea.offset, hrdx_s13]
      -- Instruction 14: xor eax, eax at 0x3b (len 2)
      have hf14 : e.fetch s14 = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s14 0x3b i14
          hload14 hs14_rip rfl (by dsimp [i14]; rw [hsz]; decide)
      obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step i14 s14 := ⟨_, rfl⟩
      have hi14_step : s15.ms = none ∧ s15.mem = s14.mem ∧ s15.rip = s14.rip + 2#64 ∧
          s15.flags.df = s14.flags.df ∧ s15.regs.get .rax = 0#64 ∧
          (∀ g, g ≠ .rax → s15.regs.get g = s14.regs.get g) := by
        rw [hs15_raw]; dsimp only [i14]
        exact step_xor_d_self s14 .rax 2 hs14_live
      have hs15_live : s15.ms = none := hi14_step.1
      have hs15_mem : s15.mem = s14.mem := hi14_step.2.1
      have hs15_rip : s15.rip = e.base + BitVec.ofNat 64 0x3d := by
        rw [hi14_step.2.2.1, hs14_rip, BitVec.add_assoc]; rfl
      have hs15_df : s15.flags.df = e.cpu.flags.df := by rw [hi14_step.2.2.2.1]; exact hs14_df
      have hs15_rax : s15.regs.get .rax = 0#64 := hi14_step.2.2.2.2.1
      have hs15_other : ∀ g, g ≠ .rax → s15.regs.get g = s6.regs.get g := by
        intro g hg; rw [hi14_step.2.2.2.2.2 g hg, hs14_regs, hs13_other g hg]
      have hs15_acc : accessOf i14 s14 = [] := by simp [accessOf, dataAccesses, operandAccess, i14]
      -- Instruction 15: ret at 0x3d (len 1)
      have hf15 : e.fetch s15 = some i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s15 0x3d i15
          (by rwa [hs15_mem]) hs15_rip rfl (by dsimp [i15]; rw [hsz]; decide)
      have hrsp_s15 : s15.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs15_other .rsp (by decide), hrsp_s6]
      have hrsp_read : s14.mem.readSize .q (e.cpu.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hs14_mem, hs7_mem]
        have hr1 : ((e.cpu.mem.writeSize .q (addr a.out) 0#64).writeSize .q (addr a.out) outVal).readSize
            .q (e.cpu.regs.get .rsp) =
            (e.cpu.mem.writeSize .q (addr a.out) 0#64).readSize .q (e.cpu.regs.get .rsp) :=
          readSize_q_writeSize_q_rsp _ e m a a.out outVal hfit_out hbound8 hstack_fits
            hadm.stackApart (fun _ hw => hw)
        have hr0 : (e.cpu.mem.writeSize .q (addr a.out) 0#64).readSize .q (e.cpu.regs.get .rsp) =
            e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) :=
          readSize_q_writeSize_q_rsp _ e m a a.out 0#64 hfit_out hbound8 hstack_fits
            hadm.stackApart (fun _ hw => hw)
        exact hr1.trans hr0
      have hcan_s15 : canonical (s15.mem.readSize .q (s15.regs.get .rsp)) = true := by
        rw [hs15_mem, hrsp_s15, hrsp_read]; exact hret_can
      obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i15 s15 := ⟨_, rfl⟩
      have hf_eq : f = { s15.setReg .q .rsp (s15.regs.get .rsp + 8) with
          rip := s15.mem.readSize .q (s15.regs.get .rsp) } := by
        rw [hf_raw]; dsimp only [i15]
        exact step_ret_taken (by simp [Live, hs15_live]) (by simpa [Cpu.readMem] using hcan_s15)
      have hf_acc : accessOf i15 s15 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, i15, hrsp_s15]
      let instrs : List Instr :=
        [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8 a.preset, i9, i10, i11, i12, i13, i14, i15]
      let tr : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3),
         (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7),
         (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11),
         (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)]
      have hobs : observe e.cpu instrs =
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11),
           (s12, i12), (s13, i13), (s14, i14), (s15, i15)] := by
        simp only [instrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
          ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw,
          ← hs11_raw, ← hs12_raw, ← hs13_raw, ← hs14_raw, ← hs15_raw]
      have hr15 : Run e.fetch s15 [(s15.rip, i15)] f := hf_raw ▸ .step hs15_live hf15 (.nil _)
      have hr14 : Run e.fetch s14 [(s14.rip, i14), (s15.rip, i15)] f := .step hs14_live hf14 (hs15_raw ▸ hr15)
      have hr13 : Run e.fetch s13 [(s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f := .step hs13_live hf13 (hs14_raw ▸ hr14)
      have hr12 : Run e.fetch s12 [(s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f := .step hs12_live hf12 (hs13_raw ▸ hr13)
      have hr11 : Run e.fetch s11 [(s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs11_live hf11 (hs12_raw ▸ hr12)
      have hr10 : Run e.fetch s10 [(s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs10_live hf10 (hs11_raw ▸ hr11)
      have hr9  : Run e.fetch s9 [(s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs9_live hf9 (hs10_raw ▸ hr10)
      have hr8  : Run e.fetch s8 [(s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs8_live hf8 (hs9_raw ▸ hr9)
      have hr7  : Run e.fetch s7 [(s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs7_live hf7 (hs8_raw ▸ hr8)
      have hr6  : Run e.fetch s6 [(s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs6_live hf6 (hs7_raw ▸ hr7)
      have hr5  : Run e.fetch s5 [(s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs5_live hf5 (hs6_raw ▸ hr6)
      have hr4  : Run e.fetch s4 [(s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs4_live hf4 (hs5_raw ▸ hr5)
      have hr3  : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs3_live hf3 (hs4_raw ▸ hr4)
      have hr2  : Run e.fetch s2 [(s2.rip, i2), (s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs2_live hf2 (hs3_raw ▸ hr3)
      have hr1  : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3), (s4.rip, i4 a.preset), (s5.rip, i5), (s6.rip, i6), (s7.rip, i7), (s8.rip, i8 a.preset), (s9.rip, i9), (s10.rip, i10), (s11.rip, i11), (s12.rip, i12), (s13.rip, i13), (s14.rip, i14), (s15.rip, i15)] f :=
        .step hs1_live hf1 (hs2_raw ▸ hr2)
      have hrun : Run e.fetch e.cpu tr f := by
        exact .step hlive0 hf0 (hs1_raw ▸ hr1)
      have hcl : closes 0 tr = true := by
        simp [tr, closes, isReturn, isCall, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15]
      have hmap_snd : tr.map Prod.snd = instrs := rfl
      have hobs_full : observe e.cpu (tr.map Prod.snd) =
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11),
           (s12, i12), (s13, i13), (s14, i14), (s15, i15)] := by
        rw [hmap_snd, hobs]
      have hacc_all : accessList (observe e.cpu (tr.map Prod.snd)) =
          runAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hs1_acc, hs2_acc, hs3_acc, hs4_acc, hs5_acc, hs6_acc, hs7_acc, hs8_acc,
          hs9_acc, hs10_acc, hs11_acc, hs12_acc, hs13_acc, hs14_acc, hs15_acc, hf_acc,
          runAccesses, hge, hdep_ge, ↓reduceIte]
        rfl
      have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hf_eq]; simp only [hs15_mem, hrsp_s15, hrsp_read]
      have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
        rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hrsp_s15]; exact regs_set_same _ _ _
      have hf_rax : f.regs.get .rax = 0#64 := by
        rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]; rw [regs_set_ne _ _ _ (by decide : GPR.rsp ≠ .rax), hs15_rax]
      have hf_mem : f.mem = (e.cpu.mem.writeSize .q (addr a.out) 0#64).writeSize .q (addr a.out) outVal := by
        rw [hf_eq]; dsimp only [Cpu.setReg]; rw [hs15_mem, hs14_mem, hs7_mem]
      have hst : (project e f tr).status = Status.OK := by
        rw [project_status, hf_rax]; rfl
      have haft : (project e f tr).after =
          ((e.cpu.mem.writeSize .q (addr a.out) 0#64).writeSize .q (addr a.out) outVal).read := by
        rw [project_after, hf_mem]
      have hguar_result : spec.result m a (project e f tr).status (project e f tr).after := by
        rw [hst, haft, spec_result_eq_ok hlt]
        refine ⟨rfl, ?_, ?_⟩
        · by_cases hwe : builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch <;>
            simp [hdep_lt, hwe]
        · change readLE ((e.cpu.mem.writeSize .q (addr a.out) 0#64).writeN (addr a.out) outVal 8).read a.out 8 = _
          rw [readLE_write8 _ a.out outVal hfit_out]
          by_cases hwe : builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch <;>
            simp [outVal, hdep_lt, hwe]
      have hguar_writes : ∀ p ∈ (project e f tr).writes,
          spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [project_writes] at hp
        simp only [dataBytes, hacc_all, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, _⟩
        simp only [runAccesses, hge, hdep_ge, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
        rcases hacc_mem with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hw⟩
        · simp at hw
        · simp at hw
        · simp at hw
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
        · simp at hw
        · simp at hw
        · simp at hw
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_of_add hfit_out hj)
        · simp at hw
      have hguar_reads : ∀ p ∈ (project e f tr).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [project_reads] at hp
        simp only [dataBytes, hacc_all, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, hpred⟩
        simp only [runAccesses, hge, hdep_ge, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
        rcases hacc_mem with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hr⟩
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
        · simp at hr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field_add m a hfit_part hlt (by decide) j hj)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_state_field_add a hfit_st (finalized_offset_fits a.preset) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inr (Or.inl (within_builder_field_add m a hfit_part hlt (by decide) j hj)))
        · simp at hr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exfalso
          have hstk := stack_slot_of_add hbound8 hstack_fits hj
          simp [hstk] at hpred
      have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
          (project e f tr).after p = m p := by
        intro p hnw _ _
        rw [project_after, hf_mem]
        rw [writeSize_q_unchanged _ a.out outVal hfit_out p hnw,
          writeSize_q_unchanged e.cpu.mem a.out 0#64 hfit_out p hnw]
        exact hmem0 p
      have hguar_rollback : (project e f tr).status ≠ 0 → ∀ p, spec.state m a p →
          (project e f tr).after p = m p := by
        intro hne; rw [project_status, hf_rax] at hne; exact absurd rfl hne
      have hguar_noFailed : (project e f tr).status ≠ 0 → (project e f tr).effects = [] := fun _ => rfl
      have hguar_calls : ∀ c ∈ (project e f tr).calls, c ∈ spec.callees := by
        intro c hc
        rw [project_calls, hobs_full] at hc
        rw [calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)] at hc
        simp at hc
      have hguar_stack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
        rw [project_stack, hobs_full]
        have hsu := stackUse_eq_of_const e
          [(e.cpu, i0), (s1, i1 a.preset), (s2, i2), (s3, i3),
           (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7),
           (s8, i8 a.preset), (s9, i9), (s10, i10), (s11, i11),
           (s12, i12), (s13, i13), (s14, i14), (s15, i15)] 8 (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp_eq _ rfl
          · exact hrsp_eq _ hrsp_s1
          · exact hrsp_eq _ (by rw [hs2_regs]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs3_regs]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs4_other .rsp (by decide)]; exact hrsp_s1)
          · exact hrsp_eq _ (by rw [hs5_other .rsp (by decide)]; exact hrsp_s1)
          · exact hrsp_eq _ hrsp_s6
          · exact hrsp_eq _ (by rw [hs7_regs]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs9_regs, hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs10_regs, hs8_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs11_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs12_regs, hs11_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs13_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ (by rw [hs14_regs, hs13_other .rsp (by decide)]; exact hrsp_s6)
          · exact hrsp_eq _ hrsp_s15) (by simp)
        rw [hsu]; simp [spec, IsActiveBuilder.spec]
      have hguar_steps : (project e f tr).steps ≤ stepBound m a := by
        rw [project_steps]; dsimp only [tr, stepBound]; simp only [List.length_cons, List.length_nil]; decide
      have hguar_effects : spec.effects m a (project e f tr).status (project e f tr).effects := rfl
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
          effects := hguar_effects }
      have hret : Returned e f := by
        refine ⟨hf_rip, hf_rsp, ?_, ?_⟩
        · intro r hr
          have hnrsp : r ≠ .rsp := calleeSaved_ne_rsp hr
          have hnrax : r ≠ .rax := calleeSaved_ne_rax hr
          have hnr9 : r ≠ .r9 := calleeSaved_ne_r9 hr
          have hnrsi : r ≠ .rsi := calleeSaved_ne_rsi hr
          rw [hf_eq]; simp only [Cpu.setReg, Value.writeView_q, Bool.false_eq_true, ↓reduceIte]
          rw [regs_set_ne _ _ _ (Ne.symm hnrsp), hs15_other r hnrax, hs6_other r hnr9, hs1_other r hnrsi]
        · rw [hf_eq]; exact hs15_df.trans hadm.direction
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
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hproj_steps : (project e f tr).steps = (runInstrs m a).length := by
        rw [project_steps]; dsimp only [tr, runInstrs]; simp only [hge, hdep_ge, ↓reduceIte, List.length_cons, List.length_nil]
      exact ⟨f, tr, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f1', tr1', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f2', tr2', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr2 hc2
  have hfit_st := hent1.2.1
  have hfit_part := hent1.2.2.2.2.1
  have hfit_idx := hent1.2.2.2.2.2.2.1
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inr (within_of_add hfit_idx hj))) (fun h => h)
  have hbc_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
      (fun h => h)
  have hbo_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
      (fun h => h)
  have hfin_eq : finalizedCheckpointEpoch m₁ a = finalizedCheckpointEpoch m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (finalized_offset_fits a.preset) j hj))
      (fun h => h)
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  have hacc_eq : runAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      runAccesses m₂ a (e₂.cpu.regs.get .rsp) ∧
      (runInstrs m₁ a).length = (runInstrs m₂ a).length := by
    unfold runAccesses runInstrs
    rw [← hidx_eq, ← hbc_eq]
    by_cases hge : buildersCount m₁ a ≤ builderIndexVal m₁ a
    · simp [hge, hrsp]
    · have hlt : builderIndexVal m₁ a < buildersCount m₁ a := Nat.lt_of_not_le hge
      have hba : builderAddr m₂ a (builderIndexVal m₁ a) = builderAddr m₁ a (builderIndexVal m₁ a) := by
        simp [builderAddr, hbo_eq]
      have hdep_eq : builderDepositEpoch m₁ a (builderIndexVal m₁ a) =
          builderDepositEpoch m₂ a (builderIndexVal m₁ a) := by
        unfold builderDepositEpoch
        rw [hba]
        apply u64At_eq_of_agree
        intro j hj
        exact hnonsec _ (Or.inr (Or.inl (within_builder_field_add m₁ a hfit_part hlt (by decide) j hj)))
          (fun h => h)
      simp [hge, hba, hdep_eq, hfin_eq, hrsp]
  have hpred_eq : ∀ p,
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hrsp, hbd]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hbase, hts]
    have hs_dec : decide (stack e₁ p) = decide (stack e₂ p) := by
      by_cases h : stack e₁ p
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hc_dec : decide (code e₁ p) = decide (code e₂ p) := by
      by_cases h : code e₁ p
      · simp [h, hcd.mp h]
      · simp [h, mt hcd.mpr h]
    rw [hs_dec, hc_dec]
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, hstp1, hstp2, hacc_eq.1, hacc_eq.2]
  refine ⟨List.filter_congr fun p _ => hpred_eq p, List.filter_congr fun p _ => hpred_eq p,
    rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x300000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem : Mem := mem0.writeSize .q (addr (a.state + buildersOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.builderIndex)).set .rdx (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let m : Lantern.Reference.Memory := fun p => mem.read p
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
  have hload0 : bytesLoaded bytes1 base mem0 :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hload : bytesLoaded bytes1 base mem := by
    refine bytesLoaded_of_writeSize_q hload0 (by unfold Fits a buildersOffset; decide) ?_
    intro p hp
    unfold Within a buildersOffset at hp
    have hbase : base.toNat = 0x10000 := by decide
    have hsz : bytes1.size = 68 := by decide
    bv_omega
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpart_off : buildersPartOffset m a = beaconStateMinBytes .minimal := by
    have hfit : Fits (a.state + buildersOffset .minimal) 8 := by
      unfold Fits a buildersOffset; decide
    have hval := readLE_write8 mem0 (a.state + buildersOffset .minimal)
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) hfit
    change readLE (fun p => (mem0.writeN (addr (a.state + buildersOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) 8).read p)
      (a.state + buildersOffset .minimal) 8 = beaconStateMinBytes .minimal
    rw [hval]
    decide
  have hpart_cnt : buildersCount m a = 0 := by
    change u64At m (a.state + buildersCountOffset .minimal) = 0
    have hnw : ∀ j < 8, ¬Within (a.state + buildersOffset .minimal) 8
        (addr (a.state + buildersCountOffset .minimal + j)) := by
      intro j hj
      have haddr : (addr (a.state + buildersCountOffset .minimal + j)).toNat = 0x102980 + j := by
        dsimp only [a, addr, buildersCountOffset, buildersOffset]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold Within
      rw [haddr]
      dsimp only [a, buildersOffset]
      omega
    have h0 : ∀ j < 8, mem.read (addr (a.state + buildersCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      dsimp only [mem]
      rw [writeSize_q_unchanged mem0 _ _ (by unfold Fits a buildersOffset; decide) _ (hnw j hj)]
      dsimp only [mem0, mkCodeMem, Mem.read]
      have hfind : List.find? (fun p => p.fst == addr (a.state + buildersCountOffset .minimal + j))
          (List.map (fun i => (base + BitVec.ofNat 64 i.val, bytes1[i.val].toBitVec))
            (List.finRange bytes1.size)) = none := by
        rw [List.find?_eq_none]
        intro ⟨p, _⟩ hp
        simp only [List.mem_map, List.mem_finRange] at hp
        rcases hp with ⟨k, _, hk⟩
        have ha : p = base + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
        rw [ha]; simp only [beq_iff_eq]; intro heq
        have h1 := congrArg BitVec.toNat heq
        have hsz : bytes1.size = 68 := by decide
        have hklt : k.val < 68 := by simpa [hsz] using k.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base, a, buildersCountOffset, buildersOffset] at h1
        omega
      simp [hfind]
    have hz : readLE m (a.state + buildersCountOffset .minimal) 8 = 0 := by
      have : ∀ w ≤ 8, ∀ off, (∀ j < w, m (addr (a.state + buildersCountOffset .minimal + off + j)) = 0#8) →
          readLE m (a.state + buildersCountOffset .minimal + off) w = 0 := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro hw off hsub
          have hb0 := hsub 0 (by omega)
          simp only [Nat.add_zero] at hb0
          have hb : (byteAt m (a.state + buildersCountOffset .minimal + off)).toNat = 0 := by
            simp [byteAt, hb0]
          have hrest := ih (by omega) (off + 1) (fun j hj => by
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
          have hrest' : readLE m (a.state + buildersCountOffset .minimal + off + 1) w = 0 := by
            simpa [Nat.add_assoc] using hrest
          simp [readLE, hb, hrest']
      exact this 8 (Nat.le_refl 8) 0 (fun j hj => by simpa using h0 j hj)
    exact hz
  refine ⟨e, m, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes buildersCountOffset buildersOffset; decide,
      ?_, ?_, ?_, by decide, by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide), ?_,
      Or.inr (by unfold a; decide)⟩
    · rw [hpart_off]; decide
    · rw [hpart_off]; decide
    · rw [hpart_off, hpart_cnt]; unfold Fits a beaconStateMinBytes buildersCountOffset buildersOffset; decide
    · rw [hpart_off, hpart_cnt]; exact Or.inr (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide)
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr1 : mem.readSize .q rsp = mem0.readSize .q rsp := by
            apply readSize_eq_of_agree
            intro j hj
            dsimp only [mem]
            exact writeSize_q_unchanged mem0 _ _ (by unfold Fits a buildersOffset; decide) _ (by
              unfold Within a buildersOffset rsp; bv_omega)
          have hr0 : mem0.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr1, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 68
            bv_omega
          · dsimp only [spec, IsActiveBuilder.spec, readable]
            rw [hpart_off, hpart_cnt]
            unfold Within a beaconStateMinBytes buildersCountOffset buildersOffset
            bv_omega
          · dsimp only [spec, IsActiveBuilder.spec, writable]
            unfold Within a; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 68
          unfold Within a at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.Proofs.X86_64.lantern_is_active_builder

namespace Lantern.X86_64.lantern_is_active_builder

abbrev machine := Lantern.Proofs.X86_64.lantern_is_active_builder.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_active_builder.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_is_active_builder.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_is_active_builder.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_is_active_builder.nonVacuity

end Lantern.X86_64.lantern_is_active_builder
