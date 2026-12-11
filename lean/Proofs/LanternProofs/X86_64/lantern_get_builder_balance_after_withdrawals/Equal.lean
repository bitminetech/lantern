import LanternReference.GetBuilderBalanceAfterWithdrawals
import LanternModels.X86_64.lantern_get_builder_balance_after_withdrawalsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_builder_balance_after_withdrawals` (`fork` object, 97 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_builder_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBuilderBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.spec
abbrev argsList := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  19 + 9 * withdrawalsCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 97 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i2 : Instr := ⟨.jcc .ae 0x4f#64, 2⟩
private def i3 : Instr := ⟨.imulr .q .r10 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes)), 4⟩
private def i4 (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .r10) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private def i5 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i6 : Instr := ⟨.bit .bts .q (.reg .rsi) (.imm 40#64), 5⟩
private def i7 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0x10#64 }), 4⟩
private def i8 : Instr := ⟨.lea .q .r9 { base := some .rdx, disp := 0x18#64 }, 4⟩
private def i9 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i10 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def i11 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private def i12 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r9, disp := 0x8#64 }), 4⟩
private def i13 : Instr := ⟨.jcc .ne 0x6#64, 2⟩
private def i14 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r9, disp := 0x28#64 }), 4⟩
private def i15 : Instr := ⟨.jcc .b 0x1b#64, 2⟩
private def i16 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 0x30#64), 4⟩
private def i17 : Instr := ⟨.un .dec .q (.reg .r8), 3⟩
private def i18 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private def i19 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .r10, disp := 0x48#64 }), 4⟩
private def i20 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩
private def i21 : Instr := ⟨.jcc .ae 0x3#64, 2⟩
private def i22 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i23 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
private def i24 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def iRet : Instr := ⟨.ret, 1⟩
private def i26 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i28 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1f#64), 5⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x03 => some (i1 p)
  | 0x0a => some i2
  | 0x0c => some i3
  | 0x10 => some (i4 p)
  | 0x17 => some i5
  | 0x1a => some i6
  | 0x1f => some i7
  | 0x23 => some i8
  | 0x27 => some i9
  | 0x29 => some i10
  | 0x2c => some i11
  | 0x2e => some i12
  | 0x32 => some i13
  | 0x34 => some i14
  | 0x38 => some i15
  | 0x3a => some i16
  | 0x3e => some i17
  | 0x41 => some i18
  | 0x43 => some i19
  | 0x47 => some i20
  | 0x4a => some i21
  | 0x4c => some i22
  | 0x4f => some i23
  | 0x52 => some i24
  | 0x54 => some iRet
  | 0x55 => some i26
  | 0x5a => some iRet
  | 0x5b => some i28
  | 0x60 => some iRet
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

/-! ### Address, Footprint & Arithmetic Helpers -/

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

private theorem within_builder_idx_add (a : Args) (hfit : Fits a.builderIndex 8)
    (j : Nat) (hj : j < 8) :
    Within a.builderIndex 8 (addr a.builderIndex + BitVec.ofNat 64 j) := by
  have h1 : a.builderIndex + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat a.builderIndex j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem within_withdrawals_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {off : Nat} (hoff : off + 8 ≤ withdrawalsBytes m a.withdrawals)
    (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + off) + BitVec.ofNat 64 j) := by
  have h1 : a.withdrawals + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (a.withdrawals + off) j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem within_builder_bal_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) + BitVec.ofNat 64 j) := by
  have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤
      builderMemBytes * buildersCount m a := by
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
  have h1 : builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j < 2 ^ 64 := by
    unfold builderAddr builderBalanceOffset builderMemBytes Fits at *; omega
  rw [addr_add_nat (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  dsimp only [builderAddr, builderBalanceOffset, builderMemBytes] at *
  omega

private theorem within_out_add (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  have h1 : a.out + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat a.out j h1]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

private theorem readSize_eq_of_agree (m₁ m₂ : Mem) (a : Val)
    (h : ∀ j < 8, m₁.read (a + BitVec.ofNat 64 j) = m₂.read (a + BitVec.ofNat 64 j)) :
    m₁.readSize .q a = m₂.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off,
      (∀ j < n, m₁.read (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        m₂.read (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j)) →
      m₁.readN (a + BitVec.ofNat 64 off) n = m₂.readN (a + BitVec.ofNat 64 off) n := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 : m₁.read (a + BitVec.ofNat 64 off) = m₂.read (a + BitVec.ofNat 64 off) := by
        simpa using hsub 0 (by omega)
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have had : a + BitVec.ofNat 64 (off + 1) + BitVec.ofNat 64 j =
            a + BitVec.ofNat 64 off + BitVec.ofNat 64 (j + 1) := by bv_omega
        rw [had]; exact hsub (j + 1) (by omega))
      have had : a + BitVec.ofNat 64 off + (1 : Val) = a + BitVec.ofNat 64 (off + 1) := by bv_omega
      simp only [Mem.readN, h0]; rw [had, hrest]
  have h0 : a + BitVec.ofNat 64 0 = a := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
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
        rw [heq]; exact hsub (j + 1) (by omega))
      have hrest' : readLE m₁ (a + off + 1) n = readLE m₂ (a + off + 1) n := by
        simpa [Nat.add_assoc] using hrest
      unfold readLE; rw [h0, hrest']
  simpa [u64At] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem stack_slot_of_add {e : Env} (hbound : e.bound = 8)
    (_hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {k : Nat} (hk : k < 8) :
    stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
  unfold stack stackLow; rw [hbound]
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
    (hfit : Fits b 8) (hbound : e.bound = 8)
    (hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hsub : ∀ p, Within b 8 p → spec.writable m a p) :
    (mem.writeSize .q (addr b) v).readSize .q (e.cpu.regs.get .rsp) = mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readSize_eq_of_agree; intro j hj
  have hnw : ¬Within b 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
    (hstackApart _ (stack_slot_of_add hbound hfirs hj)).2.2 (hsub _ hw)
  exact writeSize_q_unchanged mem b v hfit _ hnw

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hload : bytesLoaded bytes base mem)
    (hfit : Fits a 8) (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw; apply hdisj _ hw
    have hk64 : k.val < 2 ^ 64 := by have := hload.1; have := k.isLt; omega
    have hsub1 : base + BitVec.ofNat 64 k.val - base = BitVec.ofNat 64 k.val := by bv_omega
    rw [hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    exact k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]; exact (hload.2 k).2

/-! ### Instruction Step & Flag Lemmas -/

private theorem step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Cpu.readMem, Value.writeView_q] using h

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Cpu.writeMem, getReg_q] using h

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

private theorem step_imul_r10_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r10 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 builderMemBytes)).1 ∧
    (∀ g, g ≠ .r10 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r10 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes))
    (len := 4) hlive (by decide) rfl
  dsimp [i3]
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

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

private theorem step_bts_rsi_40 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i6 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = (s.regs.get .rsi ||| 0x0000010000000000#64) ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hsh : (BitVec.ofNat 64 1 <<< ((40#64 : Val).toNat % 64) : Val) = 0x0000010000000000#64 := by
    decide
  have htr : Value.trunc .q (s.regs.get .rsi ||| 0x0000010000000000#64) =
      s.regs.get .rsi ||| 0x0000010000000000#64 := trunc_q _
  have heq : X86.step i6 s =
      let a := s.getReg .q .rsi
      let n := (40#64 : Val).toNat % 64
      let bit := a.getLsbD n
      let res := Value.trunc .q (a ||| (BitVec.ofNat 64 1 <<< n))
      let (pfU, s1) := s.undefBit
      let (afU, s2) := s1.undefBit
      let (sfU, s3) := s2.undefBit
      let (ofU, s4) := s3.undefBit
      let s5 := s4.setFlags { s4.flags with cf := bit, pf := pfU, af := afU, sf := sfU, of := ofU }
      (s5.setReg .q .rsi res).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i6, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, hsh, htr]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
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
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_op .q r false (.imm v) (s := s) (len := len) (by simp [Live, hlive]) rfl
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.add .q (s.getReg .q r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags ∧
    s'.regs.get r = s.regs.get r + s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_op .q r false (.mem ea) (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand, Cpu.readMem]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_sub_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.getReg .q r) (s.getReg .q r') s.flags ∧
    s'.regs.get r = s.regs.get r - s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_sub_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub .q (s.getReg .q r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hwf : wellFormed2 (Operand.reg r) (Operand.mem ea) = true := rfl
  simp [X86.step, Live, hlive, hlock, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, hwf]

private theorem step_lea_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.lea .q r ea, len⟩ s =
      { s with
        regs := s.regs.set r (ea.offset s (s.rip + BitVec.ofNat 64 len)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_lea .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Value.writeView_q, Cpu.setRip, Cpu.setReg] using h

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
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_dec_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_dec_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem cc_e_test_self_q (v : Val) (b : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q (Value.trunc .q (v &&& v)) b f) = decide (v.toNat = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; simpa using h

private theorem cc_ne_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a ≠ b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

private theorem cc_b_of_add_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q a b f) = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  simp [Cc.eval, Flags.add, Flags.addCF, uval_q]

private theorem cc_ae_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

private theorem accessList_append (l₁ l₂ : List (Cpu × Instr)) :
    accessList (l₁ ++ l₂) = accessList l₁ ++ accessList l₂ := by
  simp [accessList, List.flatMap_append]

private theorem namedValidatorIndex_bitVec (m : Lantern.Reference.Memory) (a : Args) :
    BitVec.ofNat 64 (builderIndexVal m a) ||| 0x0000010000000000#64 =
      BitVec.ofNat 64 (namedValidatorIndex m a) := by
  unfold namedValidatorIndex builderIndexFlag
  apply BitVec.eq_of_toNat_eq
  have h1 : builderIndexVal m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
  have h2 : (2 ^ 40 : Nat) < 2 ^ 64 := by decide
  have h3 : (builderIndexVal m a ||| 2 ^ 40) < 2 ^ 64 := Nat.or_lt_two_pow h1 h2
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3]

/-! ### Trace & DataAccess Invariants -/

private def loopPreInstrs (m : Lantern.Reference.Memory) (a : Args) (acc : Nat) :
    Nat → Nat → List Instr
  | 0, _ => [i10, i11]
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [i10, i11, i12, i13, i14, i15, i16, i17, i18] ++
          loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)
      else
        [i10, i11, i12, i13, i14, i15, i26]
    else
      [i10, i11, i12, i13, i16, i17, i18] ++ loopPreInstrs m a acc rem (idx + 1)

private def tailPreInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  match expectedWithdrawn m a with
  | .error _ => []
  | .ok w =>
    if w ≤ builderBalance m a (builderIndexVal m a) then
      [i19, i20, i21, i23, i24]
    else
      [i19, i20, i21, i22, i23, i24]

private def preRetInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  if builderIndexVal m a < buildersCount m a then
    [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
      loopPreInstrs m a 0 (withdrawalsCount m a) 0 ++ tailPreInstrs m a
  else
    [i0, i1 a.preset, i2, i28]

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  preRetInstrs m a ++ [iRet]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (acc : Nat) :
    Nat → Nat → List DataAccess
  | 0, _ => []
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
         ⟨false, addr (withdrawalAddr a idx + 40), 8⟩] ++
          loopAccesses m a (acc + withdrawalAmount m a idx) rem (idx + 1)
      else
        [⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
         ⟨false, addr (withdrawalAddr a idx + 40), 8⟩]
    else
      [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] ++ loopAccesses m a acc rem (idx + 1)

private def tailAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  match expectedWithdrawn m a with
  | .error _ => [⟨false, rsp0, 8⟩]
  | .ok _ =>
    [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, rsp0, 8⟩]

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  if builderIndexVal m a < buildersCount m a then
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.withdrawals + 16), 8⟩] ++
      loopAccesses m a 0 (withdrawalsCount m a) 0 ++ tailAccesses m a rsp0
  else
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, rsp0, 8⟩]

private theorem loopPreInstrs_succ (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) :
    loopPreInstrs m a acc (rem + 1) idx =
      if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
        if acc + withdrawalAmount m a idx < 2 ^ 64 then
          [i10, i11, i12, i13, i14, i15, i16, i17, i18] ++
            loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)
        else
          [i10, i11, i12, i13, i14, i15, i26]
      else
        [i10, i11, i12, i13, i16, i17, i18] ++ loopPreInstrs m a acc rem (idx + 1) :=
  rfl

private theorem loopAccesses_succ (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) :
    loopAccesses m a acc (rem + 1) idx =
      if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
        if acc + withdrawalAmount m a idx < 2 ^ 64 then
          [⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
           ⟨false, addr (withdrawalAddr a idx + 40), 8⟩] ++
            loopAccesses m a (acc + withdrawalAmount m a idx) rem (idx + 1)
        else
          [⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
           ⟨false, addr (withdrawalAddr a idx + 40), 8⟩]
      else
        [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] ++ loopAccesses m a acc rem (idx + 1) :=
  rfl

private theorem readLE_eq_zero_of_all_zero (m : Lantern.Reference.Memory) (addr0 : Nat)
    (hfit : addr0 + 8 < 2 ^ 64)
    (hm0 : ∀ j < 8, m (addr addr0 + BitVec.ofNat 64 j) = 0#8) :
    u64At m addr0 = 0 := by
  have hz : ∀ w off, off + w ≤ 8 →
      (∀ j < w, m (addr (addr0 + off) + BitVec.ofNat 64 j) = 0#8) →
      readLE m (addr0 + off) w = 0 := by
    intro w; induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro off hoff hsub
      have hb0 : m (addr (addr0 + off)) = 0#8 := by simpa using hsub 0 (by omega)
      have hb : (byteAt m (addr0 + off)).toNat = 0 := by
        change (m (addr (addr0 + off))).toNat = 0
        rw [hb0]; decide
      have hrest := ih (off + 1) (by omega) (fun j hj => by
        have hadd : addr (addr0 + (off + 1)) + BitVec.ofNat 64 j =
            addr (addr0 + off) + BitVec.ofNat 64 (j + 1) := by
          unfold addr; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hlt1 : addr0 + (off + 1) < 2 ^ 64 := by omega
          have hlt2 : addr0 + off < 2 ^ 64 := by omega
          have hlt3 : j < 2 ^ 64 := by omega
          have hlt4 : j + 1 < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4]
          have hlt5 : addr0 + (off + 1) + j < 2 ^ 64 := by omega
          have hlt6 : addr0 + off + (j + 1) < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt5, Nat.mod_eq_of_lt hlt6]; omega
        rw [hadd]; exact hsub (j + 1) (by omega))
      have hrest' : readLE m (addr0 + off + 1) w = 0 := by simpa [Nat.add_assoc] using hrest
      unfold readLE
      simp only [hb, hrest', Nat.zero_add, Nat.mul_zero]
  exact hz 8 0 (by omega) (fun j hj => by simpa [Nat.add_zero] using hm0 j hj)

private theorem loopPreInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, (loopPreInstrs m a acc rem idx).length ≤ 9 * rem + 2
  | 0, _, _ => by simp [loopPreInstrs]
  | rem + 1, idx, acc => by
    unfold loopPreInstrs
    have ih1 := loopPreInstrs_length_le m a rem (idx + 1) (acc + withdrawalAmount m a idx)
    have ih2 := loopPreInstrs_length_le m a rem (idx + 1) acc
    split
    · split
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem tailPreInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (tailPreInstrs m a).length ≤ 6 := by
  unfold tailPreInstrs
  cases expectedWithdrawn m a with
  | error _ => simp
  | ok w => by_cases h : w ≤ builderBalance m a (builderIndexVal m a) <;> simp [h]

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  unfold fullInstrs preRetInstrs stepBound
  have h1 := loopPreInstrs_length_le m a (withdrawalsCount m a) 0 0
  have h2 := tailPreInstrs_length_le m a
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · simp only [hlt, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [hlt, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem loopPreInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc ins, ins ∈ loopPreInstrs m a acc rem idx →
      isReturn ins = false ∧ isCall ins = false
  | 0, _, _, ins, h => by
    simp only [loopPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | rem + 1, idx, acc, ins, h => by
    unfold loopPreInstrs at h
    split at h
    · split at h
      · rw [List.mem_append] at h
        rcases h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        · exact loopPreInstrs_no_call_ret m a rem (idx + 1) (acc + withdrawalAmount m a idx) ins h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rw [List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact loopPreInstrs_no_call_ret m a rem (idx + 1) acc ins h

private theorem preRetInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args)
    (ins : Instr) (h : ins ∈ preRetInstrs m a) :
    isReturn ins = false ∧ isCall ins = false := by
  unfold preRetInstrs at h
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · simp only [hlt, ↓reduceIte, List.mem_append] at h
    rcases h with (h | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact loopPreInstrs_no_call_ret m a (withdrawalsCount m a) 0 0 ins h
    · unfold tailPreInstrs at h
      cases hEW : expectedWithdrawn m a with
      | error _ => rw [hEW] at h; simp only [List.not_mem_nil] at h
      | ok w =>
        rw [hEW] at h; dsimp only at h
        split at h <;> (
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ### Loop Simulation -/

private theorem loop_pre_cmp (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (rem idx _acc : Nat) (hsum : idx + rem + 1 ≤ withdrawalsCount m a)
    (s : Cpu) (hlive : s.ms = none) (hrip : s.rip = e.base + 0x29#64) (hmem : s.mem = e.cpu.mem)
    (hr8 : s.regs.get .r8 = BitVec.ofNat 64 (rem + 1))
    (hr9 : s.regs.get .r9 = addr (withdrawalAddr a idx))
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a)) :
    ∃ s1 s2 s3 s4,
      s1 = X86.step i10 s ∧ s2 = X86.step i11 s1 ∧
      s3 = X86.step i12 s2 ∧ s4 = X86.step i13 s3 ∧
      e.fetch s = some i10 ∧ e.fetch s1 = some i11 ∧
      e.fetch s2 = some i12 ∧ e.fetch s3 = some i13 ∧
      s4.ms = none ∧ s4.mem = e.cpu.mem ∧ s4.flags.df = s.flags.df ∧
      s4.regs = s.regs ∧
      accessOf i10 s = [] ∧ accessOf i11 s1 = [] ∧
      accessOf i12 s2 = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] ∧
      accessOf i13 s3 = [] ∧
      ((withdrawalValidatorIndex m a idx = namedValidatorIndex m a → s4.rip = e.base + 0x34#64) ∧
       (withdrawalValidatorIndex m a idx ≠ namedValidatorIndex m a → s4.rip = e.base + 0x3a#64)) := by
  have hsz := presetBytes_size a.preset
  have hm_load : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
  have hf10 : e.fetch s = some i10 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 0x29 i10
      hm_load hrip rfl (by simp [i10, hsz])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i10 s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      flags := Flags.logic .q (Value.trunc .q (s.getReg .q .r8 &&& s.getReg .q .r8))
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
      rip := e.base + 0x2c#64 } := by
    rw [hs1_raw]; dsimp only [i10]
    rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]
    have h2c : s.rip + BitVec.ofNat 64 3 = e.base + 0x2c#64 := by
      rw [hrip, BitVec.add_assoc]; bv_omega
    rw [h2c]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
  have hs1_rip : s1.rip = e.base + 0x2c#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hf11 : e.fetch s1 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x2c i11
      hs1_load hs1_rip rfl (by simp [i11, hsz])
  have hrem_lt : rem + 1 < 2 ^ 64 := by
    have hwc : withdrawalsCount m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
    omega
  have hcc11 : Cc.eval .e s1.flags = false := by
    rw [hs1]; dsimp only
    rw [getReg_q, hr8, cc_e_test_self_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
    simp
  have hcan43 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
    rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 0x43 (by rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i11 s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with rip := e.base + 0x2e#64 } := by
    rw [hs2_raw]; dsimp only [i11]
    rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan43), hcc11]
    have h2e : s1.rip + BitVec.ofNat 64 2 = e.base + 0x2e#64 := by
      rw [hs1_rip, BitVec.add_assoc]; bv_omega
    simp only [Bool.false_eq_true, ite_false, h2e]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 0x2e#64 := by rw [hs2]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_regs : s2.regs = s.regs := by rw [hs2, hs1]
  have hf12 : e.fetch s2 = some i12 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x2e i12
      hs2_load hs2_rip rfl (by simp [i12, hsz])
  have hidx_fit : Fits (withdrawalAddr a idx + 8) 8 := by
    unfold Fits withdrawalsBytes withdrawalAddr withdrawalsCount listCount withdrawalStride at *
    have hmul : 48 * (idx + 1) ≤ 48 * u64At m (a.withdrawals + 16) :=
      Nat.mul_le_mul_left 48 (by omega)
    rw [Nat.mul_succ] at hmul; omega
  have hea12 : ({ base := some .r9, disp := 0x8#64 } : Ea).addr s2 (s2.rip + 4#64) =
      addr (withdrawalAddr a idx + 8) := by
    simp [Ea.addr, Ea.offset, hs2_regs, hr9]
    have h1 : withdrawalAddr a idx + 8 < 2 ^ 64 := by unfold Fits at hidx_fit; omega
    simpa using addr_add_nat (withdrawalAddr a idx) 8 h1
  have hread12 : s2.mem.readSize .q (({ base := some .r9, disp := 0x8#64 } : Ea).addr s2 (s2.rip + 4#64)) =
      BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
    rw [hea12, hs2_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (withdrawalAddr a idx + 8) hmem0 hidx_fit
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i12 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      flags := Flags.sub .q (s2.getReg .q .rsi)
        (s2.mem.readSize .q (({ base := some .r9, disp := 0x8#64 } : Ea).addr s2 (s2.rip + 4#64))) s2.flags,
      rip := e.base + 0x32#64 } := by
    rw [hs3_raw]; dsimp only [i12]
    rw [step_cmp_reg_mem_q s2 .rsi { base := some .r9, disp := 0x8#64 } 4 hs2_live rfl]
    have h32 : s2.rip + BitVec.ofNat 64 4 = e.base + 0x32#64 := by
      rw [hs2_rip, BitVec.add_assoc]; bv_omega
    rw [h32]
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 0x32#64 := by rw [hs3]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  have hs3_regs : s3.regs = s.regs := by rw [hs3, hs2_regs]
  have hf13 : e.fetch s3 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x32 i13
      hs3_load hs3_rip rfl (by simp [i13, hsz])
  have hcan3a : canonical (s3.rip + 2#64 + 0x6#64) = true := by
    rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 0x3a (by rw [hsz]; decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3 with
      rip := if Cc.eval .ne s3.flags = true then s3.rip + 2#64 + 0x6#64 else s3.rip + 2#64 } := by
    rw [hs4_raw]; dsimp only [i13]
    exact step_jcc .ne 0x6#64 (by simp [Live, hs3_live]) (fun _ => hcan3a)
  have hcc13 : Cc.eval .ne s3.flags =
      decide (withdrawalValidatorIndex m a idx ≠ namedValidatorIndex m a) := by
    rw [hs3]; dsimp only
    rw [getReg_q, hs2_regs, hrsi, hread12, cc_ne_of_sub_q]
    have h1 : namedValidatorIndex m a < 2 ^ 64 := namedValidatorIndex_lt m a
    have h2 : withdrawalValidatorIndex m a idx < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ne_eq]
    constructor
    · intro hne heq; apply hne
      rw [heq]
    · intro hne heq; apply hne
      have ht := congrArg BitVec.toNat heq
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using ht.symm
  have hacc10 : accessOf i10 s = [] := by simp [accessOf, dataAccesses, operandAccess, i10]
  have hacc11 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
  have hacc12 : accessOf i12 s2 = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i12]
    exact hea12
  have hacc13 : accessOf i13 s3 = [] := by simp [accessOf, dataAccesses, i13]
  refine ⟨s1, s2, s3, s4, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hf10, hf11, hf12, hf13,
    ?_, ?_, ?_, ?_, hacc10, hacc11, hacc12, hacc13, ?_⟩
  · rw [hs4]; exact hs3_live
  · rw [hs4]; exact hs3_mem
  · rw [hs4, hs3, hs2, hs1]; rfl
  · rw [hs4]; exact hs3_regs
  · constructor
    · intro heq
      have hff : Cc.eval .ne s3.flags = false := by
        rw [hcc13]; simp only [heq, ne_eq, not_true_eq_false, decide_false]
      rw [hs4, hff]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs3_rip, BitVec.add_assoc]; bv_omega
    · intro hne
      have htt : Cc.eval .ne s3.flags = true := by
        rw [hcc13]; simp only [hne, ne_eq, not_false_eq_true, decide_true]
      rw [hs4, htt]; dsimp only
      simp only [↓reduceIte]
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega

private theorem sysvCalleeSaved_ne {r : GPR} (hr : r ∉ sysvCalleeSaved)
    {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ r :=
  fun h => hr (h ▸ hg)

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    ∀ rem idx acc (s : Cpu),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      s.ms = none →
      s.rip = e.base + 0x29#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .rdi = addr a.state →
      s.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) →
      s.regs.get .rcx = addr a.out →
      s.regs.get .r8 = BitVec.ofNat 64 rem →
      s.regs.get .r9 = addr (withdrawalAddr a idx) →
      s.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g, g ∈ sysvCalleeSaved → s.regs.get g = e.cpu.regs.get g) →
      ∃ s_end,
        (loopPreInstrs m a acc rem idx).foldl (fun st i => X86.step i st) s = s_end ∧
        Run e.fetch s ((observe s (loopPreInstrs m a acc rem idx)).map fun x => (x.1.rip, x.2)) s_end ∧
        s_end.ms = none ∧
        s_end.mem = e.cpu.mem ∧
        s_end.flags.df = false ∧
        s_end.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g, g ∈ sysvCalleeSaved → s_end.regs.get g = e.cpu.regs.get g) ∧
        (∀ z ∈ observe s (loopPreInstrs m a acc rem idx), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        accessList (observe s (loopPreInstrs m a acc rem idx)) = loopAccesses m a acc rem idx ∧
        (match withdrawnSumLoop m a acc rem idx with
         | .ok w =>
           s_end.rip = e.base + 0x43#64 ∧
           s_end.regs.get .rdi = addr a.state ∧
           s_end.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) ∧
           s_end.regs.get .rcx = addr a.out ∧
           s_end.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) ∧
           s_end.regs.get .rax = BitVec.ofNat 64 w
         | .error _ =>
           s_end.rip = e.base + 0x5a#64 ∧
           s_end.regs.get .rax = 4#64) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hlive hrip hmem hdf hrdi hrsi hrcx hr8 hr9 hr10 hrax hrsp hcs
    have hsz := presetBytes_size a.preset
    have hf10 : e.fetch s = some i10 := by
      rw [hfetch]
      have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 0x29 i10 hm hrip
        rfl (by simp [i10, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i10 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.logic .q (Value.trunc .q (s.getReg .q .r8 &&& s.getReg .q .r8))
          (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := e.base + 0x2c#64 } := by
      rw [hs1_raw]; dsimp only [i10]
      rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]
      have h2c : s.rip + BitVec.ofNat 64 3 = e.base + 0x2c#64 := by
        rw [hrip, BitVec.add_assoc]; bv_omega
      rw [h2c]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 0x2c#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    have hf11 : e.fetch s1 = some i11 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x2c i11
        hs1_load hs1_rip rfl (by simp [i11, hsz])
    have hcc11 : Cc.eval .e s1.flags = true := by
      rw [hs1]; dsimp only
      rw [getReg_q, hr8, cc_e_test_self_q]
      decide
    have hcan43 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 0x43 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i11 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 0x43#64 } := by
      rw [hs2_raw]; dsimp only [i11]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan43), hcc11]
      have h43 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + 0x43#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega
      simp only [ite_true, h43]
    have hobs : observe s [i10, i11] = [(s, i10), (s1, i11)] := by simp [observe, ← hs1_raw]
    have hfold : ([i10, i11] : List Instr).foldl (fun st i => X86.step i st) s = s2 := by
      simp [← hs1_raw, ← hs2_raw]
    refine ⟨s2, by simp only [loopPreInstrs]; exact hfold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopPreInstrs, hobs, List.map]
      exact .step hlive hf10 (hs1_raw ▸ .step hs1_live hf11 (hs2_raw ▸ .nil s2))
    · rw [hs2]; exact hs1_live
    · rw [hs2]; exact hs1_mem
    · rw [hs2, hs1]; exact hdf
    · rw [hs2, hs1]; exact hrsp
    · intro g hg; rw [hs2, hs1]; exact hcs g hg
    · intro z hz; simp only [loopPreInstrs, hobs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1]; exact hrsp
    · simp only [loopPreInstrs, hobs, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        loopAccesses]
      have ha1 : accessOf i10 s = [] := by simp [accessOf, dataAccesses, operandAccess, i10]
      have ha2 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
      rw [ha1, ha2]; rfl
    · simp only [withdrawnSumLoop]
      rw [hs2, hs1]
      exact ⟨rfl, hrdi, hrsi, hrcx, hr10, hrax⟩
  | succ rem ih =>
    intro idx acc s hsum hacc hlive hrip hmem hdf hrdi hrsi hrcx hr8 hr9 hr10 hrax hrsp hcs
    have hsz := presetBytes_size a.preset
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hwc : withdrawalsCount m a < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
      omega
    obtain ⟨s1, s2, s3, s4, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hf10, hf11, hf12, hf13,
        hs4_live, hs4_mem, hs4_df, hs4_regs, hacc10, hacc11, hacc12, hacc13, hs4_rip⟩ :=
      loop_pre_cmp e m a hfetch hload0 hmem0 hfit_w rem idx acc (by omega) s hlive hrip hmem
        hr8 hr9 hrsi
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs]; exact hrsp
    have hcs4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hs4_regs]; exact hcs g hg
    have hs1_live : s1.ms = none := by
      rw [hs1_raw]; dsimp only [i10]; rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]; exact hlive
    have hs1_rip : s1.rip = e.base + 0x2c#64 := by
      rw [hs1_raw]; dsimp only [i10]; rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]
      rw [hrip, BitVec.add_assoc]; bv_omega
    have hcan43 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 0x43 (by rw [hsz]; decide)
    have hs2_live : s2.ms = none := by
      rw [hs2_raw]; dsimp only [i11]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan43)]
      split <;> exact hs1_live
    have hs3_live : s3.ms = none := by
      rw [hs3_raw]; dsimp only [i12]
      rw [step_cmp_reg_mem_q s2 .rsi { base := some .r9, disp := 0x8#64 } 4 hs2_live rfl]
      exact hs2_live
    have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs1_raw]; dsimp only [i10]; rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]; exact hrsp
    have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs2_raw]; dsimp only [i11]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan43)]
      split <;> exact hrsp1
    have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs3_raw]; dsimp only [i12]
      rw [step_cmp_reg_mem_q s2 .rsi { base := some .r9, disp := 0x8#64 } 4 hs2_live rfl]
      exact hrsp2
    by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
    · have hs4_rip := hs4_rip.1 heq
      have hf14 : e.fetch s4 = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x34 i14
          hs4_load hs4_rip rfl (by simp [i14, hsz])
      have hamt_fit : Fits (withdrawalAddr a idx + 40) 8 := by
        unfold Fits withdrawalsBytes withdrawalAddr withdrawalsCount listCount withdrawalStride at *
        have hmul : 48 * (idx + 1) ≤ 48 * u64At m (a.withdrawals + 16) :=
          Nat.mul_le_mul_left 48 (by omega)
        rw [Nat.mul_succ] at hmul; omega
      have hea14 : ({ base := some .r9, disp := 0x28#64 } : Ea).addr s4 (s4.rip + 4#64) =
          addr (withdrawalAddr a idx + 40) := by
        simp [Ea.addr, Ea.offset, hs4_regs, hr9]
        have h1 : withdrawalAddr a idx + 40 < 2 ^ 64 := by unfold Fits at hamt_fit; omega
        simpa using addr_add_nat (withdrawalAddr a idx) 40 h1
      have hread14 : s4.mem.readSize .q (({ base := some .r9, disp := 0x28#64 } : Ea).addr s4 (s4.rip + 4#64)) =
          BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hea14, hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m (withdrawalAddr a idx + 40) hmem0 hamt_fit
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i14 s4 := ⟨_, rfl⟩
      have hst5 := step_add_reg_mem_q s4 .rax { base := some .r9, disp := 0x28#64 } 4 hs4_live rfl
      dsimp only at hst5
      have hs5_raw' := hs5_raw
      dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs5_raw'
      rw [← hs5_raw'] at hst5
      rcases hst5 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, hs5_flags_eq, hs5_rax_eq, hs5_other⟩
      have hs5_rip : s5.rip = e.base + 0x38#64 := by
        rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; bv_omega
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_eq, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hs5_df : s5.flags.df = false := by rw [hs5_df_eq, hs4_df, hdf]
      have hf15 : e.fetch s5 = some i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x38 i15
          hs5_load hs5_rip rfl (by simp [i15, hsz])
      have hcan55 : canonical (s5.rip + 2#64 + 0x1b#64) = true := by
        rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 0x55 (by rw [hsz]; decide)
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i15 s5 := ⟨_, rfl⟩
      have hs6 : s6 = { s5 with
          rip := if Cc.eval .b s5.flags = true then s5.rip + 2#64 + 0x1b#64 else s5.rip + 2#64 } := by
        rw [hs6_raw]; dsimp only [i15]
        exact step_jcc .b 0x1b#64 (by simp [Live, hs5_live]) (fun _ => hcan55)
      have hcc15 : Cc.eval .b s5.flags =
          decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        have hu : withdrawalAmount m a idx < 2 ^ 64 :=
          GetBuilderBalanceAfterWithdrawals.u64At_lt m (withdrawalAddr a idx + 40)
        rw [hs5_flags_eq, getReg_q, hs4_regs, hrax, hread14, cc_b_of_add_q,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hu]
      have hacc14 : accessOf i14 s4 = [⟨false, addr (withdrawalAddr a idx + 40), 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, i14]
        exact hea14
      have hacc15 : accessOf i15 s5 = [] := by simp [accessOf, dataAccesses, i15]
      have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs5_other .rsp (by decide), hrsp4]
      have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6]; exact hrsp5
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hs6_rip : s6.rip = e.base + 0x3a#64 := by
          rw [hs6, hcc15]
          simp only [show ¬(2 ^ 64 ≤ acc + withdrawalAmount m a idx) by omega,
            decide_false, Bool.false_eq_true, ite_false]
          rw [hs5_rip, BitVec.add_assoc]; bv_omega
        have hs6_df : s6.flags.df = false := by rw [hs6]; exact hs5_df
        have hs6_regs : s6.regs = s5.regs := by rw [hs6]
        have hf16 : e.fetch s6 = some i16 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x3a i16
            hs6_load hs6_rip rfl (by simp [i16, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i16 s6 := ⟨_, rfl⟩
        have hst7 := step_add_reg_imm_q s6 .r9 0x30#64 4 hs6_live
        dsimp only at hst7
        have hs7_raw' := hs7_raw
        dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs7_raw'
        rw [← hs7_raw'] at hst7
        rcases hst7 with ⟨hs7_live, hs7_mem_eq, hs7_rip_eq, hs7_df_eq, hs7_r9_eq, hs7_other⟩
        have hs7_rip : s7.rip = e.base + 0x3e#64 := by
          rw [hs7_rip_eq, hs6_rip, BitVec.add_assoc]; bv_omega
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem_eq, hs6_mem]
        have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
        have hf17 : e.fetch s7 = some i17 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 0x3e i17
            hs7_load hs7_rip rfl (by simp [i17, hsz])
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i17 s7 := ⟨_, rfl⟩
        have hst8 := step_dec_reg_q s7 .r8 3 hs7_live
        dsimp only at hst8
        have hs8_raw' := hs8_raw
        dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs8_raw'
        rw [← hs8_raw'] at hst8
        rcases hst8 with ⟨hs8_live, hs8_mem_eq, hs8_rip_eq, hs8_df_eq, hs8_r8_eq, hs8_other⟩
        have hs8_rip : s8.rip = e.base + 0x41#64 := by
          rw [hs8_rip_eq, hs7_rip, BitVec.add_assoc]; bv_omega
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem_eq, hs7_mem]
        have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
        have hf18 : e.fetch s8 = some i18 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 0x41 i18
            hs8_load hs8_rip rfl (by simp [i18, hsz])
        have hcan29 : canonical (s8.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
          rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]
          have h29 : (BitVec.ofNat 64 0x41 + (2#64 + 0xffffffffffffffe6#64) : Val) = BitVec.ofNat 64 0x29 := by
            decide
          rw [h29]
          exact bytesLoaded_canonical_at hload0 0x29 (by rw [hsz]; decide)
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i18 s8 := ⟨_, rfl⟩
        have hs9 : s9 = { s8 with rip := e.base + 0x29#64 } := by
          rw [hs9_raw]; dsimp only [i18]
          rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs8_live]) hcan29]
          have h29 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 0x29#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega
          rw [h29]
        have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
        have hs9_rip : s9.rip = e.base + 0x29#64 := by rw [hs9]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
        have hs9_df : s9.flags.df = false := by rw [hs9, hs8_df_eq, hs7_df_eq]; exact hs6_df
        have hs9_rdi : s9.regs.get .rdi = addr a.state := by
          rw [hs9, hs8_other .rdi (by decide), hs7_other .rdi (by decide), hs6_regs,
            hs5_other .rdi (by decide), hs4_regs]; exact hrdi
        have hs9_rsi : s9.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) := by
          rw [hs9, hs8_other .rsi (by decide), hs7_other .rsi (by decide), hs6_regs,
            hs5_other .rsi (by decide), hs4_regs]; exact hrsi
        have hs9_rcx : s9.regs.get .rcx = addr a.out := by
          rw [hs9, hs8_other .rcx (by decide), hs7_other .rcx (by decide), hs6_regs,
            hs5_other .rcx (by decide), hs4_regs]; exact hrcx
        have hs9_r10 : s9.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) := by
          rw [hs9, hs8_other .r10 (by decide), hs7_other .r10 (by decide), hs6_regs,
            hs5_other .r10 (by decide), hs4_regs]; exact hr10
        have hs9_r8 : s9.regs.get .r8 = BitVec.ofNat 64 rem := by
          rw [hs9, hs8_r8_eq, hs7_other .r8 (by decide), hs6_regs,
            hs5_other .r8 (by decide), hs4_regs, hr8]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
          omega
        have hs9_r9 : s9.regs.get .r9 = addr (withdrawalAddr a (idx + 1)) := by
          rw [hs9, hs8_other .r9 (by decide), hs7_r9_eq, hs6_regs,
            hs5_other .r9 (by decide), hs4_regs, hr9]
          unfold withdrawalAddr withdrawalStride addr
          rw [← BitVec.ofNat_add]
          congr 1; omega
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs9, hs8_other .rax (by decide), hs7_other .rax (by decide), hs6_regs,
            hs5_rax_eq, hs4_regs, hrax, hread14]
          rw [← BitVec.ofNat_add]
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9, hs8_other .rsp (by decide), hs7_other .rsp (by decide)]; exact hrsp6
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne8 : g ≠ .r8 := sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg
          have hne9 : g ≠ .r9 := sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg
          have hneax : g ≠ .rax := sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg
          rw [hs9, hs8_other g hne8, hs7_other g hne9, hs6_regs, hs5_other g hneax]; exact hcs4 g hg
        obtain ⟨s_end, hfold_tail, hrun_tail, hend_live, hend_mem, hend_df, hend_rsp, hend_cs,
            hobs_rsp_tail, hacc_tail, hres_tail⟩ :=
          ih (idx + 1) (acc + withdrawalAmount m a idx) s9 (by omega) hov hs9_live hs9_rip hs9_mem
            hs9_df hs9_rdi hs9_rsi hs9_rcx hs9_r8 hs9_r9 hs9_r10 hs9_rax hs9_rsp hs9_cs
        have hpre_l : loopPreInstrs m a acc (rem + 1) idx =
            [i10, i11, i12, i13, i14, i15, i16, i17, i18] ++
              loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1) := by
          rw [loopPreInstrs_succ]; simp only [heq, hov, ↓reduceIte]
        have hobs_pfx : observe s [i10, i11, i12, i13, i14, i15, i16, i17, i18] =
            [(s, i10), (s1, i11), (s2, i12), (s3, i13), (s4, i14), (s5, i15), (s6, i16), (s7, i17), (s8, i18)] := by
          simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hfold_pfx : ([i10, i11, i12, i13, i14, i15, i16, i17, i18] : List Instr).foldl (fun st i => X86.step i st) s = s9 := by
          simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
        have hrun_pfx : Run e.fetch s
            ((observe s [i10, i11, i12, i13, i14, i15, i16, i17, i18]).map fun x => (x.1.rip, x.2)) s9 := by
          rw [hobs_pfx]; simp only [List.map]
          exact .step hlive hf10 (hs1_raw ▸ .step hs1_live hf11 (hs2_raw ▸ .step hs2_live hf12
            (hs3_raw ▸ .step hs3_live hf13 (hs4_raw ▸ .step hs4_live hf14 (hs5_raw ▸ .step hs5_live hf15
              (hs6_raw ▸ .step hs6_live hf16 (hs7_raw ▸ .step hs7_live hf17 (hs8_raw ▸ .step hs8_live hf18
                (hs9_raw ▸ .nil s9)))))))))
        have hacc16 : accessOf i16 s6 = [] := by simp [accessOf, dataAccesses, operandAccess, i16]
        have hacc17 : accessOf i17 s7 = [] := by simp [accessOf, dataAccesses, operandAccess, i17]
        have hacc18 : accessOf i18 s8 = [] := by simp [accessOf, dataAccesses, i18]
        have hobs_full : observe s (loopPreInstrs m a acc (rem + 1) idx) =
            observe s [i10, i11, i12, i13, i14, i15, i16, i17, i18] ++
            observe s9 (loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)) := by
          rw [hpre_l, observe_append, hfold_pfx]
        refine ⟨s_end, ?_, ?_, hend_live, hend_mem, hend_df, hend_rsp, hend_cs, ?_, ?_, ?_⟩
        · rw [hpre_l, List.foldl_append, hfold_pfx]; exact hfold_tail
        · rw [hobs_full, List.map_append]; exact Run.append hrun_pfx hrun_tail
        · intro z hz; rw [hobs_full, List.mem_append] at hz
          rcases hz with hz | hz
          · rw [hobs_pfx] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · exact hrsp1
            · exact hrsp2
            · exact hrsp3
            · exact hrsp4
            · exact hrsp5
            · exact hrsp6
            · rw [hs7_other .rsp (by decide)]; exact hrsp6
            · rw [hs8_other .rsp (by decide), hs7_other .rsp (by decide)]; exact hrsp6
          · exact hobs_rsp_tail z hz
        · rw [hobs_full, accessList_append, hacc_tail, hobs_pfx]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hacc10, hacc11, hacc12, hacc13, hacc14, hacc15, hacc16, hacc17, hacc18]
          rw [loopAccesses_succ]
          simp only [heq, hov, ↓reduceIte, List.nil_append, List.cons_append]
        · unfold withdrawnSumLoop; simp only [heq, hov, ↓reduceIte]; exact hres_tail
      · -- Overflow branch (`hov` false): jump to 0x55 (`i26`)
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hs6_rip : s6.rip = e.base + 0x55#64 := by
          rw [hs6, hcc15]
          simp only [show 2 ^ 64 ≤ acc + withdrawalAmount m a idx by omega, decide_true, ite_true]
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega
        have hs6_df : s6.flags.df = false := by rw [hs6]; exact hs5_df
        have hs6_regs : s6.regs = s5.regs := by rw [hs6]
        have hf26 : e.fetch s6 = some i26 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x55 i26
            hs6_load hs6_rip rfl (by simp [i26, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i26 s6 := ⟨_, rfl⟩
        have hst7 := step_mov_reg_imm_d s6 .rax 4#64 5 hs6_live
        dsimp only at hst7
        have hs7_raw' := hs7_raw
        dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs7_raw'
        rw [← hs7_raw'] at hst7
        rcases hst7 with ⟨hs7_live, hs7_mem_eq, hs7_rip_eq, hs7_flags_eq, hs7_rax_eq, hs7_other⟩
        have hs7_rip : s7.rip = e.base + 0x5a#64 := by
          rw [hs7_rip_eq, hs6_rip, BitVec.add_assoc]; bv_omega
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem_eq, hs6_mem]
        have hs7_df : s7.flags.df = false := by rw [hs7_flags_eq]; exact hs6_df
        have hs7_rax : s7.regs.get .rax = 4#64 := by
          rw [hs7_rax_eq]; rfl
        have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs7_other .rsp (by decide)]; exact hrsp6
        have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
          intro g hg; rw [hs7_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs6_regs,
            hs5_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]; exact hcs4 g hg
        have hpre_l : loopPreInstrs m a acc (rem + 1) idx = [i10, i11, i12, i13, i14, i15, i26] := by
          unfold loopPreInstrs; simp only [heq, hov, ↓reduceIte]
        have hobs_pfx : observe s [i10, i11, i12, i13, i14, i15, i26] =
            [(s, i10), (s1, i11), (s2, i12), (s3, i13), (s4, i14), (s5, i15), (s6, i26)] := by
          simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hfold_pfx : ([i10, i11, i12, i13, i14, i15, i26] : List Instr).foldl (fun st i => X86.step i st) s = s7 := by
          simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
        have hacc26 : accessOf i26 s6 = [] := by simp [accessOf, dataAccesses, operandAccess, i26]
        refine ⟨s7, ?_, ?_, hs7_live, hs7_mem, hs7_df, hs7_rsp, hs7_cs, ?_, ?_, ?_⟩
        · rw [hpre_l]; exact hfold_pfx
        · rw [hpre_l, hobs_pfx]; simp only [List.map]
          exact .step hlive hf10 (hs1_raw ▸ .step hs1_live hf11 (hs2_raw ▸ .step hs2_live hf12
            (hs3_raw ▸ .step hs3_live hf13 (hs4_raw ▸ .step hs4_live hf14 (hs5_raw ▸ .step hs5_live hf15
              (hs6_raw ▸ .step hs6_live hf26 (hs7_raw ▸ .nil s7)))))))
        · intro z hz; rw [hpre_l, hobs_pfx] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hrsp1
          · exact hrsp2
          · exact hrsp3
          · exact hrsp4
          · exact hrsp5
          · exact hrsp6
        · rw [hpre_l, hobs_pfx]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hacc10, hacc11, hacc12, hacc13, hacc14, hacc15, hacc26]
          unfold loopAccesses; simp only [heq, hov, ↓reduceIte]; rfl
        · unfold withdrawnSumLoop; simp only [heq, hov, ↓reduceIte]
          exact ⟨hs7_rip, hs7_rax⟩
    · -- Non-matching validator index (`heq` false): jump to 0x3a (`i16`)
      have hs4_rip := hs4_rip.2 heq
      have hf16 : e.fetch s4 = some i16 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x3a i16
          hs4_load hs4_rip rfl (by simp [i16, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i16 s4 := ⟨_, rfl⟩
      have hst5 := step_add_reg_imm_q s4 .r9 0x30#64 4 hs4_live
      dsimp only at hst5
      have hs5_raw' := hs5_raw
      dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs5_raw'
      rw [← hs5_raw'] at hst5
      rcases hst5 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, hs5_r9_eq, hs5_other⟩
      have hs5_rip : s5.rip = e.base + 0x3e#64 := by
        rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; bv_omega
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_eq, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hf17 : e.fetch s5 = some i17 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x3e i17
          hs5_load hs5_rip rfl (by simp [i17, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i17 s5 := ⟨_, rfl⟩
      have hst6 := step_dec_reg_q s5 .r8 3 hs5_live
      dsimp only at hst6
      have hs6_raw' := hs6_raw
      dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs6_raw'
      rw [← hs6_raw'] at hst6
      rcases hst6 with ⟨hs6_live, hs6_mem_eq, hs6_rip_eq, hs6_df_eq, hs6_r8_eq, hs6_other⟩
      have hs6_rip : s6.rip = e.base + 0x41#64 := by
        rw [hs6_rip_eq, hs5_rip, BitVec.add_assoc]; bv_omega
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem_eq, hs5_mem]
      have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
      have hf18 : e.fetch s6 = some i18 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x41 i18
          hs6_load hs6_rip rfl (by simp [i18, hsz])
      have hcan29 : canonical (s6.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
        rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]
        have h29 : (BitVec.ofNat 64 0x41 + (2#64 + 0xffffffffffffffe6#64) : Val) = BitVec.ofNat 64 0x29 := by
          decide
        rw [h29]
        exact bytesLoaded_canonical_at hload0 0x29 (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i18 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with rip := e.base + 0x29#64 } := by
        rw [hs7_raw]; dsimp only [i18]
        rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs6_live]) hcan29]
        have h29 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 0x29#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega
        rw [h29]
      have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
      have hs7_rip : s7.rip = e.base + 0x29#64 := by rw [hs7]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hs6_mem
      have hs7_df : s7.flags.df = false := by rw [hs7, hs6_df_eq, hs5_df_eq, hs4_df, hdf]
      have hs7_rdi : s7.regs.get .rdi = addr a.state := by
        rw [hs7, hs6_other .rdi (by decide), hs5_other .rdi (by decide), hs4_regs]; exact hrdi
      have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) := by
        rw [hs7, hs6_other .rsi (by decide), hs5_other .rsi (by decide), hs4_regs]; exact hrsi
      have hs7_rcx : s7.regs.get .rcx = addr a.out := by
        rw [hs7, hs6_other .rcx (by decide), hs5_other .rcx (by decide), hs4_regs]; exact hrcx
      have hs7_r10 : s7.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) := by
        rw [hs7, hs6_other .r10 (by decide), hs5_other .r10 (by decide), hs4_regs]; exact hr10
      have hs7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 rem := by
        rw [hs7, hs6_r8_eq, hs5_other .r8 (by decide), hs4_regs, hr8]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega
      have hs7_r9 : s7.regs.get .r9 = addr (withdrawalAddr a (idx + 1)) := by
        rw [hs7, hs6_other .r9 (by decide), hs5_r9_eq, hs4_regs, hr9]
        unfold withdrawalAddr withdrawalStride addr
        rw [← BitVec.ofNat_add]
        congr 1; omega
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs7, hs6_other .rax (by decide), hs5_other .rax (by decide), hs4_regs]; exact hrax
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7, hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; exact hrsp4
      have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
        intro g hg
        rw [hs7, hs6_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs5_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]
        exact hcs4 g hg
      obtain ⟨s_end, hfold_tail, hrun_tail, hend_live, hend_mem, hend_df, hend_rsp, hend_cs,
          hobs_rsp_tail, hacc_tail, hres_tail⟩ :=
        ih (idx + 1) acc s7 (by omega) hacc hs7_live hs7_rip hs7_mem hs7_df hs7_rdi hs7_rsi
          hs7_rcx hs7_r8 hs7_r9 hs7_r10 hs7_rax hs7_rsp hs7_cs
      have hpre_l : loopPreInstrs m a acc (rem + 1) idx =
          [i10, i11, i12, i13, i16, i17, i18] ++ loopPreInstrs m a acc rem (idx + 1) := by
        rw [loopPreInstrs_succ]; simp only [heq, ↓reduceIte]
      have hobs_pfx : observe s [i10, i11, i12, i13, i16, i17, i18] =
          [(s, i10), (s1, i11), (s2, i12), (s3, i13), (s4, i16), (s5, i17), (s6, i18)] := by
        simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      have hfold_pfx : ([i10, i11, i12, i13, i16, i17, i18] : List Instr).foldl (fun st i => X86.step i st) s = s7 := by
        simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hrun_pfx : Run e.fetch s
          ((observe s [i10, i11, i12, i13, i16, i17, i18]).map fun x => (x.1.rip, x.2)) s7 := by
        rw [hobs_pfx]; simp only [List.map]
        exact .step hlive hf10 (hs1_raw ▸ .step hs1_live hf11 (hs2_raw ▸ .step hs2_live hf12
          (hs3_raw ▸ .step hs3_live hf13 (hs4_raw ▸ .step hs4_live hf16 (hs5_raw ▸ .step hs5_live hf17
            (hs6_raw ▸ .step hs6_live hf18 (hs7_raw ▸ .nil s7)))))))
      have hacc16 : accessOf i16 s4 = [] := by simp [accessOf, dataAccesses, operandAccess, i16]
      have hacc17 : accessOf i17 s5 = [] := by simp [accessOf, dataAccesses, operandAccess, i17]
      have hacc18 : accessOf i18 s6 = [] := by simp [accessOf, dataAccesses, i18]
      have hobs_full : observe s (loopPreInstrs m a acc (rem + 1) idx) =
          observe s [i10, i11, i12, i13, i16, i17, i18] ++
          observe s7 (loopPreInstrs m a acc rem (idx + 1)) := by
        rw [hpre_l, observe_append, hfold_pfx]
      refine ⟨s_end, ?_, ?_, hend_live, hend_mem, hend_df, hend_rsp, hend_cs, ?_, ?_, ?_⟩
      · rw [hpre_l, List.foldl_append, hfold_pfx]; exact hfold_tail
      · rw [hobs_full, List.map_append]; exact Run.append hrun_pfx hrun_tail
      · intro z hz; rw [hobs_full, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [hobs_pfx] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hrsp1
          · exact hrsp2
          · exact hrsp3
          · exact hrsp4
          · rw [hs5_other .rsp (by decide)]; exact hrsp4
          · rw [hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; exact hrsp4
        · exact hobs_rsp_tail z hz
      · rw [hobs_full, accessList_append, hacc_tail, hobs_pfx]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc10, hacc11, hacc12, hacc13, hacc16, hacc17, hacc18]
        rw [loopAccesses_succ]
        simp only [heq, ↓reduceIte, List.nil_append, List.cons_append]
      · unfold withdrawnSumLoop; simp only [heq, ↓reduceIte]; exact hres_tail

/-! ### Top-Level Execution Simulation -/

private def finalStateCond (m : Lantern.Reference.Memory) (a : Args) (e_cpu f : Cpu) : Prop :=
  (buildersCount m a ≤ builderIndexVal m a →
    f.regs.get .rax = 0x1f#64 ∧ f.mem = e_cpu.mem) ∧
  (builderIndexVal m a < buildersCount m a →
    (expectedWithdrawn m a = .error .overflow → f.regs.get .rax = 4#64 ∧ f.mem = e_cpu.mem) ∧
    (∀ w, expectedWithdrawn m a = .ok w →
      f.regs.get .rax = 0#64 ∧
      f.mem = e_cpu.mem.writeSize .q (addr a.out)
        (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))))

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, idx + rem = withdrawalsCount m a →
      Fits a.withdrawals (withdrawalsBytes m a.withdrawals) →
      ∀ acc_d ∈ loopAccesses m a acc rem idx,
        acc_d.write = false →
        ∀ p ∈ acc_d.addresses, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ acc_d h; simp [loopAccesses] at h
  | succ rem ih =>
    intro idx acc hsum hfit_w acc_d h hwr p hp
    unfold loopAccesses at h
    have hidx_lt : idx < withdrawalsCount m a := by omega
    have hr_vi : ∀ q ∈ DataAccess.addresses ⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
        spec.readable m a q := by
      intro q hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hoff : 24 + idx * withdrawalStride + 8 + 8 ≤ withdrawalsBytes m a.withdrawals := by
        unfold withdrawalsBytes withdrawalStride withdrawalsCount listCount at *
        have hm := Nat.mul_le_mul_right 48 (by omega : idx + 1 ≤ u64At m (a.withdrawals + 16))
        omega
      have hw := within_withdrawals_field_add m a hfit_w hoff j hj
      exact Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw)))
    have hr_amt : ∀ q ∈ DataAccess.addresses ⟨false, addr (withdrawalAddr a idx + 40), 8⟩,
        spec.readable m a q := by
      intro q hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hoff : 24 + idx * withdrawalStride + 40 + 8 ≤ withdrawalsBytes m a.withdrawals := by
        unfold withdrawalsBytes withdrawalStride withdrawalsCount listCount at *
        have hm := Nat.mul_le_mul_right 48 (by omega : idx + 1 ≤ u64At m (a.withdrawals + 16))
        omega
      have hw := within_withdrawals_field_add m a hfit_w hoff j hj
      exact Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw)))
    split at h
    · split at h
      · rw [List.mem_append] at h
        rcases h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact hr_vi p hp
          · exact hr_amt p hp
        · exact ih (idx + 1) (acc + withdrawalAmount m a idx) (by omega) hfit_w acc_d h hwr p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hr_vi p hp
        · exact hr_amt p hp
    · rw [List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h] at hp; exact hr_vi p hp
      · exact ih (idx + 1) acc (by omega) hfit_w acc_d h hwr p hp

private theorem eval_ret (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (_hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (_hbound : e.bound = spec.stackBound .x86_64 m a)
    (s : Cpu) (off : Nat) (hoff : instrAt a.preset off = some iRet)
    (hlive : s.ms = none) (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hs_rsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs_ret_read : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hs_df : s.flags.df = false)
    (hs_cs : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) :
    ∃ f, f = X86.step iRet s ∧
      e.fetch s = some iRet ∧
      accessOf iRet s = [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      f.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      f.regs.get .rax = s.regs.get .rax ∧
      f.mem = s.mem := by
  have hsz := presetBytes_size a.preset
  have hfit_i : off + iRet.len ≤ (presetBytes a.preset).size := by
    rw [hsz]
    cases hp : a.preset <;> rw [hp] at hoff <;>
      · unfold instrAt at hoff
        split at hoff <;> simp at hoff ⊢ <;> decide
  have hf : e.fetch s = some iRet := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s off iRet
      hload_s hrip hoff hfit_i
  have hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [hs_rsp, hs_ret_read]
    exact hadm.returnCanonical
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step iRet s := ⟨_, rfl⟩
  have hf_eq : f = { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    rw [hf_raw]; dsimp only [iRet]
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
  have hf_acc : accessOf iRet s = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, iRet, hs_rsp]
  refine ⟨f, hf_raw, hf, hf_acc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq]; dsimp only; rw [hs_rsp, hs_ret_read]
  · rw [hf_eq]; dsimp only; rw [setReg_q_same, hs_rsp]
  · rw [hf_eq]; exact hs_df
  · intro g hg; rw [hf_eq]; dsimp only
    rw [setReg_q_ne _ _ _ _ (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]
    exact hs_cs g hg
  · rw [hf_eq]; dsimp only; rw [setReg_q_ne _ _ _ _ (by decide)]
  · rw [hf_eq]; rfl

private theorem eval_pre_init (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (heo : e.entryOffset = 0)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p) :
    ∃ s3,
      ([i0, i1 a.preset, i2] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s3 ∧
      Run e.fetch e.cpu ((observe e.cpu [i0, i1 a.preset, i2]).map fun x => (x.1.rip, x.2)) s3 ∧
      s3.ms = none ∧
      s3.mem = e.cpu.mem ∧
      s3.flags.df = false ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe e.cpu [i0, i1 a.preset, i2], z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe e.cpu [i0, i1 a.preset, i2]) =
        [⟨false, addr a.builderIndex, 8⟩, ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] ∧
      s3.regs.get .rdi = addr a.state ∧
      s3.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) ∧
      s3.regs.get .rdx = addr a.withdrawals ∧
      s3.regs.get .rcx = addr a.out ∧
      ((builderIndexVal m a < buildersCount m a → s3.rip = e.base + 0x0c#64) ∧
       (¬(builderIndexVal m a < buildersCount m a) → s3.rip = e.base + 0x5b#64)) := by
  have hsz := presetBytes_size a.preset
  have hst_fit := hent.2.1
  have hbi_fit := hent.2.2.2.2.2.2.1
  have hlive0 : e.cpu.ms = none := by simp [hadm.live]
  have hrip0 : e.cpu.rip = e.base + 0#64 := by simpa [heo] using hadm.pc
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have harg0 : e.cpu.regs.get .rdi = addr a.state := by simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.builderIndex := by simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have harg2 : e.cpu.regs.get .rdx = addr a.withdrawals := by simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have harg3 : e.cpu.regs.get .rcx = addr a.out := by simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList, sysvArgRegs] using hadm.argValues 3 (by simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList])
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0 rfl (by simp [i0, hsz])
  have hea0 : ({ base := some .rsi } : Ea).addr e.cpu (e.cpu.rip + 3#64) = addr a.builderIndex := by
    unfold Ea.addr Ea.offset; simp [harg1]
  have hread0 : e.cpu.mem.readSize .q (({ base := some .rsi } : Ea).addr e.cpu (e.cpu.rip + 3#64)) =
      BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hea0]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.builderIndex hmem0 hbi_fit
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rsi (BitVec.ofNat 64 (builderIndexVal m a)),
      rip := e.base + 3#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q e.cpu .rsi { base := some .rsi } 3 hlive0 rfl, hread0]
    have h3 : e.cpu.rip + BitVec.ofNat 64 3 = e.base + 3#64 := by rw [hrip0, BitVec.add_assoc]; bv_omega
    rw [h3]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1]
  have hs1_rdi : s1.regs.get .rdi = addr a.state := by rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide), harg0]
  have hs1_rsi : s1.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs1]; dsimp only; rw [regs_set_same]
  have hs1_rdx : s1.regs.get .rdx = addr a.withdrawals := by rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide), harg2]
  have hs1_rcx : s1.regs.get .rcx = addr a.out := by rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide), harg3]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (Ne.symm (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg))]
  have hf1 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 3 (i1 a.preset)
      hs1_load hs1_rip rfl (by simp [i1, hsz])
  have hcnt_fit : Fits (a.state + buildersCountOffset a.preset) 8 := by
    have hle := builders_count_offset_fits a.preset
    unfold Fits at hst_fit ⊢; omega
  have hea1 : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr s1 (s1.rip + 7#64) =
      addr (a.state + buildersCountOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs1_rdi]
    have h1 : a.state + buildersCountOffset a.preset < 2 ^ 64 := by unfold Fits at hcnt_fit; omega
    simpa using addr_add_nat a.state (buildersCountOffset a.preset) h1
  have hread1 : s1.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr s1 (s1.rip + 7#64)) =
      BitVec.ofNat 64 (buildersCount m a) := by
    rw [hea1, hs1_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + buildersCountOffset a.preset) hmem0 hcnt_fit
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      flags := Flags.sub .q (s1.getReg .q .rsi)
        (s1.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr s1 (s1.rip + 7#64))) s1.flags,
      rip := e.base + 0x0a#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_cmp_reg_mem_q s1 .rsi { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } 7 hs1_live rfl]
    have h0a : s1.rip + BitVec.ofNat 64 7 = e.base + 0x0a#64 := by rw [hs1_rip, BitVec.add_assoc]; bv_omega
    rw [h0a]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_rip : s2.rip = e.base + 0x0a#64 := by rw [hs2]
  have hs2_regs : s2.regs = s1.regs := by rw [hs2]
  have hf2 : e.fetch s2 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x0a i2
      hs2_load hs2_rip rfl (by simp [i2, hsz])
  have hcan5b : canonical (s2.rip + 2#64 + 0x4f#64) = true := by
    rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 0x5b (by rw [hsz]; decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      rip := if Cc.eval .ae s2.flags = true then s2.rip + 2#64 + 0x4f#64 else s2.rip + 2#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    exact step_jcc .ae 0x4f#64 (by simp [Live, hs2_live]) (fun _ => hcan5b)
  have hcc2 : Cc.eval .ae s2.flags = decide (buildersCount m a ≤ builderIndexVal m a) := by
    rw [hs2]; dsimp only
    rw [getReg_q, hs1_rsi, hread1, cc_ae_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold buildersCount builderIndexVal
    rw [Nat.mod_eq_of_lt (GetBuilderBalanceAfterWithdrawals.u64At_lt m (a.state + buildersCountOffset a.preset)),
      Nat.mod_eq_of_lt (GetBuilderBalanceAfterWithdrawals.u64At_lt m a.builderIndex)]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.builderIndex, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i0]; exact hea0
  have hacc1 : accessOf (i1 a.preset) s1 = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i1]
    exact hea1
  have hacc2 : accessOf i2 s2 = [] := by simp [accessOf, dataAccesses, i2]
  have hobs : observe e.cpu [i0, i1 a.preset, i2] = [(e.cpu, i0), (s1, i1 a.preset), (s2, i2)] := by
    simp [observe, ← hs1_raw, ← hs2_raw]
  have hfold : ([i0, i1 a.preset, i2] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s3 := by
    simp [← hs1_raw, ← hs2_raw, ← hs3_raw]
  refine ⟨s3, hfold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobs]; simp only [List.map]
    exact .step hlive0 hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸ .step hs2_live hf2 (hs3_raw ▸ .nil s3)))
  · rw [hs3]; exact hs2_live
  · rw [hs3]; exact hs2_mem
  · rw [hs3, hs2, hs1]; exact hdf0
  · rw [hs3, hs2_regs]; exact hs1_rsp
  · intro g hg; rw [hs3, hs2_regs]; exact hs1_cs g hg
  · intro z hz; rw [hobs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · rfl
    · exact hs1_rsp
    · rw [hs2_regs]; exact hs1_rsp
  · rw [hobs]; simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc0, hacc1, hacc2]; rfl
  · rw [hs3, hs2_regs]; exact hs1_rdi
  · rw [hs3, hs2_regs]; exact hs1_rsi
  · rw [hs3, hs2_regs]; exact hs1_rdx
  · rw [hs3, hs2_regs]; exact hs1_rcx
  · constructor
    · intro hlt
      have hff : Cc.eval .ae s2.flags = false := by
        rw [hcc2]; simp only [show ¬(buildersCount m a ≤ builderIndexVal m a) by omega, decide_false]
      rw [hs3, hff]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs2_rip, BitVec.add_assoc]; bv_omega
    · intro hge
      have htt : Cc.eval .ae s2.flags = true := by
        rw [hcc2]; simp only [show buildersCount m a ≤ builderIndexVal m a by omega, decide_true]
      rw [hs3, htt]; dsimp only
      simp only [↓reduceIte]
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega

private theorem eval_pre_body (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hlt : builderIndexVal m a < buildersCount m a)
    (s3 : Cpu) (hs3_live : s3.ms = none) (hs3_mem : s3.mem = e.cpu.mem)
    (hs3_rip : s3.rip = e.base + 0x0c#64) (hs3_df : s3.flags.df = false)
    (hs3_rdi : s3.regs.get .rdi = addr a.state)
    (hs3_rsi : s3.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a))
    (hs3_rdx : s3.regs.get .rdx = addr a.withdrawals)
    (hs3_rcx : s3.regs.get .rcx = addr a.out)
    (hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g) :
    ∃ s10,
      ([i3, i4 a.preset, i5, i6, i7, i8, i9] : List Instr).foldl (fun st i => X86.step i st) s3 = s10 ∧
      Run e.fetch s3 ((observe s3 [i3, i4 a.preset, i5, i6, i7, i8, i9]).map fun x => (x.1.rip, x.2)) s10 ∧
      s10.ms = none ∧ s10.mem = e.cpu.mem ∧ s10.rip = e.base + 0x29#64 ∧ s10.flags.df = false ∧
      s10.regs.get .rdi = addr a.state ∧
      s10.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) ∧
      s10.regs.get .rcx = addr a.out ∧
      s10.regs.get .r8 = BitVec.ofNat 64 (withdrawalsCount m a) ∧
      s10.regs.get .r9 = addr (withdrawalAddr a 0) ∧
      s10.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) ∧
      s10.regs.get .rax = 0#64 ∧
      s10.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s3 [i3, i4 a.preset, i5, i6, i7, i8, i9], z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s3 [i3, i4 a.preset, i5, i6, i7, i8, i9]) =
        [⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr (a.withdrawals + 16), 8⟩] := by
  have hsz := presetBytes_size a.preset
  have hst_fit := hent.2.1
  have hpart_fit := hent.2.2.2.2.1
  have hw_fit := hent.2.2.2.2.2.2.2.2.1
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: imul $0x60, %rsi, %r10
  have hf3 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x0c i3
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hst4 := step_imul_r10_rsi s3 hs3_live
  dsimp only at hst4
  rw [← hs4_raw] at hst4
  rcases hst4 with ⟨hs4_live, hs4_mem_eq, hs4_rip_eq, hs4_df_eq, hs4_r10_eq, hs4_other⟩
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem_eq, hs3_mem]
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
  have hs4_rip : s4.rip = e.base + 0x10#64 := by rw [hs4_rip_eq, hs3_rip, BitVec.add_assoc]; bv_omega
  have hidx_small : builderIndexVal m a < 2 ^ 63 := by
    have hmul : 96 * buildersCount m a ≤ 2 ^ 64 := by
      unfold Fits builderMemBytes at hpart_fit; omega
    omega
  have hs4_r10 : s4.regs.get .r10 = BitVec.ofNat 64 (builderIndexVal m a * builderMemBytes) := by
    rw [hs4_r10_eq, hs3_rsi]
    exact imulPair_q_of_small (builderIndexVal m a) builderMemBytes hidx_small (by unfold builderMemBytes; decide)
  -- i4: add buildersOffset(p)(%rdi), %r10
  have hf4 : e.fetch s4 = some (i4 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x10 (i4 a.preset)
      hs4_load hs4_rip rfl (by simp [i4, hsz])
  have hoff_fit : Fits (a.state + buildersOffset a.preset) 8 := by
    have hle := builders_offset_fits a.preset
    unfold Fits at hst_fit ⊢; omega
  have hs4_rdi : s4.regs.get .rdi = addr a.state := by rw [hs4_other .rdi (by decide)]; exact hs3_rdi
  have hea4 : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } : Ea).addr s4 (s4.rip + 7#64) =
      addr (a.state + buildersOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs4_rdi]
    have h1 : a.state + buildersOffset a.preset < 2 ^ 64 := by unfold Fits at hoff_fit; omega
    simpa using addr_add_nat a.state (buildersOffset a.preset) h1
  have hread4 : s4.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } : Ea).addr s4 (s4.rip + 7#64)) =
      BitVec.ofNat 64 (buildersPartOffset m a) := by
    rw [hea4, hs4_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + buildersOffset a.preset) hmem0 hoff_fit
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (i4 a.preset) s4 := ⟨_, rfl⟩
  have hst5 := step_add_reg_mem_q s4 .r10 { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) }
    7 hs4_live rfl
  dsimp only at hst5
  have hs5_raw' := hs5_raw
  dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs5_raw'
  rw [← hs5_raw'] at hst5
  rcases hst5 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, _, hs5_r10_eq, hs5_other⟩
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_eq, hs4_mem]
  have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
  have hs5_rip : s5.rip = e.base + 0x17#64 := by rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; bv_omega
  -- i5: add %rdi, %r10
  have hf5 : e.fetch s5 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x17 i5
      hs5_load hs5_rip rfl (by simp [i5, hsz])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hst6 := step_add_reg_reg_q s5 .r10 .rdi 3 hs5_live
  dsimp only at hst6
  have hs6_raw' := hs6_raw
  dsimp only [i5] at hs6_raw'
  rw [← hs6_raw'] at hst6
  rcases hst6 with ⟨hs6_live, hs6_mem_eq, hs6_rip_eq, hs6_df_eq, hs6_r10_eq, hs6_other⟩
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem_eq, hs5_mem]
  have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
  have hs6_rip : s6.rip = e.base + 0x1a#64 := by rw [hs6_rip_eq, hs5_rip, BitVec.add_assoc]; bv_omega
  have hs6_r10 : s6.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)) := by
    have hs5_rdi : s5.regs.get .rdi = addr a.state := by rw [hs5_other .rdi (by decide)]; exact hs4_rdi
    rw [hs6_r10_eq, hs5_r10_eq, hs5_rdi, hs4_r10, hread4]
    unfold builderAddr addr
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show builderIndexVal m a * builderMemBytes + buildersPartOffset m a + a.state =
          a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a from by
        rw [Nat.mul_comm builderMemBytes (builderIndexVal m a)]; omega]
  -- i6: bts $40, %rsi
  have hf6 : e.fetch s6 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 0x1a i6
      hs6_load hs6_rip rfl (by simp [i6, hsz])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i6 s6 := ⟨_, rfl⟩
  have hst7 := step_bts_rsi_40 s6 hs6_live
  dsimp only at hst7
  rw [← hs7_raw] at hst7
  rcases hst7 with ⟨hs7_live, hs7_mem_eq, hs7_rip_eq, hs7_df_eq, hs7_rsi_eq, hs7_other⟩
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem_eq, hs6_mem]
  have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
  have hs7_rip : s7.rip = e.base + 0x1f#64 := by rw [hs7_rip_eq, hs6_rip, BitVec.add_assoc]; bv_omega
  have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (namedValidatorIndex m a) := by
    have hs6_rsi : s6.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs6_other .rsi (by decide), hs5_other .rsi (by decide), hs4_other .rsi (by decide)]; exact hs3_rsi
    rw [hs7_rsi_eq, hs6_rsi]
    exact namedValidatorIndex_bitVec m a
  -- i7: mov 0x10(%rdx), %r8
  have hf7 : e.fetch s7 = some i7 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 0x1f i7
      hs7_load hs7_rip rfl (by simp [i7, hsz])
  have hs7_rdx : s7.regs.get .rdx = addr a.withdrawals := by
    rw [hs7_other .rdx (by decide), hs6_other .rdx (by decide), hs5_other .rdx (by decide),
      hs4_other .rdx (by decide)]; exact hs3_rdx
  have hwc_fit : Fits (a.withdrawals + 16) 8 := by
    unfold Fits at hw_fit ⊢; unfold withdrawalsBytes at hw_fit; omega
  have hea7 : ({ base := some .rdx, disp := 0x10#64 } : Ea).addr s7 (s7.rip + 4#64) =
      addr (a.withdrawals + 16) := by
    simp [Ea.addr, Ea.offset, hs7_rdx]
    have h1 : a.withdrawals + 16 < 2 ^ 64 := by unfold Fits at hwc_fit; omega
    simpa using addr_add_nat a.withdrawals 16 h1
  have hread7 : s7.mem.readSize .q (({ base := some .rdx, disp := 0x10#64 } : Ea).addr s7 (s7.rip + 4#64)) =
      BitVec.ofNat 64 (withdrawalsCount m a) := by
    rw [hea7, hs7_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.withdrawals + 16) hmem0 hwc_fit
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i7 s7 := ⟨_, rfl⟩
  have hs8 : s8 = { s7 with
      regs := s7.regs.set .r8 (BitVec.ofNat 64 (withdrawalsCount m a)),
      rip := e.base + 0x23#64 } := by
    rw [hs8_raw]; dsimp only [i7]
    rw [step_mov_reg_mem_q s7 .r8 { base := some .rdx, disp := 0x10#64 } 4 hs7_live rfl, hread7]
    have h23 : s7.rip + BitVec.ofNat 64 4 = e.base + 0x23#64 := by rw [hs7_rip, BitVec.add_assoc]; bv_omega
    rw [h23]
  have hs8_live : s8.ms = none := by rw [hs8]; exact hs7_live
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8]; exact hs7_mem
  have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
  have hs8_rip : s8.rip = e.base + 0x23#64 := by rw [hs8]
  -- i8: lea 0x18(%rdx), %r9
  have hf8 : e.fetch s8 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 0x23 i8
      hs8_load hs8_rip rfl (by simp [i8, hsz])
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i8 s8 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with
      regs := s8.regs.set .r9 (addr (withdrawalAddr a 0)),
      rip := e.base + 0x27#64 } := by
    rw [hs9_raw]; dsimp only [i8]
    rw [step_lea_q s8 .r9 { base := some .rdx, disp := 0x18#64 } 4 hs8_live rfl]
    have h27 : s8.rip + BitVec.ofNat 64 4 = e.base + 0x27#64 := by rw [hs8_rip, BitVec.add_assoc]; bv_omega
    have hlea : ({ base := some .rdx, disp := 0x18#64 } : Ea).offset s8 (e.base + 0x27#64) =
        addr (withdrawalAddr a 0) := by
      simp [Ea.offset]
      have hs8_rdx : s8.regs.get .rdx = addr a.withdrawals := by
        rw [hs8]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hs7_rdx
      rw [hs8_rdx]
      unfold withdrawalAddr addr
      rw [← BitVec.ofNat_add, show a.withdrawals + 24 + 0 * withdrawalStride = a.withdrawals + 24 from by simp]
    rw [h27, hlea]
  have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
  have hs9_load : bytesLoaded (presetBytes a.preset) e.base s9.mem := by rw [hs9_mem]; exact hload0
  have hs9_rip : s9.rip = e.base + 0x27#64 := by rw [hs9]
  -- i9: xor %eax, %eax
  have hf9 : e.fetch s9 = some i9 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 0x27 i9
      hs9_load hs9_rip rfl (by simp [i9, hsz])
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i9 s9 := ⟨_, rfl⟩
  have hst10 := step_xor_d_self s9 .rax 2 hs9_live
  dsimp only at hst10
  have hs10_raw' := hs10_raw
  dsimp only [i9] at hs10_raw'
  rw [← hs10_raw'] at hst10
  rcases hst10 with ⟨hs10_live, hs10_mem_eq, hs10_rip_eq, hs10_df_eq, hs10_rax_eq, hs10_other⟩
  have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_mem_eq, hs9_mem]
  have hs10_rip : s10.rip = e.base + 0x29#64 := by rw [hs10_rip_eq, hs9_rip, BitVec.add_assoc]; bv_omega
  have hs10_df : s10.flags.df = false := by
    rw [hs10_df_eq, hs9, hs8, hs7_df_eq, hs6_df_eq, hs5_df_eq, hs4_df_eq, hs3_df]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_other .rsp (by decide)]; exact hs3_rsp
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_other .rsp (by decide)]; exact hs4_rsp
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_other .rsp (by decide)]; exact hs5_rsp
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_other .rsp (by decide)]; exact hs6_rsp
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs8]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hs7_rsp
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs9]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hs8_rsp
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs10_other .rsp (by decide)]; exact hs9_rsp
  have hobs : observe s3 [i3, i4 a.preset, i5, i6, i7, i8, i9] =
      [(s3, i3), (s4, i4 a.preset), (s5, i5), (s6, i6), (s7, i7), (s8, i8), (s9, i9)] := by
    simp [observe, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
  have hfold : ([i3, i4 a.preset, i5, i6, i7, i8, i9] : List Instr).foldl (fun st i => X86.step i st) s3 = s10 := by
    simp [← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw]
  have hacc3 : accessOf i3 s3 = [] := by simp [accessOf, dataAccesses, operandAccess, i3]
  have hacc4 : accessOf (i4 a.preset) s4 = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i4]
    exact hea4
  have hacc5 : accessOf i5 s5 = [] := by simp [accessOf, dataAccesses, operandAccess, i5]
  have hacc6 : accessOf i6 s6 = [] := by simp [accessOf, dataAccesses, operandAccess, i6]
  have hacc7 : accessOf i7 s7 = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i7]
    exact hea7
  have hacc8 : accessOf i8 s8 = [] := by simp [accessOf, dataAccesses, i8]
  have hacc9 : accessOf i9 s9 = [] := by simp [accessOf, dataAccesses, operandAccess, i9]
  refine ⟨s10, hfold, ?_, hs10_live, hs10_mem, hs10_rip, hs10_df, ?_, ?_, ?_, ?_, ?_, ?_,
      hs10_rax_eq, hs10_rsp, ?_, ?_, ?_⟩
  · rw [hobs]; simp only [List.map]
    exact .step hs3_live hf3 (hs4_raw ▸ .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5
      (hs6_raw ▸ .step hs6_live hf6 (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸ .step hs8_live hf8
        (hs9_raw ▸ .step hs9_live hf9 (hs10_raw ▸ .nil s10)))))))
  · rw [hs10_other .rdi (by decide), hs9, regs_set_ne _ _ _ (by decide), hs8, regs_set_ne _ _ _ (by decide),
      hs7_other .rdi (by decide), hs6_other .rdi (by decide), hs5_other .rdi (by decide)]; exact hs4_rdi
  · rw [hs10_other .rsi (by decide), hs9, regs_set_ne _ _ _ (by decide), hs8, regs_set_ne _ _ _ (by decide)]; exact hs7_rsi
  · rw [hs10_other .rcx (by decide), hs9, regs_set_ne _ _ _ (by decide), hs8, regs_set_ne _ _ _ (by decide),
      hs7_other .rcx (by decide), hs6_other .rcx (by decide), hs5_other .rcx (by decide),
      hs4_other .rcx (by decide)]; exact hs3_rcx
  · rw [hs10_other .r8 (by decide), hs9, regs_set_ne _ _ _ (by decide), hs8]; dsimp only; rw [regs_set_same]
  · rw [hs10_other .r9 (by decide), hs9]; dsimp only; rw [regs_set_same]
  · rw [hs10_other .r10 (by decide), hs9, regs_set_ne _ _ _ (by decide), hs8, regs_set_ne _ _ _ (by decide),
      hs7_other .r10 (by decide)]; exact hs6_r10
  · intro g hg
    rw [hs10_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs9, regs_set_ne _ _ _ (Ne.symm (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)),
      hs8, regs_set_ne _ _ _ (Ne.symm (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)), hs7_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg),
      hs6_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs5_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg),
      hs4_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]
    exact hs3_cs g hg
  · intro z hz; rw [hobs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_rsp
    · exact hs4_rsp
    · exact hs5_rsp
    · exact hs6_rsp
    · exact hs7_rsp
    · exact hs8_rsp
    · exact hs9_rsp
  · rw [hobs]; simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9]; rfl

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hts97 : e.textSize = 97)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hlt : builderIndexVal m a < buildersCount m a)
    {w : Nat} (hw : expectedWithdrawn m a = .ok w)
    (sl : Cpu) (hsl_live : sl.ms = none) (hsl_rip : sl.rip = e.base + 0x43#64)
    (hsl_mem : sl.mem = e.cpu.mem) (hsl_df : sl.flags.df = false)
    (hsl_rcx : sl.regs.get .rcx = addr a.out)
    (hsl_r10 : sl.regs.get .r10 = addr (builderAddr m a (builderIndexVal m a)))
    (hsl_rax : sl.regs.get .rax = BitVec.ofNat 64 w)
    (hsl_rsp : sl.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsl_cs : ∀ g ∈ sysvCalleeSaved, sl.regs.get g = e.cpu.regs.get g) :
    ∃ st,
      (tailPreInstrs m a).foldl (fun st i => X86.step i st) sl = st ∧
      Run e.fetch sl ((observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)) st ∧
      st.ms = none ∧ st.rip = e.base + 0x54#64 ∧ st.flags.df = false ∧
      st.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe sl (tailPreInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe sl (tailPreInstrs m a)) =
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      st.regs.get .rax = 0#64 ∧
      st.mem = e.cpu.mem.writeSize .q (addr a.out)
        (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) := by
  have hsz := presetBytes_size a.preset
  have hpart_fit := hent.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.2.2.2.1
  have hsl_load : bytesLoaded (presetBytes a.preset) e.base sl.mem := by rw [hsl_mem]; exact hload0
  have hbal_fit : Fits (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 := by
    have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤
        builderMemBytes * buildersCount m a := by
      calc builderMemBytes * builderIndexVal m a + builderMemBytes
          = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
        _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
    unfold Fits builderAddr builderBalanceOffset builderMemBytes at *; omega
  -- i19: mov 0x48(%r10), %r8
  have hf19 : e.fetch sl = some i19 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sl 0x43 i19
      hsl_load hsl_rip rfl (by simp [i19, hsz])
  have hea19 : ({ base := some .r10, disp := 0x48#64 } : Ea).addr sl (sl.rip + 4#64) =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    simp [Ea.addr, Ea.offset, hsl_r10]
    have h1 : builderAddr m a (builderIndexVal m a) + 72 < 2 ^ 64 := by
      unfold Fits builderBalanceOffset at hbal_fit; omega
    simpa [builderBalanceOffset] using addr_add_nat (builderAddr m a (builderIndexVal m a)) 72 h1
  have hread19 : sl.mem.readSize .q (({ base := some .r10, disp := 0x48#64 } : Ea).addr sl (sl.rip + 4#64)) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hea19, hsl_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) hmem0 hbal_fit
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i19 sl := ⟨_, rfl⟩
  have hs1 : s1 = { sl with
      regs := sl.regs.set .r8 (BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a))),
      rip := e.base + 0x47#64 } := by
    rw [hs1_raw]; dsimp only [i19]
    rw [step_mov_reg_mem_q sl .r8 { base := some .r10, disp := 0x48#64 } 4 hsl_live rfl, hread19]
    have h47 : sl.rip + BitVec.ofNat 64 4 = e.base + 0x47#64 := by rw [hsl_rip, BitVec.add_assoc]; bv_omega
    rw [h47]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hsl_live
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hsl_mem
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hs1_rip : s1.rip = e.base + 0x47#64 := by rw [hs1]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hsl_rsp
  -- i20: sub %rax, %r8
  have hf20 : e.fetch s1 = some i20 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 0x47 i20
      hs1_load hs1_rip rfl (by simp [i20, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i20 s1 := ⟨_, rfl⟩
  have hst2 := step_sub_reg_reg_q s1 .r8 .rax 3 hs1_live
  dsimp only at hst2
  have hs2_raw' := hs2_raw
  dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs2_raw'
  rw [← hs2_raw'] at hst2
  rcases hst2 with ⟨hs2_live, hs2_mem_eq, hs2_rip_eq, hs2_df_eq, hs2_flags_eq, hs2_r8_eq, hs2_other⟩
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem_eq, hs1_mem]
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_rip : s2.rip = e.base + 0x4a#64 := by rw [hs2_rip_eq, hs1_rip, BitVec.add_assoc]; bv_omega
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_other .rsp (by decide)]; exact hs1_rsp
  have hw_lt : w < 2 ^ 64 := withdrawnSumLoop_lt (by decide) hw
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
  have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs1]; dsimp only; rw [regs_set_same]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 w := by
    rw [hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hsl_rax
  -- i21: jae +0x3
  have hf21 : e.fetch s2 = some i21 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 0x4a i21
      hs2_load hs2_rip rfl (by simp [i21, hsz])
  have hcan4f : canonical (s2.rip + 2#64 + 0x3#64) = true := by
    rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 0x4f (by rw [hsz]; decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i21 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      rip := if Cc.eval .ae s2.flags = true then s2.rip + 2#64 + 0x3#64 else s2.rip + 2#64 } := by
    rw [hs3_raw]; dsimp only [i21]
    exact step_jcc .ae 0x3#64 (by simp [Live, hs2_live]) (fun _ => hcan4f)
  have hcc21 : Cc.eval .ae s2.flags = decide (w ≤ builderBalance m a (builderIndexVal m a)) := by
    rw [hs2_flags_eq, getReg_q, getReg_q, hs1_r8, hs1_rax, cc_ae_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt]
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  have hs3_df : s3.flags.df = false := by rw [hs3, hs2_df_eq, hs1]; exact hsl_df
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3]; exact hs2_rsp
  have hs3_rcx : s3.regs.get .rcx = addr a.out := by
    rw [hs3, hs2_other .rcx (by decide), hs1]; dsimp only; rw [regs_set_ne _ _ _ (by decide)]; exact hsl_rcx
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg
    rw [hs3, hs2_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs1]; dsimp only
    rw [regs_set_ne _ _ _ (Ne.symm (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg))]; exact hsl_cs g hg
  have hacc19 : accessOf i19 sl =
      [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i19]
    exact hea19
  have hacc20 : accessOf i20 s1 = [] := by simp [accessOf, dataAccesses, operandAccess, i20]
  have hacc21 : accessOf i21 s2 = [] := by simp [accessOf, dataAccesses, i21]
  by_cases hle : w ≤ builderBalance m a (builderIndexVal m a)
  · -- w ≤ bal: jump over i22 to 0x4f
    have hs3_rip : s3.rip = e.base + 0x4f#64 := by
      rw [hs3, hcc21]; simp only [hle, decide_true, ite_true]
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; bv_omega
    have hs3_r8 : s3.regs.get .r8 =
        BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
      rw [hs3, hs2_r8_eq, hs1_r8, hs1_rax]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt]
      unfold saturatingSubNat
      by_cases hlt_w : w < builderBalance m a (builderIndexVal m a)
      · simp only [hlt_w, ↓reduceIte]
        have hdiff_lt : builderBalance m a (builderIndexVal m a) - w < 2 ^ 64 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt]
        rw [show (2 ^ 64 - w + builderBalance m a (builderIndexVal m a)) % 2 ^ 64 =
            builderBalance m a (builderIndexVal m a) - w from by omega]
      · have heqw : w = builderBalance m a (builderIndexVal m a) := by omega
        simp only [show ¬(w < builderBalance m a (builderIndexVal m a)) by omega, ↓reduceIte]
        rw [heqw, show (2 ^ 64 - builderBalance m a (builderIndexVal m a) +
            builderBalance m a (builderIndexVal m a)) % 2 ^ 64 = 0 from by
          rw [show 2 ^ 64 - builderBalance m a (builderIndexVal m a) +
              builderBalance m a (builderIndexVal m a) = 2 ^ 64 by omega]]
        decide
    have hf23 : e.fetch s3 = some i23 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x4f i23
        hs3_load hs3_rip rfl (by simp [i23, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i23 s3 := ⟨_, rfl⟩
    have hea23 : ({ base := some .rcx } : Ea).addr s3 (s3.rip + 3#64) = addr a.out := by
      unfold Ea.addr Ea.offset; simp [hs3_rcx]
    have hs4 : s4 = { s3 with
        mem := e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)),
        rip := e.base + 0x52#64 } := by
      rw [hs4_raw]; dsimp only [i23]
      rw [step_mov_mem_reg_q s3 { base := some .rcx } .r8 3 hs3_live rfl, hea23, hs3_mem, hs3_r8]
      have h52 : s3.rip + BitVec.ofNat 64 3 = e.base + 0x52#64 := by rw [hs3_rip, BitVec.add_assoc]; bv_omega
      rw [h52]
    have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
    have hs4_rip : s4.rip = e.base + 0x52#64 := by rw [hs4]
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by
      rw [hs4]; dsimp only
      apply bytesLoaded_of_writeSize_q hload0 hout_fit
      intro p hp
      have hp_w : spec.writable m a p := hp
      have hca := hadm.dataApart p hp_w
      simpa [code, hsz, hts97] using hca
    have hf24 : e.fetch s4 = some i24 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x52 i24
        hs4_load hs4_rip rfl (by simp [i24, hsz])
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i24 s4 := ⟨_, rfl⟩
    have hst5 := step_xor_d_self s4 .rax 2 hs4_live
    dsimp only at hst5
    have hs5_raw' := hs5_raw
    dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs5_raw'
    rw [← hs5_raw'] at hst5
    rcases hst5 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, hs5_rax_eq, hs5_other⟩
    have hacc23 : accessOf i23 s3 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i23, Ea.offset, hs3_rcx]
    have hacc24 : accessOf i24 s4 = [] := by simp [accessOf, dataAccesses, operandAccess, i24]
    have htail_eq : tailPreInstrs m a = [i19, i20, i21, i23, i24] := by
      unfold tailPreInstrs; rw [hw]; simp only [hle, ↓reduceIte]
    have hobs : observe sl [i19, i20, i21, i23, i24] =
        [(sl, i19), (s1, i20), (s2, i21), (s3, i23), (s4, i24)] := by
      simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
    have hfold : ([i19, i20, i21, i23, i24] : List Instr).foldl (fun st i => X86.step i st) sl = s5 := by
      simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4]; exact hs3_rsp
    refine ⟨s5, ?_, ?_, hs5_live, ?_, ?_, ?_, ?_, ?_, ?_, hs5_rax_eq, ?_⟩
    · rw [htail_eq]; exact hfold
    · rw [htail_eq, hobs]; simp only [List.map]
      exact .step hsl_live hf19 (hs1_raw ▸ .step hs1_live hf20 (hs2_raw ▸ .step hs2_live hf21
        (hs3_raw ▸ .step hs3_live hf23 (hs4_raw ▸ .step hs4_live hf24 (hs5_raw ▸ .nil s5)))))
    · rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; bv_omega
    · rw [hs5_df_eq, hs4]; exact hs3_df
    · rw [hs5_other .rsp (by decide)]; exact hs4_rsp
    · intro g hg; rw [hs5_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs4]; exact hs3_cs g hg
    · intro z hz; rw [htail_eq, hobs] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hsl_rsp
      · exact hs1_rsp
      · exact hs2_rsp
      · exact hs3_rsp
      · exact hs4_rsp
    · rw [htail_eq, hobs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc19, hacc20, hacc21, hacc23, hacc24]; rfl
    · rw [hs5_mem_eq, hs4]
  · -- bal < w: fall through to i22 (`xor %r8d, %r8d`), saturating result = 0
    have hs3_rip : s3.rip = e.base + 0x4c#64 := by
      rw [hs3, hcc21]; simp only [hle, decide_false, Bool.false_eq_true, ite_false]
      rw [hs2_rip, BitVec.add_assoc]; bv_omega
    have hf22 : e.fetch s3 = some i22 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x4c i22
        hs3_load hs3_rip rfl (by simp [i22, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i22 s3 := ⟨_, rfl⟩
    have hst4 := step_xor_d_self s3 .r8 3 hs3_live
    dsimp only at hst4
    have hs4_raw' := hs4_raw
    dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs4_raw'
    rw [← hs4_raw'] at hst4
    rcases hst4 with ⟨hs4_live, hs4_mem_eq, hs4_rip_eq, hs4_df_eq, hs4_r8_eq, hs4_other⟩
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem_eq, hs3_mem]
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
    have hs4_rip : s4.rip = e.base + 0x4f#64 := by rw [hs4_rip_eq, hs3_rip, BitVec.add_assoc]; bv_omega
    have hs4_df : s4.flags.df = false := by rw [hs4_df_eq, hs3_df]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_other .rsp (by decide)]; exact hs3_rsp
    have hs4_rcx : s4.regs.get .rcx = addr a.out := by rw [hs4_other .rcx (by decide)]; exact hs3_rcx
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hs4_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]; exact hs3_cs g hg
    have hf23 : e.fetch s4 = some i23 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 0x4f i23
        hs4_load hs4_rip rfl (by simp [i23, hsz])
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i23 s4 := ⟨_, rfl⟩
    have hea23 : ({ base := some .rcx } : Ea).addr s4 (s4.rip + 3#64) = addr a.out := by
      unfold Ea.addr Ea.offset; simp [hs4_rcx]
    have hsat0 : saturatingSubNat (builderBalance m a (builderIndexVal m a)) w = 0 := by
      unfold saturatingSubNat; simp only [show ¬(w < builderBalance m a (builderIndexVal m a)) by omega, ite_false]
    have hs5 : s5 = { s4 with
        mem := e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)),
        rip := e.base + 0x52#64 } := by
      rw [hs5_raw]; dsimp only [i23]
      rw [step_mov_mem_reg_q s4 { base := some .rcx } .r8 3 hs4_live rfl, hea23, hs4_mem, hs4_r8_eq, hsat0]
      have h52 : s4.rip + BitVec.ofNat 64 3 = e.base + 0x52#64 := by rw [hs4_rip, BitVec.add_assoc]; bv_omega
      rw [h52]
    have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
    have hs5_rip : s5.rip = e.base + 0x52#64 := by rw [hs5]
    have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by
      rw [hs5]; dsimp only
      apply bytesLoaded_of_writeSize_q hload0 hout_fit
      intro p hp
      have hp_w : spec.writable m a p := hp
      have hca := hadm.dataApart p hp_w
      simpa [code, hsz, hts97] using hca
    have hf24 : e.fetch s5 = some i24 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 0x52 i24
        hs5_load hs5_rip rfl (by simp [i24, hsz])
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i24 s5 := ⟨_, rfl⟩
    have hst6 := step_xor_d_self s5 .rax 2 hs5_live
    dsimp only at hst6
    have hs6_raw' := hs6_raw
    dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs6_raw'
    rw [← hs6_raw'] at hst6
    rcases hst6 with ⟨hs6_live, hs6_mem_eq, hs6_rip_eq, hs6_df_eq, hs6_rax_eq, hs6_other⟩
    have hacc22 : accessOf i22 s3 = [] := by simp [accessOf, dataAccesses, operandAccess, i22]
    have hacc23 : accessOf i23 s4 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i23, Ea.offset, hs4_rcx]
    have hacc24 : accessOf i24 s5 = [] := by simp [accessOf, dataAccesses, operandAccess, i24]
    have htail_eq : tailPreInstrs m a = [i19, i20, i21, i22, i23, i24] := by
      unfold tailPreInstrs; rw [hw]; simp only [hle, ↓reduceIte]
    have hobs : observe sl [i19, i20, i21, i22, i23, i24] =
        [(sl, i19), (s1, i20), (s2, i21), (s3, i22), (s4, i23), (s5, i24)] := by
      simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    have hfold : ([i19, i20, i21, i22, i23, i24] : List Instr).foldl (fun st i => X86.step i st) sl = s6 := by
      simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5]; exact hs4_rsp
    refine ⟨s6, ?_, ?_, hs6_live, ?_, ?_, ?_, ?_, ?_, ?_, hs6_rax_eq, ?_⟩
    · rw [htail_eq]; exact hfold
    · rw [htail_eq, hobs]; simp only [List.map]
      exact .step hsl_live hf19 (hs1_raw ▸ .step hs1_live hf20 (hs2_raw ▸ .step hs2_live hf21
        (hs3_raw ▸ .step hs3_live hf22 (hs4_raw ▸ .step hs4_live hf23 (hs5_raw ▸ .step hs5_live hf24
          (hs6_raw ▸ .nil s6))))))
    · rw [hs6_rip_eq, hs5_rip, BitVec.add_assoc]; bv_omega
    · rw [hs6_df_eq, hs5]; exact hs4_df
    · rw [hs6_other .rsp (by decide)]; exact hs5_rsp
    · intro g hg; rw [hs6_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg), hs5]; exact hs4_cs g hg
    · intro z hz; rw [htail_eq, hobs] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsl_rsp
      · exact hs1_rsp
      · exact hs2_rsp
      · exact hs3_rsp
      · exact hs4_rsp
      · exact hs5_rsp
    · rw [htail_eq, hobs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc19, hacc20, hacc21, hacc22, hacc23, hacc24]; rfl
    · rw [hs6_mem_eq, hs5]

private theorem eval_pkg_result (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hout_fit : Fits a.out 8)
    (f : Cpu) (trace : List (Val × Instr))
    (hf_res : finalStateCond m a e.cpu f) :
    spec.result m a (project e f trace).status (project e f trace).after := by
  refine spec_result_of_cases ?_ ?_ ?_
  · intro hge
    have h := hf_res.1 hge
    refine ⟨by simp only [project, h.1]; rfl, fun i hi => ?_⟩
    change f.mem.read (addr (a.out + i)) = m (addr (a.out + i))
    rw [h.2, hmem0]
  · intro hlt herr
    have h := (hf_res.2 hlt).1 herr
    refine ⟨by simp only [project, h.1]; rfl, fun i hi => ?_⟩
    change f.mem.read (addr (a.out + i)) = m (addr (a.out + i))
    rw [h.2, hmem0]
  · intro w hlt hw
    have h := (hf_res.2 hlt).2 w hw
    have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := GetBuilderBalanceAfterWithdrawals.u64At_lt m _
    have hsat_lt : saturatingSubNat (builderBalance m a (builderIndexVal m a)) w < 2 ^ 64 := by
      unfold saturatingSubNat; split <;> omega
    refine ⟨by simp only [project, h.1]; rfl, hsat_lt, ?_⟩
    change u64At (fun p => f.mem.read p) a.out =
      saturatingSubNat (builderBalance m a (builderIndexVal m a)) w
    rw [h.2]
    change readLE (e.cpu.mem.writeN (addr a.out)
      (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) 8).read a.out 8 = _
    rw [readLE_write8 e.cpu.mem a.out _ hout_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsat_lt]

private theorem eval_pkg (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (f : Cpu) (trace : List (Val × Instr))
    (hrun : Run e.fetch e.cpu trace f)
    (hcl : closes 0 trace = true)
    (hmap : trace.map Prod.snd = fullInstrs m a)
    (hacc : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp))
    (hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false)
    (hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64)
    (hf_df : f.flags.df = false)
    (hf_cs : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g)
    (hf_res : finalStateCond m a e.cpu f) :
    ∃ f' trace', Run e.fetch e.cpu trace' f' ∧ closes 0 trace' = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f' trace') ∧
      Returned e f' ∧
      (project e f' trace').reads =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f' trace').writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f' trace').calls = [] ∧
      (project e f' trace').effects = [] ∧
      (project e f' trace').steps = (fullInstrs m a).length := by
  have hstate_fit := hent.2.1
  have hpart_fit := hent.2.2.2.2.1
  have hbi_fit := hent.2.2.2.2.2.2.1
  have hw_fit := hent.2.2.2.2.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.2.2.2.1
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hproj_reads : (project e f trace).reads =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_writes : (project e f trace).writes =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_calls : (project e f trace).calls = [] := by
    simp only [project, hmap]
    exact calls_eq_nil_of_no_call e _ hnocall
  have hproj_steps : (project e f trace).steps = (fullInstrs m a).length := by
    simp [project, ← hmap]
  have hguar_result : spec.result m a (project e f trace).status (project e f trace).after :=
    eval_pkg_result e m a hmem0 hout_fit f trace hf_res
  have hguar_writes : ∀ p ∈ (project e f trace).writes, spec.writable m a p := by
    intro p hp
    rw [hproj_writes, List.mem_filter] at hp
    rcases hp with ⟨hp_flat, _⟩
    rw [List.mem_flatMap] at hp_flat
    rcases hp_flat with ⟨acc, hacc_mem, hp_acc⟩
    rw [List.mem_filter] at hacc_mem
    rcases hacc_mem with ⟨hacc_in, hacc_w⟩
    unfold fullAccesses at hacc_in
    by_cases hlt : builderIndexVal m a < buildersCount m a
    · simp only [hlt, ↓reduceIte, List.mem_append] at hacc_in
      rcases hacc_in with (h | hlp) | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> rw [h] at hacc_w <;> simp at hacc_w
      · have hwf_false : acc.write = false := by
          by_cases hw0 : acc.write = false
          · exact hw0
          · have hwt : acc.write = true := by cases hbw : acc.write <;> simp_all
            exfalso
            have hfalse : ∀ x ∈ loopAccesses m a 0 (withdrawalsCount m a) 0,
                (x : DataAccess).write = false := by
              have gen : ∀ rem idx ac x, x ∈ loopAccesses m a ac rem idx → x.write = false := by
                intro rem; induction rem with
                | zero => intro idx ac x hx; simp [loopAccesses] at hx
                | succ rem ih =>
                  intro idx ac x hx; unfold loopAccesses at hx
                  split at hx
                  · split at hx
                    · rw [List.mem_append] at hx
                      rcases hx with hx | hx
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl <;> rfl
                      · exact ih _ _ _ hx
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl <;> rfl
                  · rw [List.mem_append] at hx
                    rcases hx with hx | hx
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rw [hx]
                    · exact ih _ _ _ hx
              exact fun x hx => gen (withdrawalsCount m a) 0 0 x hx
            rw [hfalse acc hlp] at hwt; cases hwt
        rw [hwf_false] at hacc_w; simp at hacc_w
      · unfold tailAccesses at ht
        cases hEW : expectedWithdrawn m a with
        | error _ =>
          rw [hEW] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rw [ht] at hacc_w; simp at hacc_w
        | ok w =>
          rw [hEW] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1
          · rw [h1] at hacc_w; simp at hacc_w
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact within_out_add a hout_fit j hj
          · rw [h1] at hacc_w; simp at hacc_w
    · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with h | h | h <;> rw [h] at hacc_w <;> simp at hacc_w
  have hguar_reads : ∀ p ∈ (project e f trace).reads, spec.readable m a p := by
    intro p hp
    rw [hproj_reads, List.mem_filter] at hp
    rcases hp with ⟨hp_flat, hp_filt⟩
    have hnot_st : ¬stack e p := by
      intro hst; simp [hst] at hp_filt
    rw [List.mem_flatMap] at hp_flat
    rcases hp_flat with ⟨acc, hacc_mem, hp_acc⟩
    rw [List.mem_filter] at hacc_mem
    rcases hacc_mem with ⟨hacc_in, hacc_r⟩
    unfold fullAccesses at hacc_in
    by_cases hlt : builderIndexVal m a < buildersCount m a
    · simp only [hlt, ↓reduceIte, List.mem_append] at hacc_in
      rcases hacc_in with (h | hlp) | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inl (within_builder_idx_add a hbi_fit j hj)))
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_state_field_add a hstate_fit (builders_count_offset_fits a.preset) j hj)
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact Or.inl (within_state_field_add a hstate_fit (builders_offset_fits a.preset) j hj)
        · rw [h] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          have hoff : 16 + 8 ≤ withdrawalsBytes m a.withdrawals := by
            unfold withdrawalsBytes; omega
          exact Or.inr (Or.inr (Or.inr (within_withdrawals_field_add m a hw_fit hoff j hj)))
      · exact loopAccesses_reads_subset m a (withdrawalsCount m a) 0 0 (Nat.zero_add _) hw_fit
          acc hlp (by simpa using hacc_r) p hp_acc
      · unfold tailAccesses at ht
        cases hEW : expectedWithdrawn m a with
        | error _ =>
          rw [hEW] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rw [ht] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
        | ok w =>
          rw [hEW] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inl (within_builder_bal_add m a hpart_fit hlt j hj))
          · rw [h1] at hacc_r; simp at hacc_r
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
    · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with h | h | h
      · rw [h] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (Or.inl (within_builder_idx_add a hbi_fit j hj)))
      · rw [h] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact Or.inl (within_state_field_add a hstate_fit (builders_count_offset_fits a.preset) j hj)
      · rw [h] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      (project e f trace).after p = m p := by
    intro p hnw _ _
    change f.mem.read p = m p
    by_cases hlt : builderIndexVal m a < buildersCount m a
    · cases hw : expectedWithdrawn m a with
      | error e_err =>
        have he := withdrawnSumLoop_error_eq hw
        subst he
        have h := (hf_res.2 hlt).1 hw
        rw [h.2, hmem0 p]
      | ok w =>
        have h := (hf_res.2 hlt).2 w hw
        rw [h.2, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0 p]
    · have h := hf_res.1 (Nat.le_of_not_lt hlt)
      rw [h.2, hmem0 p]
  have hguar_stack : (project e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hconst : ∀ y ∈ observe e.cpu (fullInstrs m a),
        (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
      intro y hy
      rw [hobs_rsp y hy]
      have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    have hne_nil : observe e.cpu (fullInstrs m a) ≠ [] := by
      unfold fullInstrs preRetInstrs
      by_cases hlt : builderIndexVal m a < buildersCount m a <;> simp [hlt, observe]
    have hsu := stackUse_eq_of_const e (observe e.cpu (fullInstrs m a)) 8 hconst hne_nil
    simp only [project, hmap, hsu]
    change 8 ≤ 8
    exact Nat.le_refl 8
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) :=
    { result := hguar_result
      writes := fun p hp => Or.inl (hguar_writes p hp)
      reads := fun p hp => Or.inl (hguar_reads p hp)
      unchanged := hguar_unchanged
      rollback := fun _ p hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := by rw [hproj_calls]; simp
      stack := hguar_stack
      steps := by rw [hproj_steps]; exact fullInstrs_length_le m a
      effects := rfl }
  have hret : Returned e f := ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩
  exact ⟨f, trace, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e) (hvm : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = (fullInstrs m a).length := by
  rcases hvm with ⟨v, hv_mem, hv_p, hv_img⟩
  have hbs_eq : variantBytes v = presetBytes a.preset := variantBytes_eq hv_mem hv_p
  have hts97 : e.textSize = 97 := by
    rw [hv_img.1, hbs_eq, presetBytes_size]
  have hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base := by
    rw [hv_img.2.1, hbs_eq, hv_p]
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rw [hv_img.2.2.1, hbs_eq] at hl
    exact hl
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hsz := presetBytes_size a.preset
  obtain ⟨s3, hinit_fold, hinit_run, hs3_live, hs3_mem, hs3_df, hs3_rsp, hs3_cs,
      hinit_obs_rsp, hinit_acc, hs3_rdi, hs3_rsi, hs3_rdx, hs3_rcx, hs3_rip⟩ :=
    eval_pre_init e m a hent hadm hfetch hload0 hv_img.2.2.2.1 hmem0
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · have hs3_rip := hs3_rip.1 hlt
    obtain ⟨s10, hbody_fold, hbody_run, hs10_live, hs10_mem, hs10_rip, hs10_df,
        hs10_rdi, hs10_rsi, hs10_rcx, hs10_r8, hs10_r9, hs10_r10, hs10_rax, hs10_rsp, hs10_cs,
        hbody_obs_rsp, hbody_acc⟩ :=
      eval_pre_body e m a hent hfetch hload0 hmem0 hlt s3 hs3_live hs3_mem hs3_rip hs3_df
        hs3_rdi hs3_rsi hs3_rdx hs3_rcx hs3_rsp hs3_cs
    have hw_fit := hent.2.2.2.2.2.2.2.2.1
    obtain ⟨sl, hloop_fold, hloop_run, hsl_live, hsl_mem, hsl_df, hsl_rsp, hsl_cs,
        hloop_obs_rsp, hloop_acc, hsl_res⟩ :=
      loop_eval e m a hfetch hload0 hmem0 hw_fit (withdrawalsCount m a) 0 0 s10
        (Nat.zero_add _) (by decide) hs10_live hs10_rip hs10_mem hs10_df hs10_rdi hs10_rsi
        hs10_rcx hs10_r8 hs10_r9 hs10_r10 hs10_rax hs10_rsp hs10_cs
    have hpre_fold : ([i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] : List Instr).foldl
        (fun st i => X86.step i st) e.cpu = s10 := by
      rw [show [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] =
          [i0, i1 a.preset, i2] ++ [i3, i4 a.preset, i5, i6, i7, i8, i9] from rfl,
        List.foldl_append, hinit_fold]
      exact hbody_fold
    have hpre_run : Run e.fetch e.cpu
        ((observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9]).map fun x => (x.1.rip, x.2)) s10 := by
      rw [show [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] =
          [i0, i1 a.preset, i2] ++ [i3, i4 a.preset, i5, i6, i7, i8, i9] from rfl,
        observe_append, hinit_fold, List.map_append]
      exact Run.append hinit_run hbody_run
    have hpre_obs_rsp : ∀ z ∈ observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9],
        z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [show [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] =
          [i0, i1 a.preset, i2] ++ [i3, i4 a.preset, i5, i6, i7, i8, i9] from rfl,
        observe_append, hinit_fold, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hinit_obs_rsp z hz
      · exact hbody_obs_rsp z hz
    have hpre_acc : accessList (observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9]) =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr (a.withdrawals + 16), 8⟩] := by
      rw [show [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] =
          [i0, i1 a.preset, i2] ++ [i3, i4 a.preset, i5, i6, i7, i8, i9] from rfl,
        observe_append, hinit_fold, accessList_append, hinit_acc, hbody_acc]
      rfl
    let preTrace := (observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9]).map fun x => (x.1.rip, x.2)
    let loopTrace := (observe s10 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)
    cases hw : expectedWithdrawn m a with
    | error e_err =>
      have he := withdrawnSumLoop_error_eq hw
      subst he
      have hw_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .error .overflow := hw
      rw [hw_loop] at hsl_res
      rcases hsl_res with ⟨hsl_rip, hsl_rax⟩
      have hsl_load : bytesLoaded (presetBytes a.preset) e.base sl.mem := by rw [hsl_mem]; exact hload0
      have hsl_ret_read : sl.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hsl_mem]
      obtain ⟨f, hf_raw, hf_ret, hf_acc, hf_rip, hf_rsp, hf_df, hf_cs, hf_rax, hf_mem⟩ :=
        eval_ret e m a hfetch hload0 hadm hbound sl 0x5a (by cases a.preset <;> rfl)
          hsl_live hsl_rip hsl_load hsl_rsp hsl_ret_read hsl_df hsl_cs
      let trace := preTrace ++ loopTrace ++ [(sl.rip, iRet)]
      have hrun_full : Run e.fetch e.cpu trace f :=
        Run.append (Run.append hpre_run hloop_run) (.step hsl_live hf_ret (hf_raw ▸ .nil f))
      have hmap_pre_loop : (preTrace ++ loopTrace).map Prod.snd =
          [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
            loopPreInstrs m a 0 (withdrawalsCount m a) 0 := by
        simp only [preTrace, loopTrace, List.map_append, List.map_map, Function.comp_def]
        rw [observe_map_snd, observe_map_snd]
      have hmap_full : trace.map Prod.snd = fullInstrs m a := by
        simp only [trace, List.map_append, hmap_pre_loop, fullInstrs, preRetInstrs, hlt, ↓reduceIte,
          tailPreInstrs, hw]
        simp
      have hnc : ∀ p ∈ preTrace ++ loopTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
        intro p hp
        have hp2 : p.2 ∈ [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
            loopPreInstrs m a 0 (withdrawalsCount m a) 0 := by
          rw [← hmap_pre_loop]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        have hp3 : p.2 ∈ preRetInstrs m a := by
          simp only [preRetInstrs, hlt, ↓reduceIte, tailPreInstrs, hw, List.append_nil]; exact hp2
        have h := preRetInstrs_no_call_ret m a p.2 hp3
        exact ⟨h.2, h.1⟩
      have hcl : closes 0 trace = true := closes_append_ret hnc rfl
      have hobs_full : observe e.cpu (fullInstrs m a) =
          observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
          observe s10 (loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++
          [(sl, iRet)] := by
        have hfi : fullInstrs m a =
            ([i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
              loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++ [iRet] := by
          simp [fullInstrs, preRetInstrs, hlt, tailPreInstrs, hw]
        rw [hfi, observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, hloop_fold]
        rfl
      have hacc_full : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full, accessList_append, accessList_append, hpre_acc, hloop_acc]
        have hacc_ret : accessList [(sl, iRet)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
          simpa [accessList] using hf_acc
        rw [hacc_ret]; simp [fullAccesses, hlt, tailAccesses, hw]
      have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
        intro y hy
        rw [hobs_full, List.mem_append, List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · have hm := observe_mem_snd hy
          exact (preRetInstrs_no_call_ret m a y.snd (by
            unfold preRetInstrs; simp only [hlt, ↓reduceIte, List.mem_append]
            exact Or.inl (Or.inl hm))).2
        · have hm := observe_mem_snd hy
          exact (loopPreInstrs_no_call_ret m a (withdrawalsCount m a) 0 0 y.snd hm).2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; rfl
      have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        rw [hobs_full, List.mem_append, List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · exact hpre_obs_rsp z hz
        · exact hloop_obs_rsp z hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rw [hz]; exact hsl_rsp
      have hf_res : finalStateCond m a e.cpu f := by
        refine ⟨fun hge => absurd hlt (Nat.not_lt_of_le hge), fun _ => ⟨fun _ => ?_, fun w' hw' => by rw [hw] at hw'; cases hw'⟩⟩
        exact ⟨by rw [hf_rax, hsl_rax], by rw [hf_mem, hsl_mem]⟩
      exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
        hf_rip hf_rsp hf_df hf_cs hf_res
    | ok w =>
      have hw_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .ok w := hw
      rw [hw_loop] at hsl_res
      rcases hsl_res with ⟨hsl_rip, _, _, hsl_rcx, hsl_r10, hsl_rax⟩
      obtain ⟨st, htail_fold, htail_run, hst_live, hst_rip, hst_df, hst_rsp, hst_cs, htail_obs_rsp,
          htail_acc, hst_rax, hst_mem⟩ :=
        eval_tail e m a hent hadm hts97 hfetch hload0 hmem0 hlt hw sl hsl_live hsl_rip hsl_mem hsl_df
          hsl_rcx hsl_r10 hsl_rax hsl_rsp hsl_cs
      have hst_load : bytesLoaded (presetBytes a.preset) e.base st.mem := by
        rw [hst_mem]
        apply bytesLoaded_of_writeSize_q hload0 hent.2.2.2.2.2.2.2.2.2.2.1
        intro p hp
        have hca := hadm.dataApart p hp
        simpa [code, hsz, hts97] using hca
      have hst_ret_read : st.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hst_mem]
        exact readSize_q_writeSize_q_rsp e.cpu.mem e m a a.out _ hent.2.2.2.2.2.2.2.2.2.2.1
          hbound hadm.stackFits hadm.stackApart (fun _ hp => hp)
      obtain ⟨f, hf_raw, hf_ret, hf_acc, hf_rip, hf_rsp, hf_df, hf_cs, hf_rax, hf_mem⟩ :=
        eval_ret e m a hfetch hload0 hadm hbound st 0x54 (by cases a.preset <;> rfl)
          hst_live hst_rip hst_load hst_rsp hst_ret_read hst_df hst_cs
      let tailTrace := (observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)
      let trace := preTrace ++ loopTrace ++ tailTrace ++ [(st.rip, iRet)]
      have hrun_full : Run e.fetch e.cpu trace f :=
        Run.append (Run.append (Run.append hpre_run hloop_run) htail_run)
          (.step hst_live hf_ret (hf_raw ▸ .nil f))
      have hmap_pre_loop_tail : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = preRetInstrs m a := by
        simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def,
          observe_map_snd, preRetInstrs, hlt, ↓reduceIte]
      have hmap_full : trace.map Prod.snd = fullInstrs m a := by
        simp only [trace, List.map_append, hmap_pre_loop_tail, fullInstrs]
        simp
      have hnc : ∀ p ∈ preTrace ++ loopTrace ++ tailTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
        intro p hp
        have hp2 : p.2 ∈ preRetInstrs m a := by
          rw [← hmap_pre_loop_tail]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        have h := preRetInstrs_no_call_ret m a p.2 hp2
        exact ⟨h.2, h.1⟩
      have hcl : closes 0 trace = true := closes_append_ret hnc rfl
      have hobs_full : observe e.cpu (fullInstrs m a) =
          observe e.cpu [i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
          observe s10 (loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++
          observe sl (tailPreInstrs m a) ++
          [(st, iRet)] := by
        have hfi : fullInstrs m a =
            (([i0, i1 a.preset, i2, i3, i4 a.preset, i5, i6, i7, i8, i9] ++
              loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++ tailPreInstrs m a) ++ [iRet] := by
          simp [fullInstrs, preRetInstrs, hlt]
        rw [hfi, observe_append, observe_append, observe_append, hpre_fold, List.foldl_append,
          hpre_fold, hloop_fold, List.foldl_append, List.foldl_append, hpre_fold, hloop_fold, htail_fold]
        rfl
      have hacc_full : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp) := by
        rw [hobs_full, accessList_append, accessList_append, accessList_append,
          hpre_acc, hloop_acc, htail_acc]
        have hacc_ret : accessList [(st, iRet)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
          simpa [accessList] using hf_acc
        rw [hacc_ret]; simp [fullAccesses, hlt, tailAccesses, hw]
      have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
        intro y hy
        rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hy
        rcases hy with ((hy | hy) | hy) | hy
        · have hm := observe_mem_snd hy
          exact (preRetInstrs_no_call_ret m a y.snd (by
            unfold preRetInstrs; simp only [hlt, ↓reduceIte, List.mem_append]
            exact Or.inl (Or.inl hm))).2
        · have hm := observe_mem_snd hy
          exact (loopPreInstrs_no_call_ret m a (withdrawalsCount m a) 0 0 y.snd hm).2
        · exact (preRetInstrs_no_call_ret m a y.snd (by
            unfold preRetInstrs; simp only [hlt, ↓reduceIte, List.mem_append]
            exact Or.inr (observe_mem_snd hy))).2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; rfl
      have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hz
        rcases hz with ((hz | hz) | hz) | hz
        · exact hpre_obs_rsp z hz
        · exact hloop_obs_rsp z hz
        · exact htail_obs_rsp z hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rw [hz]; exact hst_rsp
      have hf_res : finalStateCond m a e.cpu f := by
        refine ⟨fun hge => absurd hlt (Nat.not_lt_of_le hge), fun _ => ?_⟩
        refine ⟨(fun herr => by rw [hw] at herr; cases herr), (fun w' hw' => ?_)⟩
        rw [hw] at hw'; cases hw'
        exact ⟨by rw [hf_rax, hst_rax], by rw [hf_mem, hst_mem]⟩
      exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
        hf_rip hf_rsp hf_df hf_cs hf_res
  · -- Invalid builder index branch (`buildersCount ≤ builderIndexVal`): jump to 0x5b (`i28`)
    have hs3_rip := hs3_rip.2 hlt
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    have hf28 : e.fetch s3 = some i28 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 0x5b i28
        hs3_load hs3_rip rfl (by simp [i28, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i28 s3 := ⟨_, rfl⟩
    have hst4 := step_mov_reg_imm_d s3 .rax 0x1f#64 5 hs3_live
    dsimp only at hst4
    have hs4_raw' := hs4_raw
    dsimp only [i3, i4, i6, i14, i16, i17, i26, i20, i22, i24, i28] at hs4_raw'
    rw [← hs4_raw'] at hst4
    rcases hst4 with ⟨hs4_live, hs4_mem_eq, hs4_rip_eq, hs4_flags_eq, hs4_rax_eq, hs4_other⟩
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem_eq, hs3_mem]
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
    have hs4_rip : s4.rip = e.base + 0x60#64 := by rw [hs4_rip_eq, hs3_rip, BitVec.add_assoc]; bv_omega
    have hs4_df : s4.flags.df = false := by rw [hs4_flags_eq]; exact hs3_df
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_other .rsp (by decide)]; exact hs3_rsp
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hs4_other g (sysvCalleeSaved_ne (by simp [sysvCalleeSaved]) hg)]; exact hs3_cs g hg
    have hs4_ret_read : s4.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs4_mem]
    obtain ⟨f, hf_raw, hf_ret, hf_acc, hf_rip, hf_rsp, hf_df, hf_cs, hf_rax, hf_mem⟩ :=
      eval_ret e m a hfetch hload0 hadm hbound s4 0x60 (by cases a.preset <;> rfl)
        hs4_live hs4_rip hs4_load hs4_rsp hs4_ret_read hs4_df hs4_cs
    let trace := (observe e.cpu [i0, i1 a.preset, i2]).map (fun x => (x.1.rip, x.2)) ++ [(s3.rip, i28), (s4.rip, iRet)]
    have htail_run : Run e.fetch s3 [(s3.rip, i28), (s4.rip, iRet)] f :=
      Run.step hs3_live hf28 (by rw [← hs4_raw]; exact Run.step hs4_live hf_ret (by rw [← hf_raw]; exact Run.nil f))
    have hrun_full : Run e.fetch e.cpu trace f :=
      Run.append hinit_run htail_run
    have hmap_pre : ((observe e.cpu [i0, i1 a.preset, i2]).map (fun x => (x.1.rip, x.2)) ++ [(s3.rip, i28)]).map Prod.snd =
        preRetInstrs m a := by
      simp only [List.map_append, List.map_map, Function.comp_def, observe_map_snd, preRetInstrs, hlt, ↓reduceIte]
      simp
    have hmap_full : trace.map Prod.snd = fullInstrs m a := by
      simp only [trace, List.map_append, List.map_map, Function.comp_def, observe_map_snd,
        fullInstrs, preRetInstrs, hlt, ↓reduceIte]
      simp
    have hnc : ∀ p ∈ (observe e.cpu [i0, i1 a.preset, i2]).map (fun x => (x.1.rip, x.2)) ++ [(s3.rip, i28)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      have hp2 : p.2 ∈ preRetInstrs m a := by rw [← hmap_pre]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have h := preRetInstrs_no_call_ret m a p.2 hp2
      exact ⟨h.2, h.1⟩
    have hcl : closes 0 trace = true := by
      have htr : trace = ((observe e.cpu [i0, i1 a.preset, i2]).map (fun x => (x.1.rip, x.2)) ++ [(s3.rip, i28)]) ++ [(s4.rip, iRet)] := by
        simp [trace, List.append_assoc]
      rw [htr]
      exact closes_append_ret hnc rfl
    have hobs_full : observe e.cpu (fullInstrs m a) =
        observe e.cpu [i0, i1 a.preset, i2] ++ [(s3, i28), (s4, iRet)] := by
      have hfi : fullInstrs m a = [i0, i1 a.preset, i2] ++ [i28, iRet] := by
        simp [fullInstrs, preRetInstrs, hlt]
      rw [hfi, observe_append, hinit_fold]
      simp [observe, ← hs4_raw]
    have hacc28 : accessOf i28 s3 = [] := by simp [accessOf, dataAccesses, operandAccess, i28]
    have hacc_full : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full, accessList_append, hinit_acc]
      have hacc_tail : accessList [(s3, i28), (s4, iRet)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc28]
        simpa using hf_acc
      rw [hacc_tail]; simp [fullAccesses, hlt]
    have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
      intro y hy
      rw [hobs_full, List.mem_append] at hy
      rcases hy with hy | hy
      · exact (preRetInstrs_no_call_ret m a y.snd (by
          unfold preRetInstrs; simp only [hlt, ↓reduceIte]
          have hm := observe_mem_snd hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with h | h | h <;> simp [h])).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
    have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [hobs_full, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hinit_obs_rsp z hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hs3_rsp
        · exact hs4_rsp
    have hf_res : finalStateCond m a e.cpu f := by
      refine ⟨fun _ => ⟨?_, by rw [hf_mem, hs4_mem]⟩, fun hlt' => absurd hlt' hlt⟩
      rw [hf_rax, hs4_rax_eq]; rfl
    exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
      hf_rip hf_rsp hf_df hf_cs hf_res

/-! ### Top-Level Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hvm hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩
    ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨f1', tr1', hr1', hc1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hvm1 hadm1 hb1
  obtain ⟨f2', tr2', hr2', hc2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hvm2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hr1 hc1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hr2 hc2 hr2' hc2'
  dsimp only [machine, Lantern.Proofs.X86_64.Contract.machine] at *
  have hfit_st := hent1.2.1
  have hfit_part := hent1.2.2.2.2.1
  have hfit_bi := hent1.2.2.2.2.2.2.1
  have hfit_w := hent1.2.2.2.2.2.2.2.2.1
  have hbi_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inr (Or.inr (Or.inl (within_builder_idx_add a hfit_bi j hj)))) (fun h => h)
  have hbc_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj)) (fun h => h)
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hstack_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p; simp [stack, stackLow, hpub.2.2.2.1, hrsp_eq]
  have hcode_eq : ∀ p, code e₁ p ↔ code e₂ p := by
    intro p; simp [code, hpub.1, hpub.2.1]

  have hfull_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) = fullAccesses m₂ a (e₂.cpu.regs.get .rsp) ∧
      fullInstrs m₁ a = fullInstrs m₂ a := by
    by_cases hlt : builderIndexVal m₁ a < buildersCount m₁ a
    · have hlt2 : builderIndexVal m₂ a < buildersCount m₂ a := by rwa [← hbi_eq, ← hbc_eq]
      have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
        unfold withdrawalsCount listCount
        apply u64At_eq_of_agree; intro j hj
        have hoff : 16 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by unfold withdrawalsBytes; omega
        exact hnonsec _ (Or.inr (Or.inr (Or.inr (within_withdrawals_field_add m₁ a hfit_w hoff j hj)))) (fun h => h)
      have hvi_eq : ∀ k < withdrawalsCount m₁ a, withdrawalValidatorIndex m₁ a k = withdrawalValidatorIndex m₂ a k := by
        intro k hk
        apply u64At_eq_of_agree; intro j hj
        have hoff : 24 + k * withdrawalStride + 8 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by
          unfold withdrawalsBytes withdrawalStride withdrawalsCount listCount at *
          have hm := Nat.mul_le_mul_right 48 (by omega : k + 1 ≤ u64At m₁ (a.withdrawals + 16))
          omega
        have hw := within_withdrawals_field_add m₁ a hfit_w hoff j hj
        exact hnonsec _ (Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw)))) (fun h => h)
      have hamt_eq : ∀ k < withdrawalsCount m₁ a, withdrawalAmount m₁ a k = withdrawalAmount m₂ a k := by
        intro k hk
        apply u64At_eq_of_agree; intro j hj
        have hoff : 24 + k * withdrawalStride + 40 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by
          unfold withdrawalsBytes withdrawalStride withdrawalsCount listCount at *
          have hm := Nat.mul_le_mul_right 48 (by omega : k + 1 ≤ u64At m₁ (a.withdrawals + 16))
          omega
        have hw := within_withdrawals_field_add m₁ a hfit_w hoff j hj
        exact hnonsec _ (Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw)))) (fun h => h)
      have hni_eq : namedValidatorIndex m₁ a = namedValidatorIndex m₂ a := by
        unfold namedValidatorIndex; rw [hbi_eq]
      have hbp_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
        apply u64At_eq_of_agree; intro j hj
        exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj)) (fun h => h)
      have hba_eq : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
        unfold builderAddr; rw [hbp_eq, hbi_eq]
      have hbb_eq : builderBalance m₁ a (builderIndexVal m₁ a) = builderBalance m₂ a (builderIndexVal m₂ a) := by
        unfold builderBalance; rw [← hba_eq]
        apply u64At_eq_of_agree; intro j hj
        exact hnonsec _ (Or.inr (Or.inl (within_builder_bal_add m₁ a hfit_part hlt j hj))) (fun h => h)
      have hloop_eq : ∀ rem idx acc, idx + rem = withdrawalsCount m₁ a →
          withdrawnSumLoop m₁ a acc rem idx = withdrawnSumLoop m₂ a acc rem idx ∧
          loopPreInstrs m₁ a acc rem idx = loopPreInstrs m₂ a acc rem idx ∧
          loopAccesses m₁ a acc rem idx = loopAccesses m₂ a acc rem idx := by
        intro rem; induction rem with
        | zero => intro idx acc _; exact ⟨rfl, rfl, rfl⟩
        | succ rem ih =>
          intro idx acc hsum
          have hidx_k : idx < withdrawalsCount m₁ a := by omega
          unfold withdrawnSumLoop loopPreInstrs loopAccesses
          rw [hvi_eq idx hidx_k, hni_eq, hamt_eq idx hidx_k]
          by_cases h1 : withdrawalValidatorIndex m₂ a idx = namedValidatorIndex m₂ a
          · simp only [h1, ↓reduceIte]
            by_cases h2 : acc + withdrawalAmount m₂ a idx < 2 ^ 64
            · simp only [h2, ↓reduceIte]
              have hih1 := ih (idx + 1) (acc + withdrawalAmount m₂ a idx) (by omega)
              exact ⟨hih1.1, by rw [hih1.2.1], by rw [hih1.2.2]⟩
            · simp only [h2, ↓reduceIte, and_self]
          · simp only [h1, ↓reduceIte]
            have hih2 := ih (idx + 1) acc (by omega)
            exact ⟨hih2.1, by rw [hih2.2.1], by rw [hih2.2.2]⟩
      have hloop0 := hloop_eq (withdrawalsCount m₁ a) 0 0 (Nat.zero_add _)
      have hexp_eq : expectedWithdrawn m₁ a = expectedWithdrawn m₂ a := by
        unfold expectedWithdrawn; rw [← hwc_eq]; exact hloop0.1
      have hli_eq : loopPreInstrs m₁ a 0 (withdrawalsCount m₁ a) 0 =
          loopPreInstrs m₂ a 0 (withdrawalsCount m₂ a) 0 := by rw [← hwc_eq]; exact hloop0.2.1
      have hla_eq : loopAccesses m₁ a 0 (withdrawalsCount m₁ a) 0 =
          loopAccesses m₂ a 0 (withdrawalsCount m₂ a) 0 := by rw [← hwc_eq]; exact hloop0.2.2
      have hti_eq : tailPreInstrs m₁ a = tailPreInstrs m₂ a := by
        unfold tailPreInstrs; rw [hexp_eq, hbb_eq]
      have hta_eq : tailAccesses m₁ a (e₁.cpu.regs.get .rsp) = tailAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
        unfold tailAccesses; rw [hexp_eq, hba_eq, hrsp_eq]
      refine ⟨?_, ?_⟩
      · unfold fullAccesses; simp only [hlt, hlt2, ↓reduceIte, hla_eq, hta_eq]
      · unfold fullInstrs preRetInstrs; simp only [hlt, hlt2, ↓reduceIte, hli_eq, hti_eq]
    · have hlt2 : ¬(builderIndexVal m₂ a < buildersCount m₂ a) := by rwa [← hbi_eq, ← hbc_eq]
      refine ⟨?_, ?_⟩
      · unfold fullAccesses; simp only [hlt, hlt2, ↓reduceIte, hrsp_eq]
      · unfold fullInstrs preRetInstrs; simp only [hlt, hlt2, ↓reduceIte]
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2,
    hfull_eq.1, hfull_eq.2]
  refine ⟨List.filter_congr (fun p _ => ?_), List.filter_congr (fun p _ => ?_), rfl, rfl, rfl⟩ <;>
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hstack_eq p, hcode_eq p]

@[reducible] private def nvBase : Val := 0x10000#64
@[reducible] private def nvRsp : Val := 0x20008#64
@[reducible] private def nvArgs : Args := ⟨.minimal, 0x100000, 0x400000, 0x410000, 0x420000⟩
private def nvMem0 : Mem := mkCodeMem nvBase bytes1
@[reducible] private def nvMem : Mem := nvMem0.writeSize .q (addr (nvArgs.state + buildersOffset .minimal)) 0x2988#64

private theorem nv_hload0 : bytesLoaded bytes1 nvBase nvMem0 :=
  mkCodeMem_bytesLoaded nvBase bytes1 (by unfold nvBase; decide) (by unfold nvBase; decide)

private theorem nv_hmk_outside : ∀ p, (∀ k : Fin bytes1.size, p ≠ nvBase + BitVec.ofNat 64 k.val) →
    nvMem0.read p = 0#8 := by
  intro p hp
  dsimp only [nvMem0, mkCodeMem, Mem.read]
  have hnone : ((List.finRange bytes1.size).map fun i =>
      (nvBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes1[i.val].toNat)).find? (fun x => x.1 == p) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_finRange] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp only [beq_iff_eq]
    exact Ne.symm (hp k)
  rw [hnone]; rfl

private theorem nv_hload : bytesLoaded bytes1 nvBase nvMem := by
  apply bytesLoaded_of_writeSize_q nv_hload0 (by unfold Fits nvArgs buildersOffset; decide)
  intro p hp
  unfold Within nvArgs buildersOffset at hp
  have hp1 : (nvArgs.state + 0x2978) % 2 ^ 64 = nvArgs.state + 0x2978 := by decide
  change nvArgs.state + 0x2978 ≤ p.toNat ∧ p.toNat < nvArgs.state + 0x2978 + 8 at hp
  change ¬(p - 0x10000#64).toNat < 97
  bv_omega

private theorem nv_zero_region (addr0 : Nat) (hlo : 0x100000 ≤ addr0) (hhi : addr0 + 8 ≤ 0x500000)
    (hnotc : ∀ j < 8, ¬Within 0x10000 97 (addr addr0 + BitVec.ofNat 64 j))
    (hnotw : ∀ j < 8, ¬Within (nvArgs.state + buildersOffset .minimal) 8 (addr addr0 + BitVec.ofNat 64 j)) :
    u64At nvMem.read addr0 = 0 := by
  have hm0 : ∀ j < 8, nvMem.read (addr addr0 + BitVec.ofNat 64 j) = 0#8 := by
    intro j hj
    rw [writeSize_q_unchanged nvMem0 (nvArgs.state + buildersOffset .minimal) 0x2988#64
      (by unfold Fits nvArgs buildersOffset; decide) _ (hnotw j hj)]
    apply nv_hmk_outside
    intro k heq
    apply hnotc j hj
    rw [heq]
    have hk : k.val < 97 := k.isLt
    unfold Within
    have h1 : 0x10000 + k.val < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      Nat.mod_eq_of_lt h1]
    omega
  exact readLE_eq_zero_of_all_zero nvMem.read addr0 (by omega) hm0

private theorem nv_part_off : buildersPartOffset nvMem.read nvArgs = 0x2988 := by
  unfold buildersPartOffset u64At
  change readLE (nvMem0.writeN (addr (nvArgs.state + buildersOffset .minimal)) 0x2988#64 8).read
    (nvArgs.state + buildersOffset .minimal) 8 = 0x2988
  rw [readLE_write8 nvMem0 _ _ (by unfold Fits nvArgs buildersOffset; decide), BitVec.toNat_ofNat]

private theorem nv_part_cnt : buildersCount nvMem.read nvArgs = 0 := by
  refine nv_zero_region (nvArgs.state + buildersCountOffset .minimal)
    (by decide) (by decide) ?_ ?_ <;>
  · intro j hj
    rw [addr_add_nat _ j (by dsimp only [nvArgs, buildersCountOffset, buildersOffset]; omega)]
    unfold Within addr
    dsimp only [nvArgs, buildersCountOffset, buildersOffset]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem nv_wc0 : withdrawalsCount nvMem.read nvArgs = 0 := by
  refine nv_zero_region (nvArgs.withdrawals + 16)
    (by decide) (by decide) ?_ ?_ <;>
  · intro j hj
    rw [addr_add_nat _ j (by dsimp only [nvArgs]; omega)]
    unfold Within addr
    dsimp only [nvArgs, buildersOffset]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem nv_entry : spec.entry nvMem.read nvArgs := by
  refine ⟨by decide, by unfold Fits nvArgs beaconStateMinBytes buildersCountOffset buildersOffset; decide,
    ?_, ?_, ?_, by decide, by unfold Fits nvArgs; decide, by decide, ?_,
    by decide, by unfold Fits nvArgs; decide,
    by unfold Apart nvArgs beaconStateMinBytes buildersCountOffset buildersOffset; decide, ?_,
    by unfold Apart nvArgs; decide, ?_⟩
  · rw [nv_part_off]
  · rw [nv_part_off]; unfold beaconStateMinBytes buildersCountOffset buildersOffset; decide
  · rw [nv_part_off, nv_part_cnt]; unfold Fits nvArgs; decide
  · have hwc0' : listCount nvMem.read nvArgs.withdrawals = 0 := nv_wc0
    unfold withdrawalsBytes; rw [hwc0']; unfold Fits nvArgs; decide
  · rw [nv_part_off, nv_part_cnt]; unfold Apart nvArgs builderMemBytes; decide
  · have hwc0' : listCount nvMem.read nvArgs.withdrawals = 0 := nv_wc0
    unfold withdrawalsBytes; rw [hwc0']; unfold Apart nvArgs; decide

@[reducible] private def nvRegs : Regs :=
  ((((default : Regs).set .rsp nvRsp).set .rdi (addr nvArgs.state)).set
    .rsi (addr nvArgs.builderIndex)).set .rdx (addr nvArgs.withdrawals) |>.set .rcx (addr nvArgs.out)

@[reducible] private def nvCpu : Cpu :=
  { (default : Cpu) with rip := nvBase, regs := nvRegs, mem := nvMem }

@[reducible] private def nvAuth : Authority :=
  ⟨fun _ => True, fun _ => True, fun _ => True⟩

@[reducible] private def nvVariant : Variant :=
  ⟨none, .minimal, some .gloas, 1⟩

@[reducible] private def nvEnv : Env :=
  { base := nvBase
    textSize := bytes1.size
    fetch := fetchAt bytes1 (instrAt .minimal) nvBase
    loaded := bytesLoaded bytes1 nvBase
    entryOffset := 0
    valid := True
    calleeName := fun _ => ""
    cpu := nvCpu
    authority := nvAuth
    bound := 8 }

private theorem nv_returnCanonical : canonical (nvMem.readSize .q nvRsp) = true := by
  have hmem_rsp : nvMem.readSize .q nvRsp = 0#64 := by
    have hdef : ∀ j < 8, nvMem.read (nvRsp + BitVec.ofNat 64 j) = 0#8 := by
      intro j hj
      have hnw : ¬Within (nvArgs.state + buildersOffset .minimal) 8 (nvRsp + BitVec.ofNat 64 j) := by
        unfold Within nvArgs buildersOffset nvRsp; bv_omega
      rw [writeSize_q_unchanged nvMem0 _ _ (by unfold Fits nvArgs buildersOffset; decide) _ hnw]
      apply nv_hmk_outside
      intro k heq
      have hk : k.val < 97 := k.isLt
      have hsub : (nvBase + BitVec.ofNat 64 k.val - nvBase).toNat = k.val := by
        have hsub1 : nvBase + BitVec.ofNat 64 k.val - nvBase = BitVec.ofNat 64 k.val := by bv_omega
        rw [hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlt97 : (nvRsp + BitVec.ofNat 64 j - nvBase).toNat < 97 := by
        rw [heq, hsub]; exact hk
      change (0x20008#64 + BitVec.ofNat 64 j - 0x10000#64).toNat < 97 at hlt97
      bv_omega
    have hdef_rsp : (default : Mem).readSize .q nvRsp = 0#64 := by decide
    rw [readSize_eq_of_agree nvMem default nvRsp hdef, hdef_rsp]
  rw [hmem_rsp]; decide

private theorem nv_adm : machine.admissible nvEnv nvMem.read nvArgs := by
  have hv : nvVariant ∈ variants := by decide
  have himg : HasImage nvEnv nvVariant := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩
  refine
    { valid := trivial
      loaded := nv_hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := by
        intro x hx
        simp only [argsList, GetBuilderBalanceAfterWithdrawals.argsList, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        have hi4 : i < 4 := by simpa [argsList, GetBuilderBalanceAfterWithdrawals.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          simp [nvRegs, argsList, GetBuilderBalanceAfterWithdrawals.argsList,
            sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := nv_returnCanonical
      stackApart := fun p hp => by
        have hp' : (p - 0x20008#64).toNat < 8 := by
          simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
            nvEnv, nvCpu, nvRegs, nvRsp] using hp
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x10000#64).toNat < 97; bv_omega
        · dsimp only [spec, GetBuilderBalanceAfterWithdrawals.spec, readable]
          have hwc0' : listCount nvMem.read nvArgs.withdrawals = 0 := nv_wc0
          unfold withdrawalsBytes
          rw [nv_part_off, nv_part_cnt, hwc0']
          unfold Within beaconStateMinBytes buildersCountOffset buildersOffset builderMemBytes withdrawalStride
          bv_omega
        · dsimp only [spec, GetBuilderBalanceAfterWithdrawals.spec, writable]
          unfold Within; bv_omega
      dataApart := fun p hp => by
        change Within nvArgs.out 8 p at hp
        change ¬(p - 0x10000#64).toNat < 97
        unfold Within nvArgs at hp; bv_omega
      codePerm := fun _ _ => ⟨trivial, trivial⟩
      stackPerm := fun _ _ => ⟨trivial, trivial⟩
      readPerm := fun _ _ => trivial
      writePerm := fun _ _ => ⟨trivial, trivial⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem.read, nvArgs, nv_entry, nv_adm⟩

end Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals

namespace Lantern.X86_64.lantern_get_builder_balance_after_withdrawals

abbrev machine := Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_get_builder_balance_after_withdrawals.nonVacuity

end Lantern.X86_64.lantern_get_builder_balance_after_withdrawals
