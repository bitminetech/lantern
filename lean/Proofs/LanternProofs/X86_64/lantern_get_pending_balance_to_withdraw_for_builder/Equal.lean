import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternModels.X86_64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_pending_balance_to_withdraw_for_builder` (`fork` object,
93 bytes, presets `mainnet`/`minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_pending_balance_to_withdraw_for_builder
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec
abbrev argsList := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  12 + 9 * partCount m a + 7 * paymentsCount a.preset

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 93 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset p) }), 7⟩
private def i2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsOffset p) }), 7⟩
private def i3 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i4 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i5 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i6 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private def i7 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private def i8 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private def i9 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x18#64 }), 4⟩
private def i10 : Instr := ⟨.jcc .b 0x30#64, 2⟩
private def i11 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 withdrawalMemBytes)), 4⟩
private def i12 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i13 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private def i14 (p : Preset) : Instr :=
  ⟨.lea .q .r8 { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingPaymentsOffset p) }, 7⟩
private def i15 (p : Preset) : Instr :=
  ⟨.mov .d (.reg .rcx) (.imm (BitVec.ofNat 64 (paymentsCount p))), 5⟩
private def i16 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x28#64 }), 4⟩
private def i17 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private def i18 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private def i19 : Instr := ⟨.jcc .b 0x0f#64, 2⟩
private def i20 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 paymentMemBytes)), 4⟩
private def i21 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i22 : Instr := ⟨.jcc .ne 0xffffffffffffffeb#64, 2⟩
private def i23 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i24 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def iRet : Instr := ⟨.ret, 1⟩
private def i26 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x03 => some (i1 p)
  | 0x0a => some (i2 p)
  | 0x11 => some i3
  | 0x14 => some i4
  | 0x16 => some i5
  | 0x19 => some i6
  | 0x1b => some i7
  | 0x1f => some i8
  | 0x21 => some i9
  | 0x25 => some i10
  | 0x27 => some i11
  | 0x2b => some i12
  | 0x2e => some i13
  | 0x30 => some (i14 p)
  | 0x37 => some (i15 p)
  | 0x3c => some i16
  | 0x40 => some i17
  | 0x42 => some i18
  | 0x46 => some i19
  | 0x48 => some i20
  | 0x4c => some i21
  | 0x4f => some i22
  | 0x51 => some i23
  | 0x54 => some i24
  | 0x56 => some iRet
  | 0x57 => some i26
  | 0x5c => some iRet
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

private theorem part_offset_fits (p : Preset) :
    builderPendingWithdrawalsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem count_offset_fits (p : Preset) :
    builderPendingWithdrawalsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem fits_part_off (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + builderPendingWithdrawalsOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := part_offset_fits a.preset
  omega

private theorem fits_part_cnt (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + builderPendingWithdrawalsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := count_offset_fits a.preset
  omega

private theorem within_state_field_add (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem fits_withdrawal_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx off : Nat} (hidx : idx < partCount m a) (hoff : off + 8 ≤ withdrawalMemBytes) :
    Fits (withdrawalAddr m a idx + off) 8 := by
  unfold Fits at hfit ⊢
  have hmul : withdrawalMemBytes * idx + withdrawalMemBytes ≤ withdrawalMemBytes * partCount m a := by
    calc withdrawalMemBytes * idx + withdrawalMemBytes
        = withdrawalMemBytes * idx + withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ withdrawalMemBytes * partCount m a := Nat.mul_le_mul_left _ hidx
  unfold withdrawalAddr
  omega

private theorem within_withdrawal_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    {idx off : Nat} (hidx : idx < partCount m a) (hoff : off + 8 ≤ withdrawalMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)
      (addr (withdrawalAddr m a idx + off + j)) := by
  have hfit' := fits_withdrawal_field m a hfit hidx hoff
  unfold Fits at hfit' hfit
  have hmul : withdrawalMemBytes * idx + withdrawalMemBytes ≤ withdrawalMemBytes * partCount m a := by
    calc withdrawalMemBytes * idx + withdrawalMemBytes
        = withdrawalMemBytes * idx + withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ withdrawalMemBytes * partCount m a := Nat.mul_le_mul_left _ hidx
  have hlt : withdrawalAddr m a idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalAddr at hlt ⊢
  omega

private theorem payments_end_le (p : Preset) :
    builderPendingPaymentsOffset p + paymentMemBytes * paymentsCount p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem fits_payment_field (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {idx off : Nat} (hidx : idx < paymentsCount a.preset) (hoff : off + 8 ≤ paymentMemBytes) :
    Fits (paymentAddr a idx + off) 8 := by
  unfold Fits at hfit ⊢
  have hend := payments_end_le a.preset
  have hmul : paymentMemBytes * idx + paymentMemBytes ≤ paymentMemBytes * paymentsCount a.preset := by
    calc paymentMemBytes * idx + paymentMemBytes
        = paymentMemBytes * idx + paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ paymentMemBytes * paymentsCount a.preset := Nat.mul_le_mul_left _ hidx
  unfold paymentAddr
  omega

private theorem within_payment_field_add (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {idx off : Nat} (hidx : idx < paymentsCount a.preset) (hoff : off + 8 ≤ paymentMemBytes)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (paymentAddr a idx + off + j)) := by
  have hfit' := fits_payment_field a hfit hidx hoff
  unfold Fits at hfit' hfit
  have hend := payments_end_le a.preset
  have hmul : paymentMemBytes * idx + paymentMemBytes ≤ paymentMemBytes * paymentsCount a.preset := by
    calc paymentMemBytes * idx + paymentMemBytes
        = paymentMemBytes * idx + paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ paymentMemBytes * paymentsCount a.preset := Nat.mul_le_mul_left _ hidx
  have hlt : paymentAddr a idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold paymentAddr at hlt ⊢
  omega

private theorem stack_slot_of_add {e : Env} (hb : e.bound = 8)
    (_hs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {j : Nat} (hj : j < 8) : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  unfold stack stackLow; rw [hb]
  have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
      BitVec.ofNat 64 j := by
    have h8 : (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = e.cpu.regs.get .rsp := by
      change (e.cpu.regs.get .rsp + 8#64 - 8#64) = e.cpu.regs.get .rsp
      exact BitVec.add_sub_cancel _ _
    rw [h8, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

private theorem observe_map_snd (s : Cpu) : ∀ l : List Instr,
    (observe s l).map Prod.snd = l
  | [] => rfl
  | i :: is => by simp [observe, observe_map_snd (X86.step i s) is]

private theorem readSize_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) =
      m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih' := ih (by omega) (off + 1) (fun j hj => by
        have h1 := hsub (j + 1) (by omega)
        rwa [show off + (j + 1) = off + 1 + j from by omega] at h1)
      have hadd1 : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
      simp only [Mem.readN, hadd1, ih', h0]
  simpa [Mem.readSize, Size.bytes] using hN 8 (by decide) 0 (by simpa using h)

private theorem readSize_q_writeSize_q_rsp (mem : Mem) (e : Env) (m : Lantern.Reference.Memory)
    (a : Args) (outAddr : Nat) (v : Val) (hofit : Fits outAddr 8)
    (hb : e.bound = 8)
    (hs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hsa : ∀ p, stack e p →
      ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hw_of : ∀ p, Within outAddr 8 p → spec.writable m a p) :
    (mem.writeSize .q (addr outAddr) v).readSize .q (e.cpu.regs.get .rsp) =
      mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readSize_eq_of_agree
  intro j hj
  apply writeSize_q_unchanged mem outAddr v hofit
  intro hw
  exact (hsa _ (stack_slot_of_add hb hs hj)).2.2 (hw_of _ hw)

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

/-! ### Step & Flag Helpers -/

private theorem step_mov_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hl
  simpa [Cpu.readMem, Value.writeView_q] using h

private theorem step_mov_mem_reg_q (ea : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hl
  simpa [Cpu.writeMem, getReg_q] using h

private theorem writeView_d_4 (old : Val) :
    Value.writeView .d old (Value.trunc .d 4#64) = 4#64 := by
  simp [Value.writeView, Value.trunc, Size.mask]

private theorem writeView_d_16 (old : Val) :
    Value.writeView .d old (Value.trunc .d 16#64) = 16#64 := by
  simp [Value.writeView, Value.trunc, Size.mask]

private theorem writeView_d_64 (old : Val) :
    Value.writeView .d old (Value.trunc .d 64#64) = 64#64 := by
  simp [Value.writeView, Value.trunc, Size.mask]

private theorem step_mov_reg_imm_d (r : GPR) (v : Val) (len : Nat) (s : Cpu)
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

private theorem step_lea_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.lea .q r ea, len⟩ s =
      { s with
        regs := s.regs.set r (ea.offset s (s.rip + BitVec.ofNat 64 len)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_lea .q r ea (s := s) (len := len) (by simp [Live, hlive]) hl
  simpa [Value.writeView_q, Cpu.setRip, Cpu.setReg] using h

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
    rw [hx]; rfl
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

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

private theorem step_cmp_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub .q (s.getReg .q r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live hlive, Op.lockIllegal, Operand.isMem, hl, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip]

private theorem step_add_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    let v := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    X86.step ⟨.bin .add .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r + v),
        flags := Flags.add .q (s.regs.get r) v s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live hlive, Op.lockIllegal, Operand.isMem, hl, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
    Value.writeView_q, getReg_q, Flags.addResult]

private theorem step_add_reg_reg_q (r r' : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q r r' (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_imm_q (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q r false (.imm v) (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_dec_reg_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = 1#64) ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Flags.dec, Flags.fromResult, Value.isZero, Flags.subResult, getReg_q, trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro hv <;> bv_omega
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem cc_e_of_zf (f : Flags) : Cc.eval .e f = f.zf := rfl
private theorem cc_ne_of_zf (f : Flags) : Cc.eval .ne f = !f.zf := rfl
private theorem cc_b_of_cf (f : Flags) : Cc.eval .b f = f.cf := rfl

private theorem zf_sub_q (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

private theorem cf_add_q (a b : Val) (f : Flags) :
    (Flags.add .q a b f).cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  simp [Flags.add, Flags.addCF, uval_q]

private theorem callee_saved_ne_rax {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rax := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem callee_saved_ne_rcx {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rcx := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem callee_saved_ne_rsi {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsi := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem callee_saved_ne_r8 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r8 := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem callee_saved_ne_rsp {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsp := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Abstract Trace Structure & Bounds -/

private def loop1Instrs (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Instr
  | _, _, 0 => [i5, i6]
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [i5, i6, i7, i8, i9, i10, i11, i12, i13] ++
          loop1Instrs m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        [i5, i6, i7, i8, i9, i10]
    else
      [i5, i6, i7, i8, i11, i12, i13] ++ loop1Instrs m a acc (idx + 1) rem

private def loop2Instrs (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Instr
  | acc, idx, 0 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        [i16, i17, i18, i19, i20, i21, i22]
      else
        [i16, i17, i18, i19]
    else
      [i16, i17, i20, i21, i22]
  | acc, idx, rem' + 1 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        [i16, i17, i18, i19, i20, i21, i22] ++
          loop2Instrs m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else
        [i16, i17, i18, i19]
    else
      [i16, i17, i20, i21, i22] ++ loop2Instrs m a acc (idx + 1) rem'

private def midAndLoop2Instrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | some acc1 =>
    [i14 a.preset, i15 a.preset] ++
      loop2Instrs m a acc1 0 (paymentsCount a.preset - 1)
  | none => []

private def tailInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  match twoPhaseOutcome m a with
  | some _ => [i23, i24, iRet]
  | none => [i26, iRet]

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0, i1 a.preset, i2 a.preset, i3, i4] ++
    loop1Instrs m a 0 0 (partCount m a) ++
    midAndLoop2Instrs m a ++
    tailInstrs m a

private def loop1Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop1Accesses m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop1Accesses m a acc (idx + 1) rem

private def loop2Accesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩
      [rdIdx, rdAmt]
    else
      [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩
      if acc + paymentAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loop2Accesses m a (acc + paymentAmount m a idx) (idx + 1) rem'
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loop2Accesses m a acc (idx + 1) rem'

private def midAndLoop2Accesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | some acc1 => loop2Accesses m a acc1 0 (paymentsCount a.preset - 1)
  | none => []

private def tailAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  match twoPhaseOutcome m a with
  | some _ => [⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩]
  | none => [⟨false, rsp0, 8⟩]

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr a.builderIndex, 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsOffset a.preset), 8⟩] ++
    loop1Accesses m a 0 0 (partCount m a) ++
    midAndLoop2Accesses m a ++
    tailAccesses m a rsp0

private theorem loop1Instrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      (loop1Instrs m a acc idx rem).length ≤
        match withdrawalsLoopOutcome m a acc idx rem with
        | some _ => 2 + 9 * rem
        | none => 9 * rem
  | 0, acc, _ => by simp [loop1Instrs, withdrawalsLoopOutcome]
  | rem + 1, acc, idx => by
    simp only [loop1Instrs, withdrawalsLoopOutcome]
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loop1Instrs_length_le m a rem (acc + withdrawalAmount m a idx) (idx + 1)
        cases hres : withdrawalsLoopOutcome m a (acc + withdrawalAmount m a idx) (idx + 1) rem with
        | some _ =>
          rw [hres] at ih; dsimp only at ih ⊢
          simp only [List.length_append, List.length_cons, List.length_nil]
          have h9 : 9 + (2 + 9 * rem) = 2 + 9 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 9) (Nat.le_of_eq h9)
        | none =>
          rw [hres] at ih; dsimp only at ih ⊢
          simp only [List.length_append, List.length_cons, List.length_nil]
          have h9 : 9 + 9 * rem = 9 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.le_trans (Nat.add_le_add_left ih 9) (Nat.le_of_eq h9)
      · simp only [hstep, ↓reduceIte, List.length_cons, List.length_nil]
        rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hmatch, ↓reduceIte]
      have ih := loop1Instrs_length_le m a rem acc (idx + 1)
      cases hres : withdrawalsLoopOutcome m a acc (idx + 1) rem with
      | some _ =>
        rw [hres] at ih; dsimp only at ih ⊢
        simp only [List.length_append, List.length_cons, List.length_nil]
        have h7 : 7 + (2 + 9 * rem) ≤ 2 + 9 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7
      | none =>
        rw [hres] at ih; dsimp only at ih ⊢
        simp only [List.length_append, List.length_cons, List.length_nil]
        have h7 : 7 + 9 * rem ≤ 9 * (rem + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans (Nat.add_le_add_left ih 7) h7

private theorem loop2Instrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem' acc idx,
      (loop2Instrs m a acc idx rem').length ≤ 7 * (rem' + 1)
  | 0, acc, idx => by
    dsimp only [loop2Instrs]
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a <;>
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64 <;>
      simp [hmatch, hstep]
  | rem' + 1, acc, idx => by
    simp only [loop2Instrs]
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        have ih := loop2Instrs_length_le m a rem' (acc + paymentAmount m a idx) (idx + 1)
        omega
      · simp only [hstep, ↓reduceIte, List.length_cons, List.length_nil]
        omega
    · simp only [hmatch, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      have ih := loop2Instrs_length_le m a rem' acc (idx + 1)
      omega

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  unfold fullInstrs midAndLoop2Instrs tailInstrs twoPhaseOutcome stepBound
  have hl1 := loop1Instrs_length_le m a (partCount m a) 0 0
  have hpc : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc
  cases h1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | none =>
    rw [h1] at hl1
    simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢
    omega
  | some acc1 =>
    rw [h1] at hl1
    have hl2 := loop2Instrs_length_le m a (paymentsCount a.preset - 1) acc1 0
    rw [hpc_eq] at hl2
    cases h2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
    | some _ =>
      simp only [h2, List.length_append, List.length_cons, List.length_nil] at hl1 ⊢
      omega
    | none =>
      simp only [h2, List.length_append, List.length_cons, List.length_nil] at hl1 ⊢
      omega

private theorem loop1Instrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx, ∀ x ∈ loop1Instrs m a acc idx rem, isReturn x = false ∧ isCall x = false
  | 0, _, _, x, hx => by
    simp only [loop1Instrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | rem + 1, acc, idx, x, hx => by
    simp only [loop1Instrs] at hx
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hmem
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact loop1Instrs_no_call_ret m a rem (acc + withdrawalAmount m a idx) (idx + 1) x hmem
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [hmatch, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hmem
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact loop1Instrs_no_call_ret m a rem acc (idx + 1) x hmem

private theorem loop2Instrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem' acc idx, ∀ x ∈ loop2Instrs m a acc idx rem', isReturn x = false ∧ isCall x = false
  | 0, acc, idx, x, hx => by
    simp only [loop2Instrs] at hx
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [hmatch, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  | rem' + 1, acc, idx, x, hx => by
    simp only [loop2Instrs] at hx
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hmem
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact loop2Instrs_no_call_ret m a rem' (acc + paymentAmount m a idx) (idx + 1) x hmem
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [hmatch, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | hmem
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact loop2Instrs_no_call_ret m a rem' acc (idx + 1) x hmem

private theorem loop1Accesses_mem_readable (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)) :
    ∀ rem acc idx, idx + rem = partCount m a →
      ∀ accd ∈ loop1Accesses m a acc idx rem,
        accd.write = false ∧ accd.bytes = 8 ∧
        (∀ j, j < accd.bytes →
          spec.readable m a (accd.address + BitVec.ofNat 64 j))
  | 0, _, _, _, _, hx => by simp [loop1Accesses] at hx
  | rem + 1, acc, idx, hsum, accd, hx => by
    have hidx : idx < partCount m a := by omega
    simp only [loop1Accesses] at hx
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | rfl | hrest
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx
            (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx
            (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · exact loop1Accesses_mem_readable m a hpart rem (acc + withdrawalAmount m a idx) (idx + 1)
            (by omega) accd hrest
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx
            (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx
            (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
    · simp only [hmatch, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · refine ⟨rfl, rfl, fun j hj => ?_⟩
        have hfit' := fits_withdrawal_field m a hpart hidx
          (by decide : withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes)
        have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) j (by
          dsimp only at hj; unfold Fits at hfit'; omega)
        rw [hadd]
        exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
      · exact loop1Accesses_mem_readable m a hpart rem acc (idx + 1) (by omega) accd hrest

private theorem loop2Accesses_mem_readable (m : Lantern.Reference.Memory) (a : Args)
    (hstate : Fits a.state (beaconStateMinBytes a.preset)) :
    ∀ rem' acc idx, idx + (rem' + 1) = paymentsCount a.preset →
      ∀ accd ∈ loop2Accesses m a acc idx rem',
        accd.write = false ∧ accd.bytes = 8 ∧
        (∀ j, j < accd.bytes →
          spec.readable m a (accd.address + BitVec.ofNat 64 j))
  | 0, acc, idx, hsum, accd, hx => by
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses] at hx
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨rfl, rfl, fun j hj => ?_⟩
        have hfit' := fits_payment_field a hstate hidx
          (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
        have hadd := addr_add_nat (paymentAddr a idx + paymentBuilderIndexOffset) j (by
          dsimp only at hj; unfold Fits at hfit'; omega)
        rw [hadd]
        exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
      · refine ⟨rfl, rfl, fun j hj => ?_⟩
        have hfit' := fits_payment_field a hstate hidx
          (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
        have hadd := addr_add_nat (paymentAddr a idx + paymentAmountOffset) j (by
          dsimp only at hj; unfold Fits at hfit'; omega)
        rw [hadd]
        exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
    · simp only [hmatch, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      refine ⟨rfl, rfl, fun j hj => ?_⟩
      have hfit' := fits_payment_field a hstate hidx
        (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
      have hadd := addr_add_nat (paymentAddr a idx + paymentBuilderIndexOffset) j (by
        dsimp only at hj; unfold Fits at hfit'; omega)
      rw [hadd]
      exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
  | rem' + 1, acc, idx, hsum, accd, hx => by
    have hidx : idx < paymentsCount a.preset := by omega
    simp only [loop2Accesses] at hx
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | rfl | hrest
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_payment_field a hstate hidx
            (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
          have hadd := addr_add_nat (paymentAddr a idx + paymentBuilderIndexOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_payment_field a hstate hidx
            (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
          have hadd := addr_add_nat (paymentAddr a idx + paymentAmountOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
        · exact loop2Accesses_mem_readable m a hstate rem' (acc + paymentAmount m a idx) (idx + 1)
            (by omega) accd hrest
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_payment_field a hstate hidx
            (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
          have hadd := addr_add_nat (paymentAddr a idx + paymentBuilderIndexOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_payment_field a hstate hidx
            (by decide : paymentAmountOffset + 8 ≤ paymentMemBytes)
          have hadd := addr_add_nat (paymentAddr a idx + paymentAmountOffset) j (by
            dsimp only at hj; unfold Fits at hfit'; omega)
          rw [hadd]
          exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
    · simp only [hmatch, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · refine ⟨rfl, rfl, fun j hj => ?_⟩
        have hfit' := fits_payment_field a hstate hidx
          (by decide : paymentBuilderIndexOffset + 8 ≤ paymentMemBytes)
        have hadd := addr_add_nat (paymentAddr a idx + paymentBuilderIndexOffset) j (by
          dsimp only at hj; unfold Fits at hfit'; omega)
        rw [hadd]
        exact Or.inl (within_payment_field_add a hstate hidx (by decide) j hj)
      · exact loop2Accesses_mem_readable m a hstate rem' acc (idx + 1) (by omega) accd hrest

/-! ### Loop 1 & Loop 2 Symbolic Execution (`observe`) -/

private def pcsAt (base : Val) (offsets : List Val) : List Val :=
  offsets.map (base + ·)

private def loop1PCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Val
  | _, _, 0 => pcsAt base [0x16, 0x19]
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = builderIndexVal m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        pcsAt base [0x16, 0x19, 0x1b, 0x1f, 0x21, 0x25, 0x27, 0x2b, 0x2e] ++
          loop1PCs base m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else pcsAt base [0x16, 0x19, 0x1b, 0x1f, 0x21, 0x25]
    else pcsAt base [0x16, 0x19, 0x1b, 0x1f, 0x27, 0x2b, 0x2e] ++
      loop1PCs base m a acc (idx + 1) rem

private def loop2PCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Val
  | acc, idx, 0 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        pcsAt base [0x3c, 0x40, 0x42, 0x46, 0x48, 0x4c, 0x4f]
      else pcsAt base [0x3c, 0x40, 0x42, 0x46]
    else pcsAt base [0x3c, 0x40, 0x48, 0x4c, 0x4f]
  | acc, idx, rem + 1 =>
    if paymentBuilderIndex m a idx = builderIndexVal m a then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        pcsAt base [0x3c, 0x40, 0x42, 0x46, 0x48, 0x4c, 0x4f] ++
          loop2PCs base m a (acc + paymentAmount m a idx) (idx + 1) rem
      else pcsAt base [0x3c, 0x40, 0x42, 0x46]
    else pcsAt base [0x3c, 0x40, 0x48, 0x4c, 0x4f] ++
      loop2PCs base m a acc (idx + 1) rem

private def midAndLoop2PCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) : List Val :=
  match withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | none => []
  | some acc => pcsAt base [0x30, 0x37] ++ loop2PCs base m a acc 0 (paymentsCount a.preset - 1)

private def expectedPCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) : List Val :=
  (pcsAt base [0, 3, 0xa, 0x11, 0x14] ++ loop1PCs base m a 0 0 (partCount m a) ++
    midAndLoop2PCs base m a) ++
  match twoPhaseOutcome m a with
  | none => pcsAt base [0x57, 0x5c]
  | some _ => pcsAt base [0x51, 0x54, 0x56]

private theorem eval_loop1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hm_all : ∀ p, e.cpu.mem.read p = m p)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)) :
    ∀ (rem idx acc : Nat),
      idx + rem = partCount m a →
      acc < 2 ^ 64 →
      rem < 2 ^ 64 →
      ∀ (s : Cpu),
        s.ms = none →
        s.rip = e.base + 0x16#64 →
        s.mem = e.cpu.mem →
        s.flags.df = false →
        s.regs.get .rdi = addr a.state →
        s.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) →
        s.regs.get .rcx = BitVec.ofNat 64 rem →
        s.regs.get .r8 = addr (withdrawalAddr m a idx) →
        s.regs.get .rax = BitVec.ofNat 64 acc →
        s.regs.get .rdx = addr a.out →
        s.regs.get .rsp = e.cpu.regs.get .rsp →
        (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
        let sf := (loop1Instrs m a acc idx rem).foldl (fun st i => X86.step i st) s
        Run e.fetch s ((observe s (loop1Instrs m a acc idx rem)).map fun x => (x.1.rip, x.2)) sf ∧
        (∀ x ∈ loop1Instrs m a acc idx rem, isReturn x = false ∧ isCall x = false) ∧
        sf.ms = none ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
        sf.regs.get .rdi = addr a.state ∧
        sf.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) ∧
        sf.regs.get .rdx = addr a.out ∧
        sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
        (∀ y ∈ observe s (loop1Instrs m a acc idx rem), y.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        (accessList (observe s (loop1Instrs m a acc idx rem)) = loop1Accesses m a acc idx rem ∧
          (observe s (loop1Instrs m a acc idx rem)).map (fun pair => pair.1.rip) =
            loop1PCs e.base m a acc idx rem) ∧
        match withdrawalsLoopOutcome m a acc idx rem with
        | some acc1 => sf.rip = e.base + 0x30#64 ∧ sf.regs.get .rax = BitVec.ofNat 64 acc1
        | none => sf.rip = e.base + 0x57#64 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc _ _ _ s hlive hrip hsmem hdf hrdi hrsi hrcx _ hrax hrdx hrsp hcs
    have hsz : (presetBytes a.preset).size = 93 := presetBytes_size a.preset
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    have hf22 : e.fetch s = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 22 i5 hload hrip rfl
        (by simp [i5, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i5 s := ⟨_, rfl⟩
    have hst5 := step_test_self .rcx 3 s hlive
    have hs1_raw_step := hs1_raw; dsimp only [i5] at hs1_raw_step; rw [← hs1_raw_step] at hst5
    obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_zf, hs1_regs⟩ := hst5
    have hs1_rip : s1.rip = e.base + 0x19#64 := by
      rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload
    have hzf1 : s1.flags.zf = true := by rw [hs1_zf, hrcx]; decide
    have hf25 : e.fetch s1 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 25 i6 hs1_load
        hs1_rip rfl (by simp [i6, hsz])
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i6 s1 := ⟨_, rfl⟩
    have hcan : canonical (s1.rip + BitVec.ofNat 64 2 + 0x15#64) = true := by
      have h48 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + BitVec.ofNat 64 48 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h48]
      exact bytesLoaded_canonical_at hload0 48 (by rw [hsz]; decide)
    have hs2 : s2 = { s1 with rip := e.base + 0x30#64 } := by
      rw [hs2_raw]; dsimp only [i6]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan)]
      have hcc : Cc.eval .e s1.flags = true := by rw [cc_e_of_zf, hzf1]
      have h48 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + 0x30#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [hcc, ↓reduceIte, h48]
    have hobs : observe s (loop1Instrs m a acc idx 0) = [(s, i5), (s1, i6)] := by
      simp [loop1Instrs, observe, ← hs1_raw]
    have hfold : (loop1Instrs m a acc idx 0).foldl (fun st i => X86.step i st) s = s2 := by
      simp [loop1Instrs, ← hs1_raw, ← hs2_raw]
    rw [hfold]
    refine ⟨?_, loop1Instrs_no_call_ret m a 0 acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hobs]
      refine .step hlive hf22 ?_
      rw [← hs1_raw]; refine .step hs1_live hf25 ?_
      rw [← hs2_raw]; exact .nil s2
    · rw [hs2]; exact hs1_live
    · rw [hs2, hs1_mem, hsmem]
    · rw [hs2]; exact hs1_df.trans hdf
    · rw [hs2, hs1_regs, hrdi]
    · rw [hs2, hs1_regs, hrsi]
    · rw [hs2, hs1_regs, hrdx]
    · rw [hs2, hs1_regs, hrsp]
    · intro g hg; rw [hs2, hs1_regs]; exact hcs g hg
    · intro y hy; rw [hobs] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hrsp
      · rw [hs1_regs]; exact hrsp
    · refine ⟨?_, ?_⟩
      · rw [hobs]
        simp [accessList, accessOf, dataAccesses, operandAccess, i5, i6, loop1Accesses]
      · simp [loop1PCs, pcsAt, hrip, hs1_rip, hobs]
    · simp only [withdrawalsLoopOutcome]
      exact ⟨by rw [hs2], by rw [hs2, hs1_regs, hrax]⟩
  | succ rem ih =>
    intro idx acc hsum hacc_lt hrem_lt s hlive hrip hsmem hdf hrdi hrsi hrcx hr8 hrax hrdx hrsp hcs
    have hsz : (presetBytes a.preset).size = 93 := presetBytes_size a.preset
    have hidx : idx < partCount m a := by omega
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    -- i5: test %rcx, %rcx at 0x16 (22)
    have hf22 : e.fetch s = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 22 i5 hload hrip rfl
        (by simp [i5, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i5 s := ⟨_, rfl⟩
    have hst5 := step_test_self .rcx 3 s hlive
    have hs1_raw_step := hs1_raw; dsimp only [i5] at hs1_raw_step; rw [← hs1_raw_step] at hst5
    obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_zf, hs1_regs⟩ := hst5
    have hs1_rip : s1.rip = e.base + 0x19#64 := by
      rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload
    have hzf1 : s1.flags.zf = false := by
      rw [hs1_zf, hrcx, decide_eq_false_iff_not]
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      change rem + 1 = 0 at ht
      omega
    -- i6: je +0x15 (not taken -> 0x1b = 27)
    have hf25 : e.fetch s1 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 25 i6 hs1_load
        hs1_rip rfl (by simp [i6, hsz])
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i6 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 0x1b#64 } := by
      rw [hs2_raw]; dsimp only [i6]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun hc => by
        have : Cc.eval .e s1.flags = false := by rw [cc_e_of_zf, hzf1]
        rw [this] at hc; cases hc)]
      have hcc : Cc.eval .e s1.flags = false := by rw [cc_e_of_zf, hzf1]
      have h27 : s1.rip + BitVec.ofNat 64 2 = e.base + 0x1b#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp only [hcc, Bool.false_eq_true, ite_false, h27]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = e.base + 0x1b#64 := by rw [hs2]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem, hsmem]
    have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
    have hs2_regs : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [hs2]; exact hs1_regs g
    -- i7: cmp 0x20(%r8), %rsi at 0x1b (27)
    have hf27 : e.fetch s2 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 27 i7 hs2_load
        hs2_rip rfl (by simp [i7, hsz])
    have hEa7 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
        addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_regs, hr8,
        withdrawalBuilderIndexOffset, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
    have hRead7 : s2.mem.readSize .q (addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset)) =
        BitVec.ofNat 64 (withdrawalBuilderIndex m a idx) := by
      rw [hs2_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
        (fits_withdrawal_field m a hpart hidx (by decide))
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with
        flags := Flags.sub .q (BitVec.ofNat 64 (builderIndexVal m a))
          (BitVec.ofNat 64 (withdrawalBuilderIndex m a idx)) s2.flags,
        rip := e.base + 0x1f#64 } := by
      rw [hs3_raw]; dsimp only [i7]
      rw [step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live rfl,
        getReg_q, hs2_regs, hrsi, hEa7, hRead7]
      have h31 : s2.rip + BitVec.ofNat 64 4 = e.base + 0x1f#64 := by
        rw [hs2_rip, BitVec.add_assoc]; congr 1
      rw [h31]
    have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
    have hs3_rip : s3.rip = e.base + 0x1f#64 := by rw [hs3]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, hs2_mem]
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    have hs3_regs : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [hs3]; exact hs2_regs g
    have hs3_df : s3.flags.df = false := by rw [hs3, hs2]; exact hs1_df.trans hdf
    have hzf3 : s3.flags.zf = decide (withdrawalBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs3, zf_sub_q]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hv_lt : builderIndexVal m a < 2 ^ 64 := GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have he_lt : withdrawalBuilderIndex m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt he_lt] at ht
        exact ht.symm
      · intro h; rw [h]
    -- i8: jne +0x06 at 0x1f (31)
    have hf31 : e.fetch s3 = some i8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 31 i8 hs3_load
        hs3_rip rfl (by simp [i8, hsz])
    by_cases hmatch : withdrawalBuilderIndex m a idx = builderIndexVal m a
    · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i8 s3 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s3.flags = false := by rw [cc_ne_of_zf, hzf3]; simp [hmatch]
      have hs4 : s4 = { s3 with rip := e.base + 0x21#64 } := by
        rw [hs4_raw]; dsimp only [i8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun hc => by rw [hcc_ne] at hc; cases hc)]
        have h33 : s3.rip + BitVec.ofNat 64 2 = e.base + 0x21#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, Bool.false_eq_true, ite_false, h33]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 0x21#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      have hs4_regs : ∀ g, s4.regs.get g = s.regs.get g := fun g => by rw [hs4]; exact hs3_regs g
      have hs4_df : s4.flags.df = false := by rw [hs4]; exact hs3_df
      -- i9: add 0x18(%r8), %rax at 0x21 (33)
      have hf33 : e.fetch s4 = some i9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 33 i9 hs4_load
          hs4_rip rfl (by simp [i9, hsz])
      have hEa9 : Ea.addr { base := some .r8, disp := 0x18#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
          addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs4_regs, hr8,
          withdrawalAmountOffset, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
      have hRead9 : s4.mem.readSize .q (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) =
          BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
          (fits_withdrawal_field m a hpart hidx (by decide))
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i9 s4 := ⟨_, rfl⟩
      have hs5 : s5 = { s4 with
          regs := s4.regs.set .rax (BitVec.ofNat 64 acc + BitVec.ofNat 64 (withdrawalAmount m a idx)),
          flags := Flags.add .q (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (withdrawalAmount m a idx)) s4.flags,
          rip := e.base + 0x25#64 } := by
        rw [hs5_raw]; dsimp only [i9]
        rw [step_add_reg_mem_q .rax { base := some .r8, disp := 0x18#64 } 4 s4 hs4_live rfl,
          hs4_regs, hrax, hEa9, hRead9]
        have h37 : s4.rip + BitVec.ofNat 64 4 = e.base + 0x25#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        rw [h37]
      have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
      have hs5_rip : s5.rip = e.base + 0x25#64 := by rw [hs5]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hs5_df : s5.flags.df = false := by rw [hs5]; exact hs4_df
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
        rw [hs5, regs_set_same, ← BitVec.ofNat_add]
      have hs5_other : ∀ g, g ≠ .rax → s5.regs.get g = s.regs.get g := fun g hg => by
        rw [hs5, regs_set_ne _ _ _ hg.symm]; exact hs4_regs g
      have hamt_lt : withdrawalAmount m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have hcf5 : s5.flags.cf = decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        rw [hs5, cf_add_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      -- i10: jb +0x30 at 0x25 (37) -> 0x57 (87)
      have hf37 : e.fetch s5 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 37 i10 hs5_load
          hs5_rip rfl (by simp [i10, hsz])
      by_cases hstep : acc + withdrawalAmount m a idx < 2 ^ 64
      · obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i10 s5 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s5.flags = false := by rw [cc_b_of_cf, hcf5]; simp [hstep]
        have hs6 : s6 = { s5 with rip := e.base + 0x27#64 } := by
          rw [hs6_raw]; dsimp only [i10]
          rw [step_jcc .b 0x30#64 (by simp [Live, hs5_live]) (fun hc => by rw [hcc_b] at hc; cases hc)]
          have h39 : s5.rip + BitVec.ofNat 64 2 = e.base + 0x27#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp only [hcc_b, Bool.false_eq_true, ite_false, h39]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 0x27#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, hs5_mem]
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hs6_df : s6.flags.df = false := by rw [hs6]; exact hs5_df
        -- i11: add $0x28, %r8 at 0x27 (39)
        have hf39 : e.fetch s6 = some i11 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 39 i11 hs6_load
            hs6_rip rfl (by simp [i11, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i11 s6 := ⟨_, rfl⟩
        have hst11 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 withdrawalMemBytes) 4 s6 hs6_live
        have hs7_raw_step := hs7_raw; dsimp only [i11] at hs7_raw_step; rw [← hs7_raw_step] at hst11
        obtain ⟨hs7_live, hs7_mem, hs7_rip', hs7_df, hs7_r8, hs7_other⟩ := hst11
        have hs7_rip : s7.rip = e.base + 0x2b#64 := by
          rw [hs7_rip', hs6_rip, BitVec.add_assoc]; congr 1
        have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hs6_load
        have hs7_r8_eq : s7.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
          rw [hs7_r8]; simp only [hs6]; rw [hs5_other .r8 (by decide), hr8]
          have hwn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
            unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [← BitVec.ofNat_add, hwn]
        -- i12: dec %rcx at 0x2b (43)
        have hf43 : e.fetch s7 = some i12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 43 i12 hs7_load
            hs7_rip rfl (by simp [i12, hsz])
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i12 s7 := ⟨_, rfl⟩
        have hst12 := step_dec_reg_q .rcx 3 s7 hs7_live
        have hs8_raw_step := hs8_raw; dsimp only [i12] at hs8_raw_step; rw [← hs8_raw_step] at hst12
        obtain ⟨hs8_live, hs8_mem, hs8_rip', hs8_df, _, hs8_rcx, hs8_other⟩ := hst12
        have hs8_rip : s8.rip = e.base + 0x2e#64 := by
          rw [hs8_rip', hs7_rip, BitVec.add_assoc]; congr 1
        have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hs7_load
        have hs8_rcx_eq : s8.regs.get .rcx = BitVec.ofNat 64 rem := by
          rw [hs8_rcx, hs7_other .rcx (by decide)]; simp only [hs6]
          rw [hs5_other .rcx (by decide), hrcx]
          apply BitVec.eq_of_toNat_eq
          have h1_lt : rem + 1 < 2 ^ 64 := hrem_lt
          have hr_lt : rem < 2 ^ 64 := by omega
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt]; change 1 ≤ rem + 1; omega))]
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt hr_lt]
          omega
        -- i13: jmp -0x1a at 0x2e (46) -> 0x16 (22)
        have hf46 : e.fetch s8 = some i13 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 46 i13 hs8_load
            hs8_rip rfl (by simp [i13, hsz])
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i13 s8 := ⟨_, rfl⟩
        have hcan13 : canonical (s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64) = true := by
          have h22 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + BitVec.ofNat 64 22 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h22]
          exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
        have hs9 : s9 = { s8 with rip := e.base + 0x16#64 } := by
          rw [hs9_raw]; dsimp only [i13]
          rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs8_live]) hcan13]
          have h22 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 0x16#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h22]
        have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
        have hs9_df : s9.flags.df = false := by rw [hs9]; exact hs8_df.trans (hs7_df.trans hs6_df)
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9, hs8_mem, hs7_mem, hs6_mem]
        have hs9_rip : s9.rip = e.base + 0x16#64 := by rw [hs9]
        have hs9_rdi : s9.regs.get .rdi = addr a.state := by
          rw [hs9, hs8_other .rdi (by decide), hs7_other .rdi (by decide)]; simp only [hs6]
          rw [hs5_other .rdi (by decide), hrdi]
        have hs9_rsi : s9.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
          rw [hs9, hs8_other .rsi (by decide), hs7_other .rsi (by decide)]; simp only [hs6]
          rw [hs5_other .rsi (by decide), hrsi]
        have hs9_rdx : s9.regs.get .rdx = addr a.out := by
          rw [hs9, hs8_other .rdx (by decide), hs7_other .rdx (by decide)]; simp only [hs6]
          rw [hs5_other .rdx (by decide), hrdx]
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9, hs8_other .rsp (by decide), hs7_other .rsp (by decide)]; simp only [hs6]
          rw [hs5_other .rsp (by decide), hrsp]
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs9, hs8_other g (callee_saved_ne_rcx hg), hs7_other g (callee_saved_ne_r8 hg)]
          simp only [hs6]; rw [hs5_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        have hs9_r8 : s9.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
          rw [hs9, hs8_other .r8 (by decide), hs7_r8_eq]
        have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 rem := by rw [hs9]; exact hs8_rcx_eq
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs9, hs8_other .rax (by decide), hs7_other .rax (by decide)]; simp only [hs6]; exact hs5_rax
        have hih := ih (idx + 1) (acc + withdrawalAmount m a idx) (by omega) hstep (by omega)
          s9 hs9_live hs9_rip hs9_mem hs9_df hs9_rdi hs9_rsi hs9_rcx hs9_r8 hs9_rax
          hs9_rdx hs9_rsp hs9_cs
        obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdi, hsf_rsi, hsf_rdx, hsf_rsp,
          hsf_cs, hobs_rest_rsp, hacc_rest, hout_rest⟩ := hih
        let pre := [i5, i6, i7, i8, i9, i10, i11, i12, i13]
        have hloop_eq : loop1Instrs m a acc idx (rem + 1) =
            pre ++ loop1Instrs m a (acc + withdrawalAmount m a idx) (idx + 1) rem := by
          simp [loop1Instrs, hmatch, hstep, pre]
        have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s9 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
        have hpre_obs : observe s pre =
            [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i9), (s5, i10),
             (s6, i11), (s7, i12), (s8, i13)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hpre_run : Run e.fetch s ((observe s pre).map fun x => (x.1.rip, x.2)) s9 := by
          rw [hpre_obs]
          refine .step hlive hf22 ?_
          rw [← hs1_raw]; refine .step hs1_live hf25 ?_
          rw [← hs2_raw]; refine .step hs2_live hf27 ?_
          rw [← hs3_raw]; refine .step hs3_live hf31 ?_
          rw [← hs4_raw]; refine .step hs4_live hf33 ?_
          rw [← hs5_raw]; refine .step hs5_live hf37 ?_
          rw [← hs6_raw]; refine .step hs6_live hf39 ?_
          rw [← hs7_raw]; refine .step hs7_live hf43 ?_
          rw [← hs8_raw]; refine .step hs8_live hf46 ?_
          rw [← hs9_raw]; exact .nil s9
        have hfold_eq : (loop1Instrs m a acc idx (rem + 1)).foldl (fun st i => X86.step i st) s =
            (loop1Instrs m a (acc + withdrawalAmount m a idx) (idx + 1) rem).foldl
              (fun st i => X86.step i st) s9 := by
          rw [hloop_eq, List.foldl_append, hpre_fold]
        have hobs_eq : observe s (loop1Instrs m a acc idx (rem + 1)) =
            observe s pre ++ observe s9 (loop1Instrs m a (acc + withdrawalAmount m a idx) (idx + 1) rem) := by
          rw [hloop_eq, observe_append, hpre_fold]
        rw [hfold_eq]
        refine ⟨?_, loop1Instrs_no_call_ret m a (rem + 1) acc idx,
          hsf_live, hsf_mem, hsf_df, hsf_rdi, hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
        · rw [hobs_eq, List.map_append]; exact Run.append hpre_run hrun_rest
        · intro y hy; rw [hobs_eq, List.mem_append] at hy
          rcases hy with hy | hy
          · rw [hpre_obs] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_regs]; exact hrsp
            · rw [hs2_regs]; exact hrsp
            · rw [hs3_regs]; exact hrsp
            · rw [hs4_regs]; exact hrsp
            · rw [hs5_other .rsp (by decide), hrsp]
            · simp only [hs6]; rw [hs5_other .rsp (by decide), hrsp]
            · rw [hs7_other .rsp (by decide)]; simp only [hs6]; rw [hs5_other .rsp (by decide), hrsp]
            · rw [hs8_other .rsp (by decide), hs7_other .rsp (by decide)]; simp only [hs6]
              rw [hs5_other .rsp (by decide), hrsp]
          · exact hobs_rest_rsp y hy
        · refine ⟨?_, ?_⟩
          · rw [hobs_eq, accessList, List.flatMap_append]
            have hpre_acc : accessList (observe s pre) =
                [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩,
                 ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩] := by
              rw [hpre_obs]
              simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
                dataAccesses, operandAccess, i5, i6, i7, i8, i9, i10, i11, i12, i13, hEa7, hEa9]
              rfl
            change accessList (observe s pre) ++
                accessList (observe s9 (loop1Instrs m a (acc + withdrawalAmount m a idx) (idx + 1) rem)) =
              loop1Accesses m a acc idx (rem + 1)
            rw [hpre_acc, hacc_rest.1]
            simp [loop1Accesses, hmatch, hstep]
          · simp [loop1PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip, hs8_rip, hmatch, hstep, hobs_eq, hpre_obs, hacc_rest.2]
        · simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]
          exact hout_rest
      · -- Overflow in loop 1
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i10 s5 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s5.flags = true := by rw [cc_b_of_cf, hcf5, decide_eq_true (by omega)]
        have hcan10 : canonical (s5.rip + BitVec.ofNat 64 2 + 0x30#64) = true := by
          have h87 : s5.rip + BitVec.ofNat 64 2 + 0x30#64 = e.base + BitVec.ofNat 64 87 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h87]
          exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
        have hs6 : s6 = { s5 with rip := e.base + 0x57#64 } := by
          rw [hs6_raw]; dsimp only [i10]
          rw [step_jcc .b 0x30#64 (by simp [Live, hs5_live]) (fun _ => hcan10)]
          have h87 : s5.rip + BitVec.ofNat 64 2 + 0x30#64 = e.base + 0x57#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [hcc_b, ↓reduceIte, h87]
        have hloop_eq : loop1Instrs m a acc idx (rem + 1) = [i5, i6, i7, i8, i9, i10] := by
          simp [loop1Instrs, hmatch, hstep]
        have hfold : (loop1Instrs m a acc idx (rem + 1)).foldl (fun st i => X86.step i st) s = s6 := by
          rw [hloop_eq]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hobs : observe s (loop1Instrs m a acc idx (rem + 1)) =
            [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i9), (s5, i10)] := by
          rw [hloop_eq]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        rw [hfold]
        refine ⟨?_, loop1Instrs_no_call_ret m a (rem + 1) acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hobs]
          refine .step hlive hf22 ?_
          rw [← hs1_raw]; refine .step hs1_live hf25 ?_
          rw [← hs2_raw]; refine .step hs2_live hf27 ?_
          rw [← hs3_raw]; refine .step hs3_live hf31 ?_
          rw [← hs4_raw]; refine .step hs4_live hf33 ?_
          rw [← hs5_raw]; refine .step hs5_live hf37 ?_
          rw [← hs6_raw]; exact .nil s6
        · rw [hs6]; exact hs5_live
        · rw [hs6, hs5_mem]
        · rw [hs6]; exact hs5_df
        · rw [hs6, hs5_other .rdi (by decide), hrdi]
        · rw [hs6, hs5_other .rsi (by decide), hrsi]
        · rw [hs6, hs5_other .rdx (by decide), hrdx]
        · rw [hs6, hs5_other .rsp (by decide), hrsp]
        · intro g hg; rw [hs6, hs5_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        · intro y hy; rw [hobs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_regs]; exact hrsp
          · rw [hs4_regs]; exact hrsp
          · rw [hs5_other .rsp (by decide), hrsp]
        · refine ⟨?_, ?_⟩
          · rw [hobs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i5, i6, i7, i8, i9, i10, hEa7, hEa9, loop1Accesses,
              hmatch, hstep, ite_false]
            rfl
          · simp [loop1PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hmatch, hstep, hobs]
        · simp only [withdrawalsLoopOutcome, hmatch, hstep, ↓reduceIte]; rw [hs6]
    · -- No match in loop 1
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i8 s3 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s3.flags = true := by rw [cc_ne_of_zf, hzf3, decide_eq_false hmatch]; rfl
      have hcan8 : canonical (s3.rip + BitVec.ofNat 64 2 + 0x06#64) = true := by
        have h39 : s3.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + BitVec.ofNat 64 39 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h39]
        exact bytesLoaded_canonical_at hload0 39 (by rw [hsz]; decide)
      have hs4 : s4 = { s3 with rip := e.base + 0x27#64 } := by
        rw [hs4_raw]; dsimp only [i8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun _ => hcan8)]
        have h39 : s3.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + 0x27#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, ↓reduceIte, h39]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 0x27#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      have hs4_df : s4.flags.df = false := by rw [hs4]; exact hs3_df
      -- i11: add $0x28, %r8 at 0x27 (39)
      have hf39 : e.fetch s4 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 39 i11 hs4_load
          hs4_rip rfl (by simp [i11, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
      have hst11 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 withdrawalMemBytes) 4 s4 hs4_live
      have hs5_raw_step := hs5_raw; dsimp only [i11] at hs5_raw_step; rw [← hs5_raw_step] at hst11
      obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_r8, hs5_other⟩ := hst11
      have hs5_rip : s5.rip = e.base + 0x2b#64 := by
        rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hs4_load
      have hs5_r8_eq : s5.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
        rw [hs5_r8]; simp only [hs4]; rw [hs3_regs, hr8]
        have hwn : withdrawalAddr m a idx + withdrawalMemBytes = withdrawalAddr m a (idx + 1) := by
          unfold withdrawalAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [← BitVec.ofNat_add, hwn]
      -- i12: dec %rcx at 0x2b (43)
      have hf43 : e.fetch s5 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 43 i12 hs5_load
          hs5_rip rfl (by simp [i12, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i12 s5 := ⟨_, rfl⟩
      have hst12 := step_dec_reg_q .rcx 3 s5 hs5_live
      have hs6_raw_step := hs6_raw; dsimp only [i12] at hs6_raw_step; rw [← hs6_raw_step] at hst12
      obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df, _, hs6_rcx, hs6_other⟩ := hst12
      have hs6_rip : s6.rip = e.base + 0x2e#64 := by
        rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
      have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hs5_load
      have hs6_rcx_eq : s6.regs.get .rcx = BitVec.ofNat 64 rem := by
        rw [hs6_rcx, hs5_other .rcx (by decide)]; simp only [hs4]; rw [hs3_regs, hrcx]
        apply BitVec.eq_of_toNat_eq
        have h1_lt : rem + 1 < 2 ^ 64 := hrem_lt
        have hr_lt : rem < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt]; change 1 ≤ rem + 1; omega))]
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt hr_lt]
        omega
      -- i13: jmp -0x1a at 0x2e (46) -> 0x16 (22)
      have hf46 : e.fetch s6 = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 46 i13 hs6_load
          hs6_rip rfl (by simp [i13, hsz])
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i13 s6 := ⟨_, rfl⟩
      have hcan13 : canonical (s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64) = true := by
        have h22 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + BitVec.ofNat 64 22 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h22]
        exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
      have hs7 : s7 = { s6 with rip := e.base + 0x16#64 } := by
        rw [hs7_raw]; dsimp only [i13]
        rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs6_live]) hcan13]
        have h22 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 0x16#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h22]
      have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
      have hs7_df : s7.flags.df = false := by rw [hs7]; exact hs6_df.trans (hs5_df.trans hs4_df)
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, hs6_mem, hs5_mem, hs4_mem]
      have hs7_rip : s7.rip = e.base + 0x16#64 := by rw [hs7]
      have hs7_rdi : s7.regs.get .rdi = addr a.state := by
        rw [hs7, hs6_other .rdi (by decide), hs5_other .rdi (by decide)]; simp only [hs4]
        rw [hs3_regs, hrdi]
      have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs7, hs6_other .rsi (by decide), hs5_other .rsi (by decide)]; simp only [hs4]
        rw [hs3_regs, hrsi]
      have hs7_rdx : s7.regs.get .rdx = addr a.out := by
        rw [hs7, hs6_other .rdx (by decide), hs5_other .rdx (by decide)]; simp only [hs4]
        rw [hs3_regs, hrdx]
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7, hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
        rw [hs3_regs, hrsp]
      have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs7, hs6_other g (callee_saved_ne_rcx hg), hs5_other g (callee_saved_ne_r8 hg)]
        simp only [hs4]; rw [hs3_regs]; exact hcs g hg
      have hs7_r8 : s7.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
        rw [hs7, hs6_other .r8 (by decide), hs5_r8_eq]
      have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 rem := by rw [hs7]; exact hs6_rcx_eq
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs7, hs6_other .rax (by decide), hs5_other .rax (by decide)]; simp only [hs4]
        rw [hs3_regs, hrax]
      have hih := ih (idx + 1) acc (by omega) hacc_lt (by omega)
        s7 hs7_live hs7_rip hs7_mem hs7_df hs7_rdi hs7_rsi hs7_rcx hs7_r8 hs7_rax
        hs7_rdx hs7_rsp hs7_cs
      obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdi, hsf_rsi, hsf_rdx, hsf_rsp,
        hsf_cs, hobs_rest_rsp, hacc_rest, hout_rest⟩ := hih
      let pre := [i5, i6, i7, i8, i11, i12, i13]
      have hloop_eq : loop1Instrs m a acc idx (rem + 1) = pre ++ loop1Instrs m a acc (idx + 1) rem := by
        simp [loop1Instrs, hmatch, pre]
      have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s7 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hpre_obs : observe s pre =
          [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i11), (s5, i12), (s6, i13)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      have hpre_run : Run e.fetch s ((observe s pre).map fun x => (x.1.rip, x.2)) s7 := by
        rw [hpre_obs]
        refine .step hlive hf22 ?_
        rw [← hs1_raw]; refine .step hs1_live hf25 ?_
        rw [← hs2_raw]; refine .step hs2_live hf27 ?_
        rw [← hs3_raw]; refine .step hs3_live hf31 ?_
        rw [← hs4_raw]; refine .step hs4_live hf39 ?_
        rw [← hs5_raw]; refine .step hs5_live hf43 ?_
        rw [← hs6_raw]; refine .step hs6_live hf46 ?_
        rw [← hs7_raw]; exact .nil s7
      have hfold_eq : (loop1Instrs m a acc idx (rem + 1)).foldl (fun st i => X86.step i st) s =
          (loop1Instrs m a acc (idx + 1) rem).foldl (fun st i => X86.step i st) s7 := by
        rw [hloop_eq, List.foldl_append, hpre_fold]
      have hobs_eq : observe s (loop1Instrs m a acc idx (rem + 1)) =
          observe s pre ++ observe s7 (loop1Instrs m a acc (idx + 1) rem) := by
        rw [hloop_eq, observe_append, hpre_fold]
      rw [hfold_eq]
      refine ⟨?_, loop1Instrs_no_call_ret m a (rem + 1) acc idx,
        hsf_live, hsf_mem, hsf_df, hsf_rdi, hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
      · rw [hobs_eq, List.map_append]; exact Run.append hpre_run hrun_rest
      · intro y hy; rw [hobs_eq, List.mem_append] at hy
        rcases hy with hy | hy
        · rw [hpre_obs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_regs]; exact hrsp
          · simp only [hs4]; rw [hs3_regs, hrsp]
          · rw [hs5_other .rsp (by decide)]; simp only [hs4]; rw [hs3_regs, hrsp]
          · rw [hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
            rw [hs3_regs, hrsp]
        · exact hobs_rest_rsp y hy
      · refine ⟨?_, ?_⟩
        · rw [hobs_eq, accessList, List.flatMap_append]
          have hpre_acc : accessList (observe s pre) =
              [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩] := by
            rw [hpre_obs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i5, i6, i7, i8, i11, i12, i13, hEa7]
            rfl
          change accessList (observe s pre) ++
              accessList (observe s7 (loop1Instrs m a acc (idx + 1) rem)) =
            loop1Accesses m a acc idx (rem + 1)
          rw [hpre_acc, hacc_rest.1]
          simp [loop1Accesses, hmatch]
        · simp [loop1PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hmatch, hobs_eq, hpre_obs, hacc_rest.2]
      · simp only [withdrawalsLoopOutcome, hmatch, ↓reduceIte]
        exact hout_rest

private theorem paymentsLoopOutcome_succ (m : Lantern.Reference.Memory) (a : Args)
    (acc idx rem : Nat) :
    paymentsLoopOutcome m a acc idx (rem + 1) =
      if paymentBuilderIndex m a idx = builderIndexVal m a then
        if acc + paymentAmount m a idx < 2 ^ 64 then
          paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) rem
        else none
      else paymentsLoopOutcome m a acc (idx + 1) rem := rfl

private theorem eval_loop2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hm_all : ∀ p, e.cpu.mem.read p = m p)
    (hstate : Fits a.state (beaconStateMinBytes a.preset)) :
    ∀ (rem' idx acc : Nat),
      idx + (rem' + 1) = paymentsCount a.preset →
      acc < 2 ^ 64 →
      ∀ (s : Cpu),
        s.ms = none →
        s.rip = e.base + 0x3c#64 →
        s.mem = e.cpu.mem →
        s.flags.df = false →
        s.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) →
        s.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) →
        s.regs.get .r8 = addr (paymentAddr a idx) →
        s.regs.get .rax = BitVec.ofNat 64 acc →
        s.regs.get .rdx = addr a.out →
        s.regs.get .rsp = e.cpu.regs.get .rsp →
        (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
        let sf := (loop2Instrs m a acc idx rem').foldl (fun st i => X86.step i st) s
        Run e.fetch s ((observe s (loop2Instrs m a acc idx rem')).map fun x => (x.1.rip, x.2)) sf ∧
        (∀ x ∈ loop2Instrs m a acc idx rem', isReturn x = false ∧ isCall x = false) ∧
        sf.ms = none ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
        sf.regs.get .rdx = addr a.out ∧
        sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
        (∀ y ∈ observe s (loop2Instrs m a acc idx rem'), y.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        (accessList (observe s (loop2Instrs m a acc idx rem')) = loop2Accesses m a acc idx rem' ∧
          (observe s (loop2Instrs m a acc idx rem')).map (fun pair => pair.1.rip) =
            loop2PCs e.base m a acc idx rem') ∧
        match paymentsLoopOutcome m a acc idx (rem' + 1) with
        | some total => sf.rip = e.base + 0x51#64 ∧ sf.regs.get .rax = BitVec.ofNat 64 total
        | none => sf.rip = e.base + 0x57#64 := by
  intro rem'
  induction rem' with
  | zero =>
    intro idx acc hsum hacc_lt s hlive hrip hsmem hdf hrsi hrcx hr8 hrax hrdx hrsp hcs
    have hsz : (presetBytes a.preset).size = 93 := presetBytes_size a.preset
    have hidx : idx < paymentsCount a.preset := by omega
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    -- i16: cmp 0x28(%r8), %rsi at 0x3c (60)
    have hf60 : e.fetch s = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 60 i16 hload hrip rfl
        (by simp [i16, hsz])
    have hEa16 : Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4) =
        addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hr8, paymentBuilderIndexOffset,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
    have hRead16 : s.mem.readSize .q (addr (paymentAddr a idx + paymentBuilderIndexOffset)) =
        BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hsmem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
        (fits_payment_field a hstate hidx (by decide))
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i16 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.sub .q (BitVec.ofNat 64 (builderIndexVal m a))
          (BitVec.ofNat 64 (paymentBuilderIndex m a idx)) s.flags,
        rip := e.base + 0x40#64 } := by
      rw [hs1_raw]; dsimp only [i16]
      rw [step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x28#64 } 4 s hlive rfl,
        getReg_q, hrsi, hEa16, hRead16]
      have h64 : s.rip + BitVec.ofNat 64 4 = e.base + 0x40#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [h64]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 0x40#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, hsmem]
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    have hs1_regs : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [hs1]
    have hs1_df : s1.flags.df = false := by rw [hs1]; exact hdf
    have hzf1 : s1.flags.zf = decide (paymentBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs1, zf_sub_q]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hv_lt : builderIndexVal m a < 2 ^ 64 := GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have he_lt : paymentBuilderIndex m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt he_lt] at ht
        exact ht.symm
      · intro h; rw [h]
    -- i17: jne +0x06 at 0x40 (64)
    have hf64 : e.fetch s1 = some i17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 64 i17 hs1_load
        hs1_rip rfl (by simp [i17, hsz])
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = false := by rw [cc_ne_of_zf, hzf1]; simp [hmatch]
      have hs2 : s2 = { s1 with rip := e.base + 0x42#64 } := by
        rw [hs2_raw]; dsimp only [i17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun hc => by rw [hcc_ne] at hc; cases hc)]
        have h66 : s1.rip + BitVec.ofNat 64 2 = e.base + 0x42#64 := by
          rw [hs1_rip, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, Bool.false_eq_true, ite_false, h66]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = e.base + 0x42#64 := by rw [hs2]
      have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem]
      have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
      have hs2_regs : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [hs2]; exact hs1_regs g
      have hs2_df : s2.flags.df = false := by rw [hs2]; exact hs1_df
      -- i18: add 0x20(%r8), %rax at 0x42 (66)
      have hf66 : e.fetch s2 = some i18 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 66 i18 hs2_load
          hs2_rip rfl (by simp [i18, hsz])
      have hEa18 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
          addr (paymentAddr a idx + paymentAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_regs, hr8,
          paymentAmountOffset, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
      have hRead18 : s2.mem.readSize .q (addr (paymentAddr a idx + paymentAmountOffset)) =
          BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs2_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
          (fits_payment_field a hstate hidx (by decide))
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i18 s2 := ⟨_, rfl⟩
      have hs3 : s3 = { s2 with
          regs := s2.regs.set .rax (BitVec.ofNat 64 acc + BitVec.ofNat 64 (paymentAmount m a idx)),
          flags := Flags.add .q (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (paymentAmount m a idx)) s2.flags,
          rip := e.base + 0x46#64 } := by
        rw [hs3_raw]; dsimp only [i18]
        rw [step_add_reg_mem_q .rax { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live rfl,
          hs2_regs, hrax, hEa18, hRead18]
        have h70 : s2.rip + BitVec.ofNat 64 4 = e.base + 0x46#64 := by
          rw [hs2_rip, BitVec.add_assoc]; congr 1
        rw [h70]
      have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
      have hs3_rip : s3.rip = e.base + 0x46#64 := by rw [hs3]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, hs2_mem]
      have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
      have hs3_df : s3.flags.df = false := by rw [hs3]; exact hs2_df
      have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
        rw [hs3, regs_set_same, ← BitVec.ofNat_add]
      have hs3_other : ∀ g, g ≠ .rax → s3.regs.get g = s.regs.get g := fun g hg => by
        rw [hs3, regs_set_ne _ _ _ hg.symm]; exact hs2_regs g
      have hamt_lt : paymentAmount m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have hcf3 : s3.flags.cf = decide (2 ^ 64 ≤ acc + paymentAmount m a idx) := by
        rw [hs3, cf_add_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      -- i19: jb +0x0f at 0x46 (70) -> 0x57 (87)
      have hf70 : e.fetch s3 = some i19 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 70 i19 hs3_load
          hs3_rip rfl (by simp [i19, hsz])
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = false := by rw [cc_b_of_cf, hcf3]; simp [hstep]
        have hs4 : s4 = { s3 with rip := e.base + 0x48#64 } := by
          rw [hs4_raw]; dsimp only [i19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun hc => by rw [hcc_b] at hc; cases hc)]
          have h72 : s3.rip + BitVec.ofNat 64 2 = e.base + 0x48#64 := by
            rw [hs3_rip, BitVec.add_assoc]; congr 1
          simp only [hcc_b, Bool.false_eq_true, ite_false, h72]
        have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
        have hs4_rip : s4.rip = e.base + 0x48#64 := by rw [hs4]
        have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
        have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
        have hs4_df : s4.flags.df = false := by rw [hs4]; exact hs3_df
        -- i20: add $0x38, %r8 at 0x48 (72)
        have hf72 : e.fetch s4 = some i20 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 72 i20 hs4_load
            hs4_rip rfl (by simp [i20, hsz])
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i20 s4 := ⟨_, rfl⟩
        have hst20 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s4 hs4_live
        have hs5_raw_step := hs5_raw; dsimp only [i20] at hs5_raw_step; rw [← hs5_raw_step] at hst20
        obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, _, hs5_other⟩ := hst20
        have hs5_rip : s5.rip = e.base + 0x4c#64 := by
          rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
        have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hs4_load
        -- i21: dec %rcx at 0x4c (76)
        have hf76 : e.fetch s5 = some i21 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 76 i21 hs5_load
            hs5_rip rfl (by simp [i21, hsz])
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
        have hst21 := step_dec_reg_q .rcx 3 s5 hs5_live
        have hs6_raw_step := hs6_raw; dsimp only [i21] at hs6_raw_step; rw [← hs6_raw_step] at hst21
        obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df, hs6_zf, _, hs6_other⟩ := hst21
        have hs6_rip : s6.rip = e.base + 0x4f#64 := by
          rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hs5_load
        have hzf6 : s6.flags.zf = true := by
          rw [hs6_zf, hs5_other .rcx (by decide)]; simp only [hs4]; rw [hs3_other .rcx (by decide), hrcx]
          decide
        -- i22: jne -0x15 (not taken -> 0x51 = 81)
        have hf79 : e.fetch s6 = some i22 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 79 i22 hs6_load
            hs6_rip rfl (by simp [i22, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i22 s6 := ⟨_, rfl⟩
        have hcc_ne2 : Cc.eval .ne s6.flags = false := by rw [cc_ne_of_zf, hzf6]; rfl
        have hs7 : s7 = { s6 with rip := e.base + 0x51#64 } := by
          rw [hs7_raw]; dsimp only [i22]
          rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs6_live])
            (fun hc => by rw [hcc_ne2] at hc; cases hc)]
          have h81 : s6.rip + BitVec.ofNat 64 2 = e.base + 0x51#64 := by
            rw [hs6_rip, BitVec.add_assoc]; congr 1
          simp only [hcc_ne2, Bool.false_eq_true, ite_false, h81]
        have hloop_eq : loop2Instrs m a acc idx 0 = [i16, i17, i18, i19, i20, i21, i22] := by
          simp [loop2Instrs, hmatch, hstep]
        have hfold : (loop2Instrs m a acc idx 0).foldl (fun st i => X86.step i st) s = s7 := by
          rw [hloop_eq]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
            ← hs5_raw, ← hs6_raw, ← hs7_raw]
        have hobs : observe s (loop2Instrs m a acc idx 0) =
            [(s, i16), (s1, i17), (s2, i18), (s3, i19), (s4, i20), (s5, i21), (s6, i22)] := by
          rw [hloop_eq]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw,
            ← hs4_raw, ← hs5_raw, ← hs6_raw]
        rw [hfold]
        refine ⟨?_, loop2Instrs_no_call_ret m a 0 acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hobs]
          refine .step hlive hf60 ?_
          rw [← hs1_raw]; refine .step hs1_live hf64 ?_
          rw [← hs2_raw]; refine .step hs2_live hf66 ?_
          rw [← hs3_raw]; refine .step hs3_live hf70 ?_
          rw [← hs4_raw]; refine .step hs4_live hf72 ?_
          rw [← hs5_raw]; refine .step hs5_live hf76 ?_
          rw [← hs6_raw]; refine .step hs6_live hf79 ?_
          rw [← hs7_raw]; exact .nil s7
        · rw [hs7]; exact hs6_live
        · rw [hs7, hs6_mem, hs5_mem, hs4_mem]
        · rw [hs7]; exact hs6_df.trans (hs5_df.trans hs4_df)
        · rw [hs7, hs6_other .rdx (by decide), hs5_other .rdx (by decide)]; simp only [hs4]
          rw [hs3_other .rdx (by decide), hrdx]
        · rw [hs7, hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
          rw [hs3_other .rsp (by decide), hrsp]
        · intro g hg
          rw [hs7, hs6_other g (callee_saved_ne_rcx hg), hs5_other g (callee_saved_ne_r8 hg)]
          simp only [hs4]; rw [hs3_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        · intro y hy; rw [hobs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_other .rsp (by decide), hrsp]
          · simp only [hs4]; rw [hs3_other .rsp (by decide), hrsp]
          · rw [hs5_other .rsp (by decide)]; simp only [hs4]; rw [hs3_other .rsp (by decide), hrsp]
          · rw [hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
            rw [hs3_other .rsp (by decide), hrsp]
        · refine ⟨?_, ?_⟩
          · rw [hobs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i16, i17, i18, i19, i20, i21, i22, hEa16, hEa18,
              loop2Accesses, hmatch, ite_true]
            rfl
          · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hmatch, hstep, hobs]
        · rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, hstep, ↓reduceIte]
          exact ⟨by rw [hs7], by
            rw [hs7, hs6_other .rax (by decide), hs5_other .rax (by decide)]; simp only [hs4]; exact hs3_rax⟩
      · -- Overflow in last iteration of loop 2
        obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = true := by rw [cc_b_of_cf, hcf3, decide_eq_true (by omega)]
        have hcan19 : canonical (s3.rip + BitVec.ofNat 64 2 + 0x0f#64) = true := by
          have h87 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + BitVec.ofNat 64 87 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h87]
          exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
        have hs4 : s4 = { s3 with rip := e.base + 0x57#64 } := by
          rw [hs4_raw]; dsimp only [i19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19)]
          have h87 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + 0x57#64 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [hcc_b, ↓reduceIte, h87]
        have hloop_eq : loop2Instrs m a acc idx 0 = [i16, i17, i18, i19] := by
          simp [loop2Instrs, hmatch, hstep]
        have hfold : (loop2Instrs m a acc idx 0).foldl (fun st i => X86.step i st) s = s4 := by
          rw [hloop_eq]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
        have hobs : observe s (loop2Instrs m a acc idx 0) =
            [(s, i16), (s1, i17), (s2, i18), (s3, i19)] := by
          rw [hloop_eq]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
        rw [hfold]
        refine ⟨?_, loop2Instrs_no_call_ret m a 0 acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hobs]
          refine .step hlive hf60 ?_
          rw [← hs1_raw]; refine .step hs1_live hf64 ?_
          rw [← hs2_raw]; refine .step hs2_live hf66 ?_
          rw [← hs3_raw]; refine .step hs3_live hf70 ?_
          rw [← hs4_raw]; exact .nil s4
        · rw [hs4]; exact hs3_live
        · rw [hs4, hs3_mem]
        · rw [hs4]; exact hs3_df
        · rw [hs4, hs3_other .rdx (by decide), hrdx]
        · rw [hs4, hs3_other .rsp (by decide), hrsp]
        · intro g hg; rw [hs4, hs3_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        · intro y hy; rw [hobs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_other .rsp (by decide), hrsp]
        · refine ⟨?_, ?_⟩
          · rw [hobs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i16, i17, i18, i19, hEa16, hEa18, loop2Accesses,
              hmatch, ite_true]
            rfl
          · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hmatch, hstep, hobs]
        · rw [paymentsLoopOutcome_succ]; simp only [hmatch, hstep, ite_true, ite_false]; rw [hs4]
    · -- No match in last iteration of loop 2
      obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = true := by rw [cc_ne_of_zf, hzf1, decide_eq_false hmatch]; rfl
      have hcan17 : canonical (s1.rip + BitVec.ofNat 64 2 + 0x06#64) = true := by
        have h72 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + BitVec.ofNat 64 72 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h72]
        exact bytesLoaded_canonical_at hload0 72 (by rw [hsz]; decide)
      have hs2 : s2 = { s1 with rip := e.base + 0x48#64 } := by
        rw [hs2_raw]; dsimp only [i17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17)]
        have h72 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + 0x48#64 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, ↓reduceIte, h72]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = e.base + 0x48#64 := by rw [hs2]
      have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem]
      have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
      have hs2_df : s2.flags.df = false := by rw [hs2]; exact hs1_df
      -- i20: add $0x38, %r8 at 0x48 (72)
      have hf72 : e.fetch s2 = some i20 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 72 i20 hs2_load
          hs2_rip rfl (by simp [i20, hsz])
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i20 s2 := ⟨_, rfl⟩
      have hst20 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s2 hs2_live
      have hs3_raw_step := hs3_raw; dsimp only [i20] at hs3_raw_step; rw [← hs3_raw_step] at hst20
      obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df, _, hs3_other⟩ := hst20
      have hs3_rip : s3.rip = e.base + 0x4c#64 := by
        rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hs2_load
      -- i21: dec %rcx at 0x4c (76)
      have hf76 : e.fetch s3 = some i21 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 76 i21 hs3_load
          hs3_rip rfl (by simp [i21, hsz])
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i21 s3 := ⟨_, rfl⟩
      have hst21 := step_dec_reg_q .rcx 3 s3 hs3_live
      have hs4_raw_step := hs4_raw; dsimp only [i21] at hs4_raw_step; rw [← hs4_raw_step] at hst21
      obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_zf, _, hs4_other⟩ := hst21
      have hs4_rip : s4.rip = e.base + 0x4f#64 := by
        rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hs3_load
      have hzf4 : s4.flags.zf = true := by
        rw [hs4_zf, hs3_other .rcx (by decide)]; simp only [hs2]; rw [hs1_regs, hrcx]; decide
      -- i22: jne -0x15 (not taken -> 0x51 = 81)
      have hf79 : e.fetch s4 = some i22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 79 i22 hs4_load
          hs4_rip rfl (by simp [i22, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i22 s4 := ⟨_, rfl⟩
      have hcc_ne2 : Cc.eval .ne s4.flags = false := by rw [cc_ne_of_zf, hzf4]; rfl
      have hs5 : s5 = { s4 with rip := e.base + 0x51#64 } := by
        rw [hs5_raw]; dsimp only [i22]
        rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs4_live])
          (fun hc => by rw [hcc_ne2] at hc; cases hc)]
        have h81 : s4.rip + BitVec.ofNat 64 2 = e.base + 0x51#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        simp only [hcc_ne2, Bool.false_eq_true, ite_false, h81]
      have hloop_eq : loop2Instrs m a acc idx 0 = [i16, i17, i20, i21, i22] := by
        simp [loop2Instrs, hmatch]
      have hfold : (loop2Instrs m a acc idx 0).foldl (fun st i => X86.step i st) s = s5 := by
        rw [hloop_eq]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
      have hobs : observe s (loop2Instrs m a acc idx 0) =
          [(s, i16), (s1, i17), (s2, i20), (s3, i21), (s4, i22)] := by
        rw [hloop_eq]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
      rw [hfold]
      refine ⟨?_, loop2Instrs_no_call_ret m a 0 acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hobs]
        refine .step hlive hf60 ?_
        rw [← hs1_raw]; refine .step hs1_live hf64 ?_
        rw [← hs2_raw]; refine .step hs2_live hf72 ?_
        rw [← hs3_raw]; refine .step hs3_live hf76 ?_
        rw [← hs4_raw]; refine .step hs4_live hf79 ?_
        rw [← hs5_raw]; exact .nil s5
      · rw [hs5]; exact hs4_live
      · rw [hs5, hs4_mem, hs3_mem, hs2_mem]
      · rw [hs5]; exact hs4_df.trans (hs3_df.trans hs2_df)
      · rw [hs5, hs4_other .rdx (by decide), hs3_other .rdx (by decide)]; simp only [hs2]
        rw [hs1_regs, hrdx]
      · rw [hs5, hs4_other .rsp (by decide), hs3_other .rsp (by decide)]; simp only [hs2]
        rw [hs1_regs, hrsp]
      · intro g hg
        rw [hs5, hs4_other g (callee_saved_ne_rcx hg), hs3_other g (callee_saved_ne_r8 hg)]
        simp only [hs2]; rw [hs1_regs]; exact hcs g hg
      · intro y hy; rw [hobs] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact hrsp
        · rw [hs1_regs]; exact hrsp
        · simp only [hs2]; rw [hs1_regs, hrsp]
        · rw [hs3_other .rsp (by decide)]; simp only [hs2]; rw [hs1_regs, hrsp]
        · rw [hs4_other .rsp (by decide), hs3_other .rsp (by decide)]; simp only [hs2]
          rw [hs1_regs, hrsp]
      · refine ⟨?_, ?_⟩
        · rw [hobs]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i16, i17, i20, i21, i22, hEa16, loop2Accesses,
            hmatch, ite_false]
          rfl
        · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hmatch, hobs]
      · rw [paymentsLoopOutcome_succ]; simp only [paymentsLoopOutcome, hmatch, ↓reduceIte]
        exact ⟨by rw [hs5], by
          rw [hs5, hs4_other .rax (by decide), hs3_other .rax (by decide)]; simp only [hs2]
          rw [hs1_regs, hrax]⟩
  | succ rem' ih =>
    intro idx acc hsum hacc_lt s hlive hrip hsmem hdf hrsi hrcx hr8 hrax hrdx hrsp hcs
    have hsz : (presetBytes a.preset).size = 93 := presetBytes_size a.preset
    have hidx : idx < paymentsCount a.preset := by omega
    have hrem_lt : rem' + 2 < 2 ^ 64 := by
      have hpc : paymentsCount a.preset ≤ 64 := by cases a.preset <;> decide
      omega
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    -- i16: cmp 0x28(%r8), %rsi at 0x3c (60)
    have hf60 : e.fetch s = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 60 i16 hload hrip rfl
        (by simp [i16, hsz])
    have hEa16 : Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4) =
        addr (paymentAddr a idx + paymentBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hr8, paymentBuilderIndexOffset,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
    have hRead16 : s.mem.readSize .q (addr (paymentAddr a idx + paymentBuilderIndexOffset)) =
        BitVec.ofNat 64 (paymentBuilderIndex m a idx) := by
      rw [hsmem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
        (fits_payment_field a hstate hidx (by decide))
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i16 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.sub .q (BitVec.ofNat 64 (builderIndexVal m a))
          (BitVec.ofNat 64 (paymentBuilderIndex m a idx)) s.flags,
        rip := e.base + 0x40#64 } := by
      rw [hs1_raw]; dsimp only [i16]
      rw [step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x28#64 } 4 s hlive rfl,
        getReg_q, hrsi, hEa16, hRead16]
      have h64 : s.rip + BitVec.ofNat 64 4 = e.base + 0x40#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [h64]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 0x40#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, hsmem]
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    have hs1_regs : ∀ g, s1.regs.get g = s.regs.get g := fun g => by rw [hs1]
    have hs1_df : s1.flags.df = false := by rw [hs1]; exact hdf
    have hzf1 : s1.flags.zf = decide (paymentBuilderIndex m a idx = builderIndexVal m a) := by
      rw [hs1, zf_sub_q]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hv_lt : builderIndexVal m a < 2 ^ 64 := GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have he_lt : paymentBuilderIndex m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt he_lt] at ht
        exact ht.symm
      · intro h; rw [h]
    -- i17: jne +0x06 at 0x40 (64)
    have hf64 : e.fetch s1 = some i17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 64 i17 hs1_load
        hs1_rip rfl (by simp [i17, hsz])
    by_cases hmatch : paymentBuilderIndex m a idx = builderIndexVal m a
    · obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = false := by rw [cc_ne_of_zf, hzf1]; simp [hmatch]
      have hs2 : s2 = { s1 with rip := e.base + 0x42#64 } := by
        rw [hs2_raw]; dsimp only [i17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun hc => by rw [hcc_ne] at hc; cases hc)]
        have h66 : s1.rip + BitVec.ofNat 64 2 = e.base + 0x42#64 := by
          rw [hs1_rip, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, Bool.false_eq_true, ite_false, h66]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = e.base + 0x42#64 := by rw [hs2]
      have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem]
      have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
      have hs2_regs : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [hs2]; exact hs1_regs g
      have hs2_df : s2.flags.df = false := by rw [hs2]; exact hs1_df
      -- i18: add 0x20(%r8), %rax at 0x42 (66)
      have hf66 : e.fetch s2 = some i18 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 66 i18 hs2_load
          hs2_rip rfl (by simp [i18, hsz])
      have hEa18 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
          addr (paymentAddr a idx + paymentAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_regs, hr8,
          paymentAmountOffset, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
      have hRead18 : s2.mem.readSize .q (addr (paymentAddr a idx + paymentAmountOffset)) =
          BitVec.ofNat 64 (paymentAmount m a idx) := by
        rw [hs2_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
          (fits_payment_field a hstate hidx (by decide))
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i18 s2 := ⟨_, rfl⟩
      have hs3 : s3 = { s2 with
          regs := s2.regs.set .rax (BitVec.ofNat 64 acc + BitVec.ofNat 64 (paymentAmount m a idx)),
          flags := Flags.add .q (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (paymentAmount m a idx)) s2.flags,
          rip := e.base + 0x46#64 } := by
        rw [hs3_raw]; dsimp only [i18]
        rw [step_add_reg_mem_q .rax { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live rfl,
          hs2_regs, hrax, hEa18, hRead18]
        have h70 : s2.rip + BitVec.ofNat 64 4 = e.base + 0x46#64 := by
          rw [hs2_rip, BitVec.add_assoc]; congr 1
        rw [h70]
      have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
      have hs3_rip : s3.rip = e.base + 0x46#64 := by rw [hs3]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, hs2_mem]
      have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
      have hs3_df : s3.flags.df = false := by rw [hs3]; exact hs2_df
      have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
        rw [hs3, regs_set_same, ← BitVec.ofNat_add]
      have hs3_other : ∀ g, g ≠ .rax → s3.regs.get g = s.regs.get g := fun g hg => by
        rw [hs3, regs_set_ne _ _ _ hg.symm]; exact hs2_regs g
      have hamt_lt : paymentAmount m a idx < 2 ^ 64 :=
        GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
      have hcf3 : s3.flags.cf = decide (2 ^ 64 ≤ acc + paymentAmount m a idx) := by
        rw [hs3, cf_add_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      -- i19: jb +0x0f at 0x46 (70) -> 0x57 (87)
      have hf70 : e.fetch s3 = some i19 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 70 i19 hs3_load
          hs3_rip rfl (by simp [i19, hsz])
      by_cases hstep : acc + paymentAmount m a idx < 2 ^ 64
      · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = false := by rw [cc_b_of_cf, hcf3]; simp [hstep]
        have hs4 : s4 = { s3 with rip := e.base + 0x48#64 } := by
          rw [hs4_raw]; dsimp only [i19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun hc => by rw [hcc_b] at hc; cases hc)]
          have h72 : s3.rip + BitVec.ofNat 64 2 = e.base + 0x48#64 := by
            rw [hs3_rip, BitVec.add_assoc]; congr 1
          simp only [hcc_b, Bool.false_eq_true, ite_false, h72]
        have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
        have hs4_rip : s4.rip = e.base + 0x48#64 := by rw [hs4]
        have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
        have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
        have hs4_df : s4.flags.df = false := by rw [hs4]; exact hs3_df
        -- i20: add $0x38, %r8 at 0x48 (72)
        have hf72 : e.fetch s4 = some i20 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 72 i20 hs4_load
            hs4_rip rfl (by simp [i20, hsz])
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i20 s4 := ⟨_, rfl⟩
        have hst20 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s4 hs4_live
        have hs5_raw_step := hs5_raw; dsimp only [i20] at hs5_raw_step; rw [← hs5_raw_step] at hst20
        obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_r8, hs5_other⟩ := hst20
        have hs5_rip : s5.rip = e.base + 0x4c#64 := by
          rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
        have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hs4_load
        have hs5_r8_eq : s5.regs.get .r8 = addr (paymentAddr a (idx + 1)) := by
          rw [hs5_r8]; simp only [hs4]; rw [hs3_other .r8 (by decide), hr8]
          have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
            unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          rw [← BitVec.ofNat_add, hpn]
        -- i21: dec %rcx at 0x4c (76)
        have hf76 : e.fetch s5 = some i21 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 76 i21 hs5_load
            hs5_rip rfl (by simp [i21, hsz])
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
        have hst21 := step_dec_reg_q .rcx 3 s5 hs5_live
        have hs6_raw_step := hs6_raw; dsimp only [i21] at hs6_raw_step; rw [← hs6_raw_step] at hst21
        obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df, hs6_zf, hs6_rcx, hs6_other⟩ := hst21
        have hs6_rip : s6.rip = e.base + 0x4f#64 := by
          rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hs5_load
        have hs6_rcx_eq : s6.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by
          rw [hs6_rcx, hs5_other .rcx (by decide)]; simp only [hs4]
          rw [hs3_other .rcx (by decide), hrcx]
          apply BitVec.eq_of_toNat_eq
          have hr1_lt : rem' + 1 < 2 ^ 64 := by omega
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]; change 1 ≤ rem' + 1 + 1; omega))]
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt hr1_lt]
          omega
        have hzf6 : s6.flags.zf = false := by
          rw [hs6_zf, hs5_other .rcx (by decide)]; simp only [hs4]
          rw [hs3_other .rcx (by decide), hrcx, decide_eq_false_iff_not]
          intro h1
          have ht := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
          change rem' + 2 = 1 at ht
          omega
        -- i22: jne -0x15 (taken -> 0x3c = 60)
        have hf79 : e.fetch s6 = some i22 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 79 i22 hs6_load
            hs6_rip rfl (by simp [i22, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i22 s6 := ⟨_, rfl⟩
        have hcc_ne2 : Cc.eval .ne s6.flags = true := by rw [cc_ne_of_zf, hzf6]; rfl
        have hcan22 : canonical (s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64) = true := by
          have h60 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = e.base + BitVec.ofNat 64 60 := by
            rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h60]
          exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
        have hs7 : s7 = { s6 with rip := e.base + 0x3c#64 } := by
          rw [hs7_raw]; dsimp only [i22]
          rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs6_live]) (fun _ => hcan22)]
          have h60 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = e.base + 0x3c#64 := by
            rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [hcc_ne2, ↓reduceIte, h60]
        have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
        have hs7_df : s7.flags.df = false := by rw [hs7]; exact hs6_df.trans (hs5_df.trans hs4_df)
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, hs6_mem, hs5_mem, hs4_mem]
        have hs7_rip : s7.rip = e.base + 0x3c#64 := by rw [hs7]
        have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
          rw [hs7, hs6_other .rsi (by decide), hs5_other .rsi (by decide)]; simp only [hs4]
          rw [hs3_other .rsi (by decide), hrsi]
        have hs7_rdx : s7.regs.get .rdx = addr a.out := by
          rw [hs7, hs6_other .rdx (by decide), hs5_other .rdx (by decide)]; simp only [hs4]
          rw [hs3_other .rdx (by decide), hrdx]
        have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs7, hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
          rw [hs3_other .rsp (by decide), hrsp]
        have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs7, hs6_other g (callee_saved_ne_rcx hg), hs5_other g (callee_saved_ne_r8 hg)]
          simp only [hs4]; rw [hs3_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        have hs7_r8 : s7.regs.get .r8 = addr (paymentAddr a (idx + 1)) := by
          rw [hs7, hs6_other .r8 (by decide), hs5_r8_eq]
        have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by rw [hs7]; exact hs6_rcx_eq
        have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (acc + paymentAmount m a idx) := by
          rw [hs7, hs6_other .rax (by decide), hs5_other .rax (by decide)]; simp only [hs4]
          exact hs3_rax
        have hih := ih (idx + 1) (acc + paymentAmount m a idx) (by omega) hstep
          s7 hs7_live hs7_rip hs7_mem hs7_df hs7_rsi hs7_rcx hs7_r8 hs7_rax
          hs7_rdx hs7_rsp hs7_cs
        obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs,
          hobs_rest_rsp, hacc_rest, hout_rest⟩ := hih
        let pre := [i16, i17, i18, i19, i20, i21, i22]
        have hloop_eq : loop2Instrs m a acc idx (rem' + 1) =
            pre ++ loop2Instrs m a (acc + paymentAmount m a idx) (idx + 1) rem' := by
          simp [loop2Instrs, hmatch, hstep, pre]
        have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s7 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
        have hpre_obs : observe s pre =
            [(s, i16), (s1, i17), (s2, i18), (s3, i19), (s4, i20), (s5, i21), (s6, i22)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hpre_run : Run e.fetch s ((observe s pre).map fun x => (x.1.rip, x.2)) s7 := by
          rw [hpre_obs]
          refine .step hlive hf60 ?_
          rw [← hs1_raw]; refine .step hs1_live hf64 ?_
          rw [← hs2_raw]; refine .step hs2_live hf66 ?_
          rw [← hs3_raw]; refine .step hs3_live hf70 ?_
          rw [← hs4_raw]; refine .step hs4_live hf72 ?_
          rw [← hs5_raw]; refine .step hs5_live hf76 ?_
          rw [← hs6_raw]; refine .step hs6_live hf79 ?_
          rw [← hs7_raw]; exact .nil s7
        have hfold_eq : (loop2Instrs m a acc idx (rem' + 1)).foldl (fun st i => X86.step i st) s =
            (loop2Instrs m a (acc + paymentAmount m a idx) (idx + 1) rem').foldl
              (fun st i => X86.step i st) s7 := by
          rw [hloop_eq, List.foldl_append, hpre_fold]
        have hobs_eq : observe s (loop2Instrs m a acc idx (rem' + 1)) =
            observe s pre ++ observe s7 (loop2Instrs m a (acc + paymentAmount m a idx) (idx + 1) rem') := by
          rw [hloop_eq, observe_append, hpre_fold]
        rw [hfold_eq]
        refine ⟨?_, loop2Instrs_no_call_ret m a (rem' + 1) acc idx,
          hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
        · rw [hobs_eq, List.map_append]; exact Run.append hpre_run hrun_rest
        · intro y hy; rw [hobs_eq, List.mem_append] at hy
          rcases hy with hy | hy
          · rw [hpre_obs] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_regs]; exact hrsp
            · rw [hs2_regs]; exact hrsp
            · rw [hs3_other .rsp (by decide), hrsp]
            · simp only [hs4]; rw [hs3_other .rsp (by decide), hrsp]
            · rw [hs5_other .rsp (by decide)]; simp only [hs4]; rw [hs3_other .rsp (by decide), hrsp]
            · rw [hs6_other .rsp (by decide), hs5_other .rsp (by decide)]; simp only [hs4]
              rw [hs3_other .rsp (by decide), hrsp]
          · exact hobs_rest_rsp y hy
        · refine ⟨?_, ?_⟩
          · rw [hobs_eq, accessList, List.flatMap_append]
            have hpre_acc : accessList (observe s pre) =
                [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩,
                 ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩] := by
              rw [hpre_obs]
              simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
                dataAccesses, operandAccess, i16, i17, i18, i19, i20, i21, i22, hEa16, hEa18]
              rfl
            change accessList (observe s pre) ++
                accessList (observe s7 (loop2Instrs m a (acc + paymentAmount m a idx) (idx + 1) rem')) =
              loop2Accesses m a acc idx (rem' + 1)
            rw [hpre_acc, hacc_rest.1]
            simp [loop2Accesses, hmatch, hstep]
          · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hmatch, hstep, hobs_eq, hpre_obs, hacc_rest.2]
        · rw [paymentsLoopOutcome_succ]
          simp only [hmatch, hstep, ite_true]
          cases hpo : paymentsLoopOutcome m a (acc + paymentAmount m a idx) (idx + 1) (rem' + 1) with
          | some total => rw [hpo] at hout_rest; exact hout_rest
          | none => rw [hpo] at hout_rest; exact hout_rest
      · -- Overflow in loop 2
        obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = true := by rw [cc_b_of_cf, hcf3, decide_eq_true (by omega)]
        have hcan19 : canonical (s3.rip + BitVec.ofNat 64 2 + 0x0f#64) = true := by
          have h87 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + BitVec.ofNat 64 87 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h87]
          exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
        have hs4 : s4 = { s3 with rip := e.base + 0x57#64 } := by
          rw [hs4_raw]; dsimp only [i19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19)]
          have h87 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + 0x57#64 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [hcc_b, ↓reduceIte, h87]
        have hloop_eq : loop2Instrs m a acc idx (rem' + 1) = [i16, i17, i18, i19] := by
          simp [loop2Instrs, hmatch, hstep]
        have hfold : (loop2Instrs m a acc idx (rem' + 1)).foldl (fun st i => X86.step i st) s = s4 := by
          rw [hloop_eq]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
        have hobs : observe s (loop2Instrs m a acc idx (rem' + 1)) =
            [(s, i16), (s1, i17), (s2, i18), (s3, i19)] := by
          rw [hloop_eq]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
        rw [hfold]
        refine ⟨?_, loop2Instrs_no_call_ret m a (rem' + 1) acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hobs]
          refine .step hlive hf60 ?_
          rw [← hs1_raw]; refine .step hs1_live hf64 ?_
          rw [← hs2_raw]; refine .step hs2_live hf66 ?_
          rw [← hs3_raw]; refine .step hs3_live hf70 ?_
          rw [← hs4_raw]; exact .nil s4
        · rw [hs4]; exact hs3_live
        · rw [hs4, hs3_mem]
        · rw [hs4]; exact hs3_df
        · rw [hs4, hs3_other .rdx (by decide), hrdx]
        · rw [hs4, hs3_other .rsp (by decide), hrsp]
        · intro g hg; rw [hs4, hs3_other g (callee_saved_ne_rax hg)]; exact hcs g hg
        · intro y hy; rw [hobs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_other .rsp (by decide), hrsp]
        · refine ⟨?_, ?_⟩
          · rw [hobs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i16, i17, i18, i19, hEa16, hEa18, loop2Accesses,
              hmatch, hstep, ite_false]
            rfl
          · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hmatch, hstep, hobs]
        · rw [paymentsLoopOutcome_succ]; simp only [hmatch, hstep, ite_true, ite_false]; rw [hs4]
    · -- No match in loop 2
      obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = true := by rw [cc_ne_of_zf, hzf1, decide_eq_false hmatch]; rfl
      have hcan17 : canonical (s1.rip + BitVec.ofNat 64 2 + 0x06#64) = true := by
        have h72 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + BitVec.ofNat 64 72 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h72]
        exact bytesLoaded_canonical_at hload0 72 (by rw [hsz]; decide)
      have hs2 : s2 = { s1 with rip := e.base + 0x48#64 } := by
        rw [hs2_raw]; dsimp only [i17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17)]
        have h72 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + 0x48#64 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [hcc_ne, ↓reduceIte, h72]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = e.base + 0x48#64 := by rw [hs2]
      have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem]
      have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
      have hs2_df : s2.flags.df = false := by rw [hs2]; exact hs1_df
      -- i20: add $0x38, %r8 at 0x48 (72)
      have hf72 : e.fetch s2 = some i20 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 72 i20 hs2_load
          hs2_rip rfl (by simp [i20, hsz])
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i20 s2 := ⟨_, rfl⟩
      have hst20 := step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s2 hs2_live
      have hs3_raw_step := hs3_raw; dsimp only [i20] at hs3_raw_step; rw [← hs3_raw_step] at hst20
      obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df, hs3_r8, hs3_other⟩ := hst20
      have hs3_rip : s3.rip = e.base + 0x4c#64 := by
        rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hs2_load
      have hs3_r8_eq : s3.regs.get .r8 = addr (paymentAddr a (idx + 1)) := by
        rw [hs3_r8]; simp only [hs2]; rw [hs1_regs, hr8]
        have hpn : paymentAddr a idx + paymentMemBytes = paymentAddr a (idx + 1) := by
          unfold paymentAddr; rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [← BitVec.ofNat_add, hpn]
      -- i21: dec %rcx at 0x4c (76)
      have hf76 : e.fetch s3 = some i21 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 76 i21 hs3_load
          hs3_rip rfl (by simp [i21, hsz])
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i21 s3 := ⟨_, rfl⟩
      have hst21 := step_dec_reg_q .rcx 3 s3 hs3_live
      have hs4_raw_step := hs4_raw; dsimp only [i21] at hs4_raw_step; rw [← hs4_raw_step] at hst21
      obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_zf, hs4_rcx, hs4_other⟩ := hst21
      have hs4_rip : s4.rip = e.base + 0x4f#64 := by
        rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hs3_load
      have hs4_rcx_eq : s4.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs4_rcx, hs3_other .rcx (by decide)]; simp only [hs2]; rw [hs1_regs, hrcx]
        apply BitVec.eq_of_toNat_eq
        have hr1_lt : rem' + 1 < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]; change 1 ≤ rem' + 1 + 1; omega))]
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt hr1_lt]
        omega
      have hzf4 : s4.flags.zf = false := by
        rw [hs4_zf, hs3_other .rcx (by decide)]; simp only [hs2]; rw [hs1_regs, hrcx]
        rw [decide_eq_false_iff_not]
        intro h1
        have ht := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
        change rem' + 2 = 1 at ht
        omega
      -- i22: jne -0x15 (taken -> 0x3c = 60)
      have hf79 : e.fetch s4 = some i22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 79 i22 hs4_load
          hs4_rip rfl (by simp [i22, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i22 s4 := ⟨_, rfl⟩
      have hcc_ne2 : Cc.eval .ne s4.flags = true := by rw [cc_ne_of_zf, hzf4]; rfl
      have hcan22 : canonical (s4.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64) = true := by
        have h60 : s4.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = e.base + BitVec.ofNat 64 60 := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h60]
        exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
      have hs5 : s5 = { s4 with rip := e.base + 0x3c#64 } := by
        rw [hs5_raw]; dsimp only [i22]
        rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs4_live]) (fun _ => hcan22)]
        have h60 : s4.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = e.base + 0x3c#64 := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [hcc_ne2, ↓reduceIte, h60]
      have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
      have hs5_df : s5.flags.df = false := by rw [hs5]; exact hs4_df.trans (hs3_df.trans hs2_df)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, hs4_mem, hs3_mem, hs2_mem]
      have hs5_rip : s5.rip = e.base + 0x3c#64 := by rw [hs5]
      have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs5, hs4_other .rsi (by decide), hs3_other .rsi (by decide)]; simp only [hs2]
        rw [hs1_regs, hrsi]
      have hs5_rdx : s5.regs.get .rdx = addr a.out := by
        rw [hs5, hs4_other .rdx (by decide), hs3_other .rdx (by decide)]; simp only [hs2]
        rw [hs1_regs, hrdx]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs5, hs4_other .rsp (by decide), hs3_other .rsp (by decide)]; simp only [hs2]
        rw [hs1_regs, hrsp]
      have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs5, hs4_other g (callee_saved_ne_rcx hg), hs3_other g (callee_saved_ne_r8 hg)]
        simp only [hs2]; rw [hs1_regs]; exact hcs g hg
      have hs5_r8 : s5.regs.get .r8 = addr (paymentAddr a (idx + 1)) := by
        rw [hs5, hs4_other .r8 (by decide), hs3_r8_eq]
      have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by rw [hs5]; exact hs4_rcx_eq
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs5, hs4_other .rax (by decide), hs3_other .rax (by decide)]; simp only [hs2]
        rw [hs1_regs, hrax]
      have hih := ih (idx + 1) acc (by omega) hacc_lt
        s5 hs5_live hs5_rip hs5_mem hs5_df hs5_rsi hs5_rcx hs5_r8 hs5_rax
        hs5_rdx hs5_rsp hs5_cs
      obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs,
        hobs_rest_rsp, hacc_rest, hout_rest⟩ := hih
      let pre := [i16, i17, i20, i21, i22]
      have hloop_eq : loop2Instrs m a acc idx (rem' + 1) = pre ++ loop2Instrs m a acc (idx + 1) rem' := by
        simp [loop2Instrs, hmatch, pre]
      have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s5 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
      have hpre_obs : observe s pre =
          [(s, i16), (s1, i17), (s2, i20), (s3, i21), (s4, i22)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
      have hpre_run : Run e.fetch s ((observe s pre).map fun x => (x.1.rip, x.2)) s5 := by
        rw [hpre_obs]
        refine .step hlive hf60 ?_
        rw [← hs1_raw]; refine .step hs1_live hf64 ?_
        rw [← hs2_raw]; refine .step hs2_live hf72 ?_
        rw [← hs3_raw]; refine .step hs3_live hf76 ?_
        rw [← hs4_raw]; refine .step hs4_live hf79 ?_
        rw [← hs5_raw]; exact .nil s5
      have hfold_eq : (loop2Instrs m a acc idx (rem' + 1)).foldl (fun st i => X86.step i st) s =
          (loop2Instrs m a acc (idx + 1) rem').foldl (fun st i => X86.step i st) s5 := by
        rw [hloop_eq, List.foldl_append, hpre_fold]
      have hobs_eq : observe s (loop2Instrs m a acc idx (rem' + 1)) =
          observe s pre ++ observe s5 (loop2Instrs m a acc (idx + 1) rem') := by
        rw [hloop_eq, observe_append, hpre_fold]
      rw [hfold_eq]
      refine ⟨?_, loop2Instrs_no_call_ret m a (rem' + 1) acc idx,
        hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs, ?_, ?_, ?_⟩
      · rw [hobs_eq, List.map_append]; exact Run.append hpre_run hrun_rest
      · intro y hy; rw [hobs_eq, List.mem_append] at hy
        rcases hy with hy | hy
        · rw [hpre_obs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · simp only [hs2]; rw [hs1_regs, hrsp]
          · rw [hs3_other .rsp (by decide)]; simp only [hs2]; rw [hs1_regs, hrsp]
          · rw [hs4_other .rsp (by decide), hs3_other .rsp (by decide)]; simp only [hs2]
            rw [hs1_regs, hrsp]
        · exact hobs_rest_rsp y hy
      · refine ⟨?_, ?_⟩
        · rw [hobs_eq, accessList, List.flatMap_append]
          have hpre_acc : accessList (observe s pre) =
              [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩] := by
            rw [hpre_obs]
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
              dataAccesses, operandAccess, i16, i17, i20, i21, i22, hEa16]
            rfl
          change accessList (observe s pre) ++
              accessList (observe s5 (loop2Instrs m a acc (idx + 1) rem')) =
            loop2Accesses m a acc idx (rem' + 1)
          rw [hpre_acc, hacc_rest.1]
          simp [loop2Accesses, hmatch]
        · simp [loop2PCs, pcsAt, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hmatch, hobs_eq, hpre_obs, hacc_rest.2]
      · rw [paymentsLoopOutcome_succ]
        simp only [hmatch, ite_false]
        cases hpo : paymentsLoopOutcome m a acc (idx + 1) (rem' + 1) with
        | some total => rw [hpo] at hout_rest; exact hout_rest
        | none => rw [hpo] at hout_rest; exact hout_rest

/-! ### Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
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
      ((project e f trace).steps = (fullInstrs m a).length ∧
        trace.map Prod.fst = expectedPCs e.base m a) := by
  obtain ⟨v, hv, hpv, himg⟩ := hvm
  have hvar_eq : variantBytes v = presetBytes a.preset := variantBytes_eq hv hpv
  have htext : e.textSize = (presetBytes a.preset).size := by rw [← hvar_eq]; exact himg.1
  have hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base := by
    rw [himg.2.1, hvar_eq, hpv]
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded; rw [himg.2.2.1, hvar_eq] at hl; exact hl
  have hsz : (presetBytes a.preset).size = 93 := presetBytes_size a.preset
  have hlive0 : e.cpu.ms = none := hadm.live
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, himg.2.2.2.1]
  have hm_all : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hargs : e.cpu.regs.get .rdi = addr a.state ∧
      e.cpu.regs.get .rsi = addr a.builderIndex ∧
      e.cpu.regs.get .rdx = addr a.out := by
    have ha0 := hadm.argValues 0 (by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList])
    have ha1 := hadm.argValues 1 (by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList])
    have ha2 := hadm.argValues 2 (by simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList])
    simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs] at ha0 ha1 ha2
    exact ⟨ha0, ha1, ha2⟩
  rcases hargs with ⟨hrdi0, hrsi0, hrdx0⟩
  obtain ⟨_, hsfit, _, _, hpart_fit, _, hbidx_fit, _, hofit, _, _, _⟩ := hent
  let s0 := e.cpu
  -- Prologue i0..i4
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s0 0 i0
      hload0 hrip0 rfl (by simp [i0, hsz])
  have hEa0 : Ea.addr { base := some .rsi } s0 (s0.rip + BitVec.ofNat 64 3) = addr a.builderIndex := by
    simp [s0, Ea.addr, Ea.offset, hrsi0, show (0 : Val) = 0#64 from rfl]
  have hRead0 : s0.mem.readSize .q (addr a.builderIndex) = BitVec.ofNat 64 (builderIndexVal m a) :=
    readSize_q_eq_ofNat_u64At s0.mem m a.builderIndex hm_all hbidx_fit
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rsi (BitVec.ofNat 64 (builderIndexVal m a)),
      rip := e.base + 0x03#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q .rsi { base := some .rsi } 3 s0 hlive0 rfl, hEa0, hRead0]
    have h3 : s0.rip + BitVec.ofNat 64 3 = e.base + 0x03#64 := by
      rw [hrip0, BitVec.add_assoc]; congr 1
    rw [h3]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 0x03#64 := by rw [hs1]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: mov countOff(%rdi), %rcx at 0x03 (3)
  have hf3 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 3 (i1 a.preset)
      hs1_load hs1_rip rfl (by dsimp [i1]; rw [hsz]; decide)
  have hEa1 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset a.preset) }
      s1 (s1.rip + BitVec.ofNat 64 7) = addr (a.state + builderPendingWithdrawalsCountOffset a.preset) := by
    simp only [s0, Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs1,
      regs_set_ne _ .rsi .rdi (by decide), hrdi0, show (0 : Val) = 0#64 from rfl,
      BitVec.add_zero, ← BitVec.ofNat_add]
  have hRead1 : s1.mem.readSize .q (addr (a.state + builderPendingWithdrawalsCountOffset a.preset)) =
      BitVec.ofNat 64 (partCount m a) := by
    rw [hs1_mem]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hm_all (fits_part_cnt a hsfit)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rcx (BitVec.ofNat 64 (partCount m a)),
      rip := e.base + 0x0a#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_mov_reg_mem_q .rcx _ 7 s1 hs1_live rfl, hEa1, hRead1]
    have h10 : s1.rip + BitVec.ofNat 64 7 = e.base + 0x0a#64 := by
      rw [hs1_rip, BitVec.add_assoc]; congr 1
    rw [h10]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 0x0a#64 := by rw [hs2]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2, hs1_mem]
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  -- i2: mov offOff(%rdi), %r8 at 0x0a (10)
  have hf10 : e.fetch s2 = some (i2 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 10 (i2 a.preset)
      hs2_load hs2_rip rfl (by dsimp [i2]; rw [hsz]; decide)
  have hEa2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsOffset a.preset) }
      s2 (s2.rip + BitVec.ofNat 64 7) = addr (a.state + builderPendingWithdrawalsOffset a.preset) := by
    simp only [s0, Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2,
      regs_set_ne _ .rcx .rdi (by decide), hs1, regs_set_ne _ .rsi .rdi (by decide),
      hrdi0, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
  have hRead2 : s2.mem.readSize .q (addr (a.state + builderPendingWithdrawalsOffset a.preset)) =
      BitVec.ofNat 64 (partOffset m a) := by
    rw [hs2_mem]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hm_all (fits_part_off a hsfit)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i2 a.preset) s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .r8 (BitVec.ofNat 64 (partOffset m a)),
      rip := e.base + 0x11#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    rw [step_mov_reg_mem_q .r8 _ 7 s2 hs2_live rfl, hEa2, hRead2]
    have h17 : s2.rip + BitVec.ofNat 64 7 = e.base + 0x11#64 := by
      rw [hs2_rip, BitVec.add_assoc]; congr 1
    rw [h17]
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 0x11#64 := by rw [hs3]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3, hs2_mem]
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: add %rdi, %r8 at 0x11 (17)
  have hf17 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 17 i3
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hst3 := step_add_reg_reg_q .r8 .rdi 3 s3 hs3_live
  have hs4_raw_step := hs4_raw; dsimp only [i3] at hs4_raw_step; rw [← hs4_raw_step] at hst3
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_r8, hs4_other⟩ := hst3
  have hs4_rip : s4.rip = e.base + 0x14#64 := by
    rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem, hs3_mem]; exact hload0
  have hs4_df' : s4.flags.df = false := by
    rw [hs4_df, hs3, hs2, hs1]; exact hdf0
  have hs4_r8_eq : s4.regs.get .r8 = addr (withdrawalAddr m a 0) := by
    rw [hs4_r8]; simp only [hs3, hs2, hs1]
    rw [regs_set_same, regs_set_ne _ .r8 .rdi (by decide), regs_set_ne _ .rcx .rdi (by decide),
      regs_set_ne _ .rsi .rdi (by decide), hrdi0]
    unfold withdrawalAddr; rw [Nat.mul_zero, Nat.add_zero, BitVec.add_comm, ← BitVec.ofNat_add]
  -- i4: xor %eax, %eax at 0x14 (20)
  have hf20 : e.fetch s4 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 20 i4
      hs4_load hs4_rip rfl (by simp [i4, hsz])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hst4 := step_xor_zero_d .rax 2 s4 hs4_live
  have hs5_raw_step := hs5_raw; dsimp only [i4] at hs5_raw_step; rw [← hs5_raw_step] at hst4
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_rax, hs5_other⟩ := hst4
  have hs5_rip : s5.rip = e.base + 0x16#64 := by
    rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_mem' : s5.mem = s0.mem := by rw [hs5_mem, hs4_mem, hs3_mem]
  have hs5_df' : s5.flags.df = false := hs5_df.trans hs4_df'
  have hs5_rdi : s5.regs.get .rdi = addr a.state := by
    rw [hs5_other .rdi (by decide), hs4_other .rdi (by decide)]; simp only [hs3, hs2, hs1]
    rw [regs_set_ne _ .r8 .rdi (by decide), regs_set_ne _ .rcx .rdi (by decide),
      regs_set_ne _ .rsi .rdi (by decide), hrdi0]
  have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs5_other .rsi (by decide), hs4_other .rsi (by decide)]; simp only [hs3, hs2, hs1]
    rw [regs_set_ne _ .r8 .rsi (by decide), regs_set_ne _ .rcx .rsi (by decide), regs_set_same]
  have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (partCount m a) := by
    rw [hs5_other .rcx (by decide), hs4_other .rcx (by decide)]; simp only [hs3, hs2]
    rw [regs_set_ne _ .r8 .rcx (by decide), regs_set_same]
  have hs5_r8 : s5.regs.get .r8 = addr (withdrawalAddr m a 0) := by
    rw [hs5_other .r8 (by decide), hs4_r8_eq]
  have hs5_rdx : s5.regs.get .rdx = addr a.out := by
    rw [hs5_other .rdx (by decide), hs4_other .rdx (by decide)]; simp only [hs3, hs2, hs1]
    rw [regs_set_ne _ .r8 .rdx (by decide), regs_set_ne _ .rcx .rdx (by decide),
      regs_set_ne _ .rsi .rdx (by decide), hrdx0]
  have hs5_rsp : s5.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs5_other .rsp (by decide), hs4_other .rsp (by decide)]; simp only [hs3, hs2, hs1]
    rw [regs_set_ne _ .r8 .rsp (by decide), regs_set_ne _ .rcx .rsp (by decide),
      regs_set_ne _ .rsi .rsp (by decide)]
  have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = s0.regs.get g := fun g hg => by
    rw [hs5_other g (callee_saved_ne_rax hg), hs4_other g (callee_saved_ne_r8 hg)]
    simp only [hs3, hs2, hs1]
    rw [regs_set_ne _ .r8 g (callee_saved_ne_r8 hg).symm,
      regs_set_ne _ .rcx g (callee_saved_ne_rcx hg).symm,
      regs_set_ne _ .rsi g (callee_saved_ne_rsi hg).symm]
  let pro := [i0, i1 a.preset, i2 a.preset, i3, i4]
  have hpro_fold : pro.foldl (fun st i => X86.step i st) s0 = s5 := by
    simp [pro, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hpro_obs : observe s0 pro =
      [(s0, i0), (s1, i1 a.preset), (s2, i2 a.preset), (s3, i3), (s4, i4)] := by
    simp [pro, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
  have hpro_run : Run e.fetch s0 ((observe s0 pro).map fun x => (x.1.rip, x.2)) s5 := by
    rw [hpro_obs]
    refine .step hlive0 hf0 ?_
    rw [← hs1_raw]; refine .step hs1_live hf3 ?_
    rw [← hs2_raw]; refine .step hs2_live hf10 ?_
    rw [← hs3_raw]; refine .step hs3_live hf17 ?_
    rw [← hs4_raw]; refine .step hs4_live hf20 ?_
    rw [← hs5_raw]; exact .nil s5
  have hpro_nc : ∀ x ∈ pro, isReturn x = false ∧ isCall x = false := by
    intro x hx
    simp only [pro, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hacc_pro : accessList (observe s0 pro) =
      [⟨false, addr a.builderIndex, 8⟩,
       ⟨false, addr (a.state + builderPendingWithdrawalsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + builderPendingWithdrawalsOffset a.preset), 8⟩] := by
    rw [hpro_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i0, i1, i2, i3, i4, hEa0, hEa1, hEa2]
    rfl
  have hpro_rsp : ∀ y ∈ observe s0 pro, y.1.regs.get .rsp = s0.regs.get .rsp := by
    intro y hy; rw [hpro_obs] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hs1, regs_set_ne _ _ _ (by decide)]
    · rw [hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    · rw [hs3, regs_set_ne _ _ _ (by decide), hs2, regs_set_ne _ _ _ (by decide),
        hs1, regs_set_ne _ _ _ (by decide)]
    · rw [hs4_other .rsp (by decide)]; simp only [hs3, hs2, hs1]
      rw [regs_set_ne _ _ _ (by decide), regs_set_ne _ _ _ (by decide),
        regs_set_ne _ _ _ (by decide)]
  -- Loop 1
  have hpc_lt : partCount m a < 2 ^ 64 := GetPendingBalanceToWithdrawForBuilder.u64At_lt m _
  have hloop1 := eval_loop1 e m a hfetch hload0 hm_all hpart_fit (partCount m a) 0 0
    (Nat.zero_add _) (by decide) hpc_lt s5 hs5_live hs5_rip hs5_mem' hs5_df'
    hs5_rdi hs5_rsi hs5_rcx hs5_r8 hs5_rax hs5_rdx hs5_rsp hs5_cs
  obtain ⟨sl1, hsl1_eq⟩ :
      ∃ sl1, sl1 = (loop1Instrs m a 0 0 (partCount m a)).foldl (fun st i => X86.step i st) s5 := ⟨_, rfl⟩
  rw [← hsl1_eq] at hloop1
  obtain ⟨hrun_l1, hnc_l1, hsl1_live, hsl1_mem, hsl1_df, hsl1_rdi, hsl1_rsi, hsl1_rdx,
    hsl1_rsp, hsl1_cs, hobs_l1_rsp, hacc_l1, hout_l1⟩ := hloop1
  have hsl1_load : bytesLoaded (presetBytes a.preset) e.base sl1.mem := by rw [hsl1_mem]; exact hload0
  have hbound_ge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl 8
  -- Reads safety helper for prologue + loop 1
  have hpro_l1_reads : ∀ accd ∈ accessList (observe s0 pro) ++ accessList (observe s5 (loop1Instrs m a 0 0 (partCount m a))),
      accd.write = false ∧ ∀ p ∈ accd.addresses, spec.readable m a p := by
    intro accd hmem
    rw [List.mem_append, hacc_pro, hacc_l1.1] at hmem
    rcases hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (within_of_add hbidx_fit hj))
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_part_cnt a hsfit
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact Or.inl (within_state_field_add a hsfit (count_offset_fits a.preset) j hj)
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_part_off a hsfit
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact Or.inl (within_state_field_add a hsfit (part_offset_fits a.preset) j hj)
    · have hlr := loop1Accesses_mem_readable m a hpart_fit (partCount m a) 0 0 (Nat.zero_add _) accd hmem
      refine ⟨hlr.1, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact hlr.2.2 j hj
  -- Overflow tail helper for any state at 0x57 (87) with mem = s0.mem
  have finish_ov : ∀ (sOv : Cpu) (trPre : List (Val × Instr)) (obsPre : List (Cpu × Instr))
      (instrsPre : List Instr) (accPre : List DataAccess),
      sOv.ms = none → sOv.mem = s0.mem → sOv.flags.df = false →
      sOv.rip = e.base + 0x57#64 →
      sOv.regs.get .rsp = s0.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, sOv.regs.get g = s0.regs.get g) →
      obsPre ≠ [] →
      (∀ y ∈ obsPre, y.1.regs.get .rsp = s0.regs.get .rsp) →
      (∀ p ∈ trPre, isCall p.2 = false ∧ isReturn p.2 = false) →
      trPre.map Prod.snd = instrsPre →
      Run e.fetch s0 trPre sOv →
      accessList obsPre = accPre →
      obsPre = observe s0 instrsPre →
      fullInstrs m a = instrsPre ++ [i26, iRet] →
      trPre.map Prod.fst = pcsAt e.base [0, 3, 0xa, 0x11, 0x14] ++
        loop1PCs e.base m a 0 0 (partCount m a) ++ midAndLoop2PCs e.base m a →
      fullAccesses m a (s0.regs.get .rsp) = accPre ++ [⟨false, s0.regs.get .rsp, 8⟩] →
      (∀ accd ∈ accPre, accd.write = false ∧ ∀ p ∈ accd.addresses, spec.readable m a p) →
      twoPhaseOutcome m a = none →
      ∃ f trace,
        Run e.fetch s0 trace f ∧
        closes 0 trace = true ∧
        spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
        Returned e f ∧
        (project e f trace).reads =
          (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
            DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).writes =
          (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
            DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).calls = [] ∧
        (project e f trace).effects = [] ∧
        ((project e f trace).steps = (fullInstrs m a).length ∧
        trace.map Prod.fst = expectedPCs e.base m a) := by
    intro sOv trPre obsPre instrsPre accPre hOv_live hOv_mem hOv_df hOv_rip hOv_rsp hOv_cs
      hobs_ne hobs_rsp htr_nc htr_map hrun_pre hacc_pre hobs_pre hfull_i hpc_pre hfull_a hreads_pre htwo
    have hOv_load : bytesLoaded (presetBytes a.preset) e.base sOv.mem := by rw [hOv_mem]; exact hload0
    have hf87 : e.fetch sOv = some i26 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sOv 87 i26
        hOv_load hOv_rip rfl (by simp [i26, hsz])
    obtain ⟨sf1, hsf1_raw⟩ : ∃ sf1, sf1 = X86.step i26 sOv := ⟨_, rfl⟩
    have hst26 := step_mov_reg_imm_d .rax 4#64 5 sOv hOv_live
    have hsf1_raw_step := hsf1_raw; dsimp only [i26] at hsf1_raw_step; rw [← hsf1_raw_step] at hst26
    obtain ⟨hsf1_live, hsf1_mem', hsf1_rip', hsf1_flags, hsf1_rax, hsf1_other⟩ := hst26
    have hsf1_rip : sf1.rip = e.base + 0x5c#64 := by
      rw [hsf1_rip', hOv_rip, BitVec.add_assoc]; congr 1
    have hsf1_mem : sf1.mem = s0.mem := by rw [hsf1_mem', hOv_mem]
    have hsf1_load : bytesLoaded (presetBytes a.preset) e.base sf1.mem := by rw [hsf1_mem]; exact hload0
    have hsf1_rsp : sf1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hsf1_other .rsp (by decide), hOv_rsp]
    have hsf1_df : sf1.flags.df = false := by rw [hsf1_flags]; exact hOv_df
    have hf92 : e.fetch sf1 = some iRet := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf1 92 iRet
        hsf1_load hsf1_rip rfl (by simp [iRet, hsz])
    have hcanRet : canonical (sf1.mem.readSize .q (sf1.regs.get .rsp)) = true := by
      rw [hsf1_mem, hsf1_rsp]; exact hadm.returnCanonical
    obtain ⟨sf, hsf_raw⟩ : ∃ sf, sf = X86.step iRet sf1 := ⟨_, rfl⟩
    have hsf : sf = { sf1 with
        regs := sf1.regs.set .rsp (sf1.regs.get .rsp + 8#64),
        rip := sf1.mem.readSize .q (sf1.regs.get .rsp) } := by
      rw [hsf_raw]; dsimp only [iRet]
      exact step_ret_taken (len := 1) (by simp [Live, hsf1_live]) (by simpa [Cpu.readMem] using hcanRet)
    let tailTr := (observe sOv [i26, iRet]).map fun x => (x.1.rip, x.2)
    have htail_obs : observe sOv [i26, iRet] = [(sOv, i26), (sf1, iRet)] := by
      simp [observe, ← hsf1_raw]
    have htail_run : Run e.fetch sOv tailTr sf := by
      dsimp only [tailTr]; rw [htail_obs]
      refine .step hOv_live hf87 ?_
      rw [← hsf1_raw]; refine .step hsf1_live hf92 ?_
      rw [← hsf_raw]; exact .nil sf
    have hrun_full : Run e.fetch s0 (trPre ++ tailTr) sf := Run.append hrun_pre htail_run
    have hmap_full : (trPre ++ tailTr).map Prod.snd = fullInstrs m a := by
      simp only [List.map_append, htr_map, tailTr, htail_obs, List.map_cons, List.map_nil, hfull_i]
    have hnc_pre : ∀ p ∈ trPre ++ [(sOv.rip, i26)], isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact htr_nc p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact ⟨rfl, rfl⟩
    have hcloses : closes 0 (trPre ++ tailTr) = true := by
      have htt : tailTr = [(sOv.rip, i26)] ++ [(sf1.rip, iRet)] := by simp [tailTr, htail_obs]
      rw [htt, ← List.append_assoc]
      exact closes_append_ret hnc_pre rfl
    have hfold_pre : instrsPre.foldl (fun st i => X86.step i st) s0 = sOv := by
      have hr2 := run_foldl_eq hrun_pre
      rwa [htr_map] at hr2
    have hobs_full : observe s0 (fullInstrs m a) = obsPre ++ observe sOv [i26, iRet] := by
      rw [hfull_i, observe_append, hfold_pre, hobs_pre]
    have hacc_tail : accessList (observe sOv [i26, iRet]) = [⟨false, s0.regs.get .rsp, 8⟩] := by
      rw [htail_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, i26, iRet, hsf1_rsp]
      rfl
    have hacc_full : accessList (observe s0 (fullInstrs m a)) = fullAccesses m a (s0.regs.get .rsp) := by
      rw [hobs_full, accessList, List.flatMap_append]
      change accessList obsPre ++ accessList (observe sOv [i26, iRet]) = _
      rw [hacc_pre, hacc_tail, hfull_a]
    have hproj_reads : (project e sf (trPre ++ tailTr)).reads =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_writes : (project e sf (trPre ++ tailTr)).writes =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_calls : (project e sf (trPre ++ tailTr)).calls = [] := by
      simp only [project, hmap_full]
      apply calls_eq_nil_of_no_call
      intro y hy
      have hy' := observe_mem_snd hy
      rw [hfull_i, List.mem_append] at hy'
      rcases hy' with h | h
      · rw [← htr_map, List.mem_map] at h
        rcases h with ⟨z, hz, hzeq⟩
        rw [← hzeq]; exact (htr_nc z hz).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> rw [h] <;> rfl
    have hproj_steps : (project e sf (trPre ++ tailTr)).steps = (fullInstrs m a).length := by
      simp [project, ← hmap_full]
    have hsf_mem : sf.mem = s0.mem := by rw [hsf, hsf1_mem]
    have hst : (project e sf (trPre ++ tailTr)).status = Status.INVALID_OVERFLOW := by
      simp only [project, Status.INVALID_OVERFLOW, hsf]
      rw [regs_set_ne _ _ _ (by decide), hsf1_rax]
      change (Value.writeView .d (sOv.regs.get .rax) (Value.trunc .d 4#64)).toNat = 4
      rw [writeView_d_4]; rfl
    have hguar_result : spec.result m a (project e sf (trPre ++ tailTr)).status
        (project e sf (trPre ++ tailTr)).after := by
      change GetPendingBalanceToWithdrawForBuilder.result m a _ _
      rw [result_eq_twoPhaseOutcome, htwo]
      refine ⟨hst, fun i _ => ?_⟩
      change sf.mem.read (addr (a.out + i)) = m (addr (a.out + i))
      rw [hsf_mem, hadm.memory]
    have hguar_writes : ∀ p ∈ (project e sf (trPre ++ tailTr)).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hproj_writes] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨accd, ⟨hacc_in, hacc_w⟩, _⟩, _⟩
      rw [hfull_a, List.mem_append] at hacc_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with h1 | rfl
      · rw [(hreads_pre accd h1).1] at hacc_w; simp at hacc_w
      · simp at hacc_w
    have hguar_reads : ∀ p ∈ (project e sf (trPre ++ tailTr)).reads, spec.readable m a p := by
      intro p hp
      rw [hproj_reads] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨accd, ⟨hacc_in, _⟩, hp_acc⟩, hnot_st, _⟩
      rw [hfull_a, List.mem_append] at hacc_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with h1 | rfl
      · exact (hreads_pre accd h1).2 p hp_acc
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e sf (trPre ++ tailTr)).after p = m p := by
      intro p _ _ _
      change sf.mem.read p = m p
      rw [hsf_mem, hadm.memory p]
    have hguar_stack : (project e sf (trPre ++ tailTr)).stack ≤ spec.stackBound .x86_64 m a := by
      have hne : observe s0 (fullInstrs m a) ≠ [] := by
        rw [hobs_full]; intro hc; apply hobs_ne; exact (List.append_eq_nil_iff.mp hc).1
      have hconst : ∀ y ∈ observe s0 (fullInstrs m a), (s0.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
        intro y hy
        rw [hobs_full, List.mem_append] at hy
        have hy_rsp : y.1.regs.get .rsp = s0.regs.get .rsp := by
          rcases hy with hy | hy
          · exact hobs_rsp y hy
          · rw [htail_obs] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hOv_rsp
            · exact hsf1_rsp
        rw [hy_rsp]
        have h8 : s0.regs.get .rsp + 8 - s0.regs.get .rsp = 8#64 := by bv_omega
        rw [h8]; decide
      have hsu := stackUse_eq_of_const e (observe s0 (fullInstrs m a)) 8 hconst hne
      simp only [project, hmap_full]; rw [show e.cpu = s0 from rfl, hsu]
      simp [spec, GetPendingBalanceToWithdrawForBuilder.spec]
    have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e sf (trPre ++ tailTr)) :=
      { result := hguar_result
        writes := hguar_writes
        reads := fun p hp => Or.inl (hguar_reads p hp)
        unchanged := hguar_unchanged
        rollback := fun _ _ hf => False.elim hf
        noFailedEffects := fun _ => rfl
        calls := by rw [hproj_calls]; simp
        effects := by simp [project, spec, GetPendingBalanceToWithdrawForBuilder.spec]
        stack := hguar_stack
        steps := by rw [hproj_steps]; exact fullInstrs_length_le m a }
    have hret : Returned e sf := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsf, hsf1_mem, hsf1_rsp]
      · rw [hsf]; change (sf1.regs.set .rsp (sf1.regs.get .rsp + 8)).get .rsp = _; rw [regs_set_same, hsf1_rsp]
      · intro g hg
        rw [hsf]; change (sf1.regs.set .rsp _).get g = _
        rw [regs_set_ne _ .rsp g (callee_saved_ne_rsp hg).symm,
          hsf1_other g (callee_saved_ne_rax hg)]
        exact hOv_cs g hg
      · rw [hsf]; dsimp only [Cpu.setReg]; rw [hsf1_df]
    refine ⟨sf, trPre ++ tailTr, hrun_full, hcloses, hguar, hret,
      hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps, ?_⟩
    simp [expectedPCs, htwo, hpc_pre, tailTr, htail_obs, hOv_rip, hsf1_rip, pcsAt]
  -- Branch on Loop 1 outcome
  let preTr := (observe s0 pro).map fun x => (x.1.rip, x.2)
  let l1Tr := (observe s5 (loop1Instrs m a 0 0 (partCount m a))).map fun x => (x.1.rip, x.2)
  have hobs_pro_l1 : observe s0 (pro ++ loop1Instrs m a 0 0 (partCount m a)) =
      observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a)) := by
    rw [observe_append, hpro_fold]
  have htr_pro_l1_nc : ∀ p ∈ preTr ++ l1Tr, isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    simp only [preTr, l1Tr, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have h := hpro_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
    · have h := hnc_l1 x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
  have htr_pro_l1_map : (preTr ++ l1Tr).map Prod.snd = pro ++ loop1Instrs m a 0 0 (partCount m a) := by
    simp only [preTr, l1Tr, List.map_append, List.map_map, Function.comp_def, observe_map_snd]
  have hpc_pro_l1 : (preTr ++ l1Tr).map Prod.fst =
      pcsAt e.base [0, 3, 0xa, 0x11, 0x14] ++ loop1PCs e.base m a 0 0 (partCount m a) := by
    have hrip_s0 : s0.rip = e.base := by simpa using hrip0
    simp [preTr, l1Tr, List.map_map, Function.comp_def, hacc_l1.2, hpro_obs,
      hrip_s0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, pcsAt]
  have hrun_pro_l1 : Run e.fetch s0 (preTr ++ l1Tr) sl1 := Run.append hpro_run hrun_l1
  have hobs_pro_l1_ne : observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a)) ≠ [] := by
    simp [hpro_obs]
  have hobs_pro_l1_rsp : ∀ y ∈ observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a)),
      y.1.regs.get .rsp = s0.regs.get .rsp := by
    intro y hy; rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hpro_rsp y hy
    · exact hobs_l1_rsp y hy
  have hacc_pro_l1 : accessList (observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a))) =
      accessList (observe s0 pro) ++ accessList (observe s5 (loop1Instrs m a 0 0 (partCount m a))) := by
    simp [accessList, List.flatMap_append]
  cases hL1 : withdrawalsLoopOutcome m a 0 0 (partCount m a) with
  | none =>
    rw [hL1] at hout_l1
    have htwo : twoPhaseOutcome m a = none := by simp [twoPhaseOutcome, hL1]
    have hfi : fullInstrs m a = (pro ++ loop1Instrs m a 0 0 (partCount m a)) ++ [i26, iRet] := by
      simp [fullInstrs, midAndLoop2Instrs, tailInstrs, hL1, htwo, pro]
    have hfa : fullAccesses m a (s0.regs.get .rsp) =
        (accessList (observe s0 pro) ++ accessList (observe s5 (loop1Instrs m a 0 0 (partCount m a)))) ++
          [⟨false, s0.regs.get .rsp, 8⟩] := by
      rw [hacc_pro, hacc_l1.1]
      simp [fullAccesses, midAndLoop2Accesses, tailAccesses, hL1, htwo]
    exact finish_ov sl1 (preTr ++ l1Tr)
      (observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a)))
      (pro ++ loop1Instrs m a 0 0 (partCount m a))
      (accessList (observe s0 pro) ++ accessList (observe s5 (loop1Instrs m a 0 0 (partCount m a))))
      hsl1_live hsl1_mem hsl1_df hout_l1 hsl1_rsp hsl1_cs
      hobs_pro_l1_ne hobs_pro_l1_rsp htr_pro_l1_nc htr_pro_l1_map hrun_pro_l1
      hacc_pro_l1 hobs_pro_l1.symm hfi
      (by simp [hpc_pro_l1, midAndLoop2PCs, hL1]) hfa hpro_l1_reads htwo
  | some acc1 =>
    rw [hL1] at hout_l1
    obtain ⟨hsl1_rip, hsl1_rax⟩ := hout_l1
    have hacc1_lt : acc1 < 2 ^ 64 := by
      have hl := withdrawalsLoopOutcome_eq_of_lt m a (partCount m a) 0 0 (by decide)
      rw [hL1, Nat.zero_add] at hl
      by_cases hlt : withdrawalsSuffixSum m a 0 (partCount m a) < 2 ^ 64
      · simp [hlt] at hl; rw [hl]; exact hlt
      · simp [hlt] at hl
    -- Transition i14 (0x30 = 48) and i15 (0x37 = 55)
    have hf48 : e.fetch sl1 = some (i14 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sl1 48 (i14 a.preset)
        hsl1_load hsl1_rip rfl (by dsimp [i14]; rw [hsz]; decide)
    obtain ⟨sm1, hsm1_raw⟩ : ∃ sm1, sm1 = X86.step (i14 a.preset) sl1 := ⟨_, rfl⟩
    have hsm1 : sm1 = { sl1 with
        regs := sl1.regs.set .r8 (addr (paymentAddr a 0)),
        rip := e.base + 0x37#64 } := by
      rw [hsm1_raw]; dsimp only [i14]
      rw [step_lea_q .r8 _ 7 sl1 hsl1_live rfl]
      simp only [Ea.offset, Bool.false_eq_true, ↓reduceIte, hsl1_rdi,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      have h55 : sl1.rip + BitVec.ofNat 64 7 = e.base + 0x37#64 := by
        rw [hsl1_rip, BitVec.add_assoc]; congr 1
      have hr8_eq : addr a.state + BitVec.ofNat 64 (builderPendingPaymentsOffset a.preset) =
          addr (paymentAddr a 0) := by
        unfold paymentAddr; rw [Nat.mul_zero, Nat.add_zero, ← BitVec.ofNat_add]
      rw [h55, hr8_eq]
    have hsm1_live : sm1.ms = none := by rw [hsm1]; exact hsl1_live
    have hsm1_rip : sm1.rip = e.base + 0x37#64 := by rw [hsm1]
    have hsm1_mem : sm1.mem = s0.mem := by rw [hsm1]; exact hsl1_mem
    have hsm1_load : bytesLoaded (presetBytes a.preset) e.base sm1.mem := by rw [hsm1_mem]; exact hload0
    have hf55 : e.fetch sm1 = some (i15 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sm1 55 (i15 a.preset)
        hsm1_load hsm1_rip rfl (by dsimp [i15]; rw [hsz]; decide)
    obtain ⟨sm2, hsm2_raw⟩ : ∃ sm2, sm2 = X86.step (i15 a.preset) sm1 := ⟨_, rfl⟩
    have hst15 := step_mov_reg_imm_d .rcx (BitVec.ofNat 64 (paymentsCount a.preset)) 5 sm1 hsm1_live
    have hsm2_raw_step := hsm2_raw; dsimp only [i15] at hsm2_raw_step; rw [← hsm2_raw_step] at hst15
    obtain ⟨hsm2_live, hsm2_mem', hsm2_rip', hsm2_flags, hsm2_rcx, hsm2_other⟩ := hst15
    have hsm2_rip : sm2.rip = e.base + 0x3c#64 := by
      rw [hsm2_rip', hsm1_rip, BitVec.add_assoc]; congr 1
    have hsm2_mem : sm2.mem = s0.mem := by rw [hsm2_mem', hsm1_mem]
    have hsm2_df : sm2.flags.df = false := by rw [hsm2_flags, hsm1]; exact hsl1_df
    have hsm2_rsi : sm2.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hsm2_other .rsi (by decide), hsm1, regs_set_ne _ .r8 .rsi (by decide), hsl1_rsi]
    have hsm2_r8 : sm2.regs.get .r8 = addr (paymentAddr a 0) := by
      rw [hsm2_other .r8 (by decide), hsm1, regs_set_same]
    have hsm2_rax : sm2.regs.get .rax = BitVec.ofNat 64 acc1 := by
      rw [hsm2_other .rax (by decide), hsm1, regs_set_ne _ .r8 .rax (by decide), hsl1_rax]
    have hsm2_rdx : sm2.regs.get .rdx = addr a.out := by
      rw [hsm2_other .rdx (by decide), hsm1, regs_set_ne _ .r8 .rdx (by decide), hsl1_rdx]
    have hsm2_rsp : sm2.regs.get .rsp = s0.regs.get .rsp := by
      rw [hsm2_other .rsp (by decide), hsm1, regs_set_ne _ .r8 .rsp (by decide), hsl1_rsp]
    have hsm2_cs : ∀ g ∈ sysvCalleeSaved, sm2.regs.get g = s0.regs.get g := fun g hg => by
      rw [hsm2_other g (callee_saved_ne_rcx hg), hsm1, regs_set_ne _ .r8 g (callee_saved_ne_r8 hg).symm]
      exact hsl1_cs g hg
    have hpc_ge : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
    have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc_ge
    have hsm2_rcx_eq : sm2.regs.get .rcx = BitVec.ofNat 64 (paymentsCount a.preset - 1 + 1) := by
      rw [hsm2_rcx, hpc_eq]
      cases a.preset
      · exact writeView_d_64 _
      · exact writeView_d_16 _
    -- Loop 2
    have hloop2 := eval_loop2 e m a hfetch hload0 hm_all hsfit (paymentsCount a.preset - 1) 0 acc1
      (by omega) hacc1_lt sm2 hsm2_live hsm2_rip hsm2_mem hsm2_df hsm2_rsi hsm2_rcx_eq hsm2_r8
      hsm2_rax hsm2_rdx hsm2_rsp hsm2_cs
    obtain ⟨sl2, hsl2_eq⟩ :
        ∃ sl2, sl2 = (loop2Instrs m a acc1 0 (paymentsCount a.preset - 1)).foldl
          (fun st i => X86.step i st) sm2 := ⟨_, rfl⟩
    rw [← hsl2_eq] at hloop2
    obtain ⟨hrun_l2, hnc_l2, hsl2_live, hsl2_mem, hsl2_df, hsl2_rdx, hsl2_rsp, hsl2_cs,
      hobs_l2_rsp, hacc_l2, hout_l2⟩ := hloop2
    let mid := [i14 a.preset, i15 a.preset]
    let midL2 := mid ++ loop2Instrs m a acc1 0 (paymentsCount a.preset - 1)
    have hmid_fold : mid.foldl (fun st i => X86.step i st) sl1 = sm2 := by
      simp [mid, ← hsm1_raw, ← hsm2_raw]
    have hmid_obs : observe sl1 mid = [(sl1, i14 a.preset), (sm1, i15 a.preset)] := by
      simp [mid, observe, ← hsm1_raw]
    have hmid_run : Run e.fetch sl1 ((observe sl1 mid).map fun x => (x.1.rip, x.2)) sm2 := by
      rw [hmid_obs]
      refine .step hsl1_live hf48 ?_
      rw [← hsm1_raw]; refine .step hsm1_live hf55 ?_
      rw [← hsm2_raw]; exact .nil sm2
    have hmid_acc : accessList (observe sl1 mid) = [] := by
      rw [hmid_obs]
      simp [accessList, accessOf, dataAccesses, operandAccess, i14, i15]
    have hmid_rsp : ∀ y ∈ observe sl1 mid, y.1.regs.get .rsp = s0.regs.get .rsp := by
      intro y hy; rw [hmid_obs] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hsl1_rsp
      · rw [hsm1, regs_set_ne _ .r8 .rsp (by decide), hsl1_rsp]
    let preMidL2Tr := preTr ++ l1Tr ++
      ((observe sl1 mid).map fun x => (x.1.rip, x.2)) ++
      ((observe sm2 (loop2Instrs m a acc1 0 (paymentsCount a.preset - 1))).map fun x => (x.1.rip, x.2))
    let preMidL2Obs := observe s0 pro ++ observe s5 (loop1Instrs m a 0 0 (partCount m a)) ++
      observe sl1 mid ++ observe sm2 (loop2Instrs m a acc1 0 (paymentsCount a.preset - 1))
    let preMidL2Instrs := pro ++ loop1Instrs m a 0 0 (partCount m a) ++ midL2
    let preMidL2Acc := accessList (observe s0 pro) ++
      accessList (observe s5 (loop1Instrs m a 0 0 (partCount m a))) ++
      accessList (observe sm2 (loop2Instrs m a acc1 0 (paymentsCount a.preset - 1)))
    have hobs_pre2 : preMidL2Obs = observe s0 preMidL2Instrs := by
      dsimp only [preMidL2Obs, preMidL2Instrs, midL2]
      rw [observe_append, observe_append, List.foldl_append, hpro_fold, ← hsl1_eq,
        observe_append, hmid_fold]
      simp [List.append_assoc]
    have htr_pre2_nc : ∀ p ∈ preMidL2Tr, isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      dsimp only [preMidL2Tr] at hp
      simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp)
      · exact htr_pro_l1_nc p (List.mem_append.mpr hp)
      · rw [hmid_obs, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rw [List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩
        have h := hnc_l2 x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
    have htr_pre2_map : preMidL2Tr.map Prod.snd = preMidL2Instrs := by
      dsimp only [preMidL2Tr, preMidL2Instrs, midL2]
      simp only [List.map_append, List.map_map, Function.comp_def, observe_map_snd, preTr, l1Tr]
      simp [List.append_assoc]
    have hpc_pre2 : preMidL2Tr.map Prod.fst = pcsAt e.base [0, 3, 0xa, 0x11, 0x14] ++
        loop1PCs e.base m a 0 0 (partCount m a) ++ midAndLoop2PCs e.base m a := by
      simp only [preMidL2Tr, List.map_append] at ⊢ hpc_pro_l1
      rw [hpc_pro_l1]
      simp [List.map_map, Function.comp_def, hacc_l2.2,
        hmid_obs, hsl1_rip, hsm1_rip, midAndLoop2PCs, hL1, pcsAt, List.append_assoc]
    have hrun_pre2 : Run e.fetch s0 preMidL2Tr sl2 :=
      Run.append (Run.append hrun_pro_l1 hmid_run) hrun_l2
    have hobs_pre2_ne : preMidL2Obs ≠ [] := by
      dsimp only [preMidL2Obs]; simp [hpro_obs]
    have hobs_pre2_rsp : ∀ y ∈ preMidL2Obs, y.1.regs.get .rsp = s0.regs.get .rsp := by
      intro y hy
      dsimp only [preMidL2Obs] at hy
      simp only [List.mem_append] at hy
      rcases hy with ((hy | hy) | hy)
      · exact hobs_pro_l1_rsp y (List.mem_append.mpr hy)
      · exact hmid_rsp y hy
      · exact hobs_l2_rsp y hy
    have hacc_pre2 : accessList preMidL2Obs = preMidL2Acc := by
      dsimp only [preMidL2Obs, preMidL2Acc]
      have hflat : ∀ x y : List (Cpu × Instr), accessList (x ++ y) = accessList x ++ accessList y :=
        fun _ _ => List.flatMap_append
      rw [hflat, hflat, hflat, hmid_acc, List.append_nil]
    have hreads_pre2 : ∀ accd ∈ preMidL2Acc, accd.write = false ∧ ∀ p ∈ accd.addresses, spec.readable m a p := by
      intro accd hmem
      dsimp only [preMidL2Acc] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hpro_l1_reads accd hmem
      · rw [hacc_l2.1] at hmem
        have hlr := loop2Accesses_mem_readable m a hsfit (paymentsCount a.preset - 1) acc1 0
          (by omega) accd hmem
        refine ⟨hlr.1, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact hlr.2.2 j hj
    rw [hpc_eq] at hout_l2
    cases hL2 : paymentsLoopOutcome m a acc1 0 (paymentsCount a.preset) with
    | none =>
      rw [hL2] at hout_l2
      have htwo : twoPhaseOutcome m a = none := by simp [twoPhaseOutcome, hL1, hL2]
      have hfi : fullInstrs m a = preMidL2Instrs ++ [i26, iRet] := by
        simp [fullInstrs, preMidL2Instrs, midL2, mid, midAndLoop2Instrs, tailInstrs, hL1, htwo, pro]
      have hfa : fullAccesses m a (s0.regs.get .rsp) =
          preMidL2Acc ++ [⟨false, s0.regs.get .rsp, 8⟩] := by
        dsimp only [preMidL2Acc]
        rw [hacc_pro, hacc_l1.1, hacc_l2.1]
        simp [fullAccesses, midAndLoop2Accesses, tailAccesses, hL1, htwo, List.append_assoc]
      exact finish_ov sl2 preMidL2Tr preMidL2Obs preMidL2Instrs preMidL2Acc
        hsl2_live hsl2_mem hsl2_df hout_l2 hsl2_rsp hsl2_cs
        hobs_pre2_ne hobs_pre2_rsp htr_pre2_nc htr_pre2_map hrun_pre2
        hacc_pre2 hobs_pre2 hfi hpc_pre2 hfa hreads_pre2 htwo
    | some total =>
      rw [hL2] at hout_l2
      obtain ⟨hsl2_rip, hsl2_rax⟩ := hout_l2
      have htwo : twoPhaseOutcome m a = some total := by simp [twoPhaseOutcome, hL1, hL2]
      have htotal_lt : total < 2 ^ 64 := by
        have ht := twoPhaseOutcome_eq m a
        rw [htwo] at ht
        by_cases hlt : withdrawalsSuffixSum m a 0 (partCount m a) +
            paymentsSuffixSum m a 0 (paymentsCount a.preset) < 2 ^ 64
        · simp [hlt] at ht; rw [ht]; exact hlt
        · simp [hlt] at ht
      have hsl2_load : bytesLoaded (presetBytes a.preset) e.base sl2.mem := by rw [hsl2_mem]; exact hload0
      -- i23: mov %rax, (%rdx) at 0x51 (81)
      have hf81 : e.fetch sl2 = some i23 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sl2 81 i23
          hsl2_load hsl2_rip rfl (by simp [i23, hsz])
      have hEa23 : Ea.addr { base := some .rdx } sl2 (sl2.rip + BitVec.ofNat 64 3) = addr a.out := by
        simp [Ea.addr, Ea.offset, hsl2_rdx, show (0 : Val) = 0#64 from rfl]
      obtain ⟨sf1, hsf1_raw⟩ : ∃ sf1, sf1 = X86.step i23 sl2 := ⟨_, rfl⟩
      have hsf1 : sf1 = { sl2 with
          mem := sl2.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total),
          rip := e.base + 0x54#64 } := by
        rw [hsf1_raw]; dsimp only [i23]
        rw [step_mov_mem_reg_q { base := some .rdx } .rax 3 sl2 hsl2_live rfl,
          hEa23, hsl2_rax]
        have h84 : sl2.rip + BitVec.ofNat 64 3 = e.base + 0x54#64 := by
          rw [hsl2_rip, BitVec.add_assoc]; congr 1
        rw [h84]
      have hsf1_live : sf1.ms = none := by rw [hsf1]; exact hsl2_live
      have hsf1_rip : sf1.rip = e.base + 0x54#64 := by rw [hsf1]
      have hsf1_mem : sf1.mem = s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total) := by
        rw [hsf1, hsl2_mem]
      have hsf1_load : bytesLoaded (presetBytes a.preset) e.base sf1.mem := by
        rw [hsf1_mem]
        exact bytesLoaded_of_writeSize_q hload0 hofit (fun p hp => by
          have hca := hadm.dataApart p hp
          simpa [code, hsz, htext] using hca)
      -- i24: xor %eax, %eax at 0x54 (84)
      have hf84 : e.fetch sf1 = some i24 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf1 84 i24
          hsf1_load hsf1_rip rfl (by simp [i24, hsz])
      obtain ⟨sf2, hsf2_raw⟩ : ∃ sf2, sf2 = X86.step i24 sf1 := ⟨_, rfl⟩
      have hst24 := step_xor_zero_d .rax 2 sf1 hsf1_live
      have hsf2_raw_step := hsf2_raw; dsimp only [i24] at hsf2_raw_step; rw [← hsf2_raw_step] at hst24
      obtain ⟨hsf2_live, hsf2_mem', hsf2_rip', hsf2_df', hsf2_rax, hsf2_regs⟩ := hst24
      have hsf2_rip : sf2.rip = e.base + 0x56#64 := by
        rw [hsf2_rip', hsf1_rip, BitVec.add_assoc]; congr 1
      have hsf2_mem : sf2.mem = s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total) := by
        rw [hsf2_mem', hsf1_mem]
      have hsf2_load : bytesLoaded (presetBytes a.preset) e.base sf2.mem := by
        rw [hsf2_mem']; exact hsf1_load
      have hsf2_rsp : sf2.regs.get .rsp = s0.regs.get .rsp := by
        rw [hsf2_regs .rsp (by decide), hsf1]; exact hsl2_rsp
      have hsf2_df : sf2.flags.df = false := by rw [hsf2_df', hsf1]; exact hsl2_df
      -- iRet: ret at 0x56 (86)
      have hf86 : e.fetch sf2 = some iRet := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf2 86 iRet
          hsf2_load hsf2_rip rfl (by simp [iRet, hsz])
      have hret86 : sf2.mem.readSize .q (sf2.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
        rw [hsf2_mem, hsf2_rsp]
        exact readSize_q_writeSize_q_rsp s0.mem e m a a.out _ hofit hbound hadm.stackFits
          hadm.stackApart (fun _ hw => hw)
      have hcanRet : canonical (sf2.mem.readSize .q (sf2.regs.get .rsp)) = true := by
        rw [hret86]; exact hadm.returnCanonical
      obtain ⟨sf, hsf_raw⟩ : ∃ sf, sf = X86.step iRet sf2 := ⟨_, rfl⟩
      have hsf : sf = { sf2 with
          regs := sf2.regs.set .rsp (sf2.regs.get .rsp + 8#64),
          rip := sf2.mem.readSize .q (sf2.regs.get .rsp) } := by
        rw [hsf_raw]; dsimp only [iRet]
        exact step_ret_taken (len := 1) (by simp [Live, hsf2_live]) (by simpa [Cpu.readMem] using hcanRet)
      let tailTr := (observe sl2 [i23, i24, iRet]).map fun x => (x.1.rip, x.2)
      have htail_obs : observe sl2 [i23, i24, iRet] = [(sl2, i23), (sf1, i24), (sf2, iRet)] := by
        simp [observe, ← hsf1_raw, ← hsf2_raw]
      have htail_run : Run e.fetch sl2 tailTr sf := by
        dsimp only [tailTr]; rw [htail_obs]
        refine .step hsl2_live hf81 ?_
        rw [← hsf1_raw]; refine .step hsf1_live hf84 ?_
        rw [← hsf2_raw]; refine .step hsf2_live hf86 ?_
        rw [← hsf_raw]; exact .nil sf
      have hfull_eq : fullInstrs m a = preMidL2Instrs ++ [i23, i24, iRet] := by
        simp [fullInstrs, preMidL2Instrs, midL2, mid, midAndLoop2Instrs, tailInstrs, hL1, htwo, pro]
      have hrun_full : Run e.fetch s0 (preMidL2Tr ++ tailTr) sf := Run.append hrun_pre2 htail_run
      have hmap_full : (preMidL2Tr ++ tailTr).map Prod.snd = fullInstrs m a := by
        simp only [List.map_append, htr_pre2_map, tailTr, htail_obs, List.map_cons, List.map_nil, hfull_eq]
      have hnc_pre : ∀ p ∈ preMidL2Tr ++ [(sl2.rip, i23), (sf1.rip, i24)],
          isCall p.2 = false ∧ isReturn p.2 = false := by
        intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · exact htr_pre2_nc p hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hcloses : closes 0 (preMidL2Tr ++ tailTr) = true := by
        have htt : tailTr = [(sl2.rip, i23), (sf1.rip, i24)] ++ [(sf2.rip, iRet)] := by
          simp [tailTr, htail_obs]
        rw [htt, ← List.append_assoc]
        exact closes_append_ret hnc_pre rfl
      have hfold_pre2 : preMidL2Instrs.foldl (fun st i => X86.step i st) s0 = sl2 := by
        have hr2 := run_foldl_eq hrun_pre2
        rwa [htr_pre2_map] at hr2
      have hobs_full : observe s0 (fullInstrs m a) = preMidL2Obs ++ observe sl2 [i23, i24, iRet] := by
        rw [hfull_eq, observe_append, hfold_pre2, hobs_pre2]
      have hacc_tail : accessList (observe sl2 [i23, i24, iRet]) =
          [⟨true, addr a.out, 8⟩, ⟨false, s0.regs.get .rsp, 8⟩] := by
        rw [htail_obs]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
          dataAccesses, operandAccess, i23, i24, iRet, hEa23, hsf2_rsp]
        rfl
      have hacc_full : accessList (observe s0 (fullInstrs m a)) = fullAccesses m a (s0.regs.get .rsp) := by
        rw [hobs_full, accessList, List.flatMap_append]
        change accessList preMidL2Obs ++ accessList (observe sl2 [i23, i24, iRet]) = _
        rw [hacc_pre2, hacc_tail]
        dsimp only [preMidL2Acc]
        rw [hacc_pro, hacc_l1.1, hacc_l2.1]
        simp [fullAccesses, midAndLoop2Accesses, tailAccesses, hL1, htwo, List.append_assoc]
      have hproj_reads : (project e sf (preMidL2Tr ++ tailTr)).reads =
          (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
            DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
      have hproj_writes : (project e sf (preMidL2Tr ++ tailTr)).writes =
          (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
            DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
      have hproj_calls : (project e sf (preMidL2Tr ++ tailTr)).calls = [] := by
        simp only [project, hmap_full]
        apply calls_eq_nil_of_no_call
        intro y hy
        have hy' := observe_mem_snd hy
        rw [hfull_eq, List.mem_append] at hy'
        rcases hy' with h | h
        · rw [← htr_pre2_map, List.mem_map] at h
          rcases h with ⟨z, hz, hzeq⟩
          rw [← hzeq]; exact (htr_pre2_nc z hz).1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> rw [h] <;> rfl
      have hproj_steps : (project e sf (preMidL2Tr ++ tailTr)).steps = (fullInstrs m a).length := by
        simp [project, ← hmap_full]
      have hsf_mem : sf.mem = s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total) := by
        rw [hsf, hsf2_mem]
      have hst : (project e sf (preMidL2Tr ++ tailTr)).status = Status.OK := by
        simp only [project, Status.OK, hsf]
        rw [regs_set_ne _ _ _ (by decide), hsf2_rax]; rfl
      have hguar_result : spec.result m a (project e sf (preMidL2Tr ++ tailTr)).status
          (project e sf (preMidL2Tr ++ tailTr)).after := by
        change GetPendingBalanceToWithdrawForBuilder.result m a _ _
        rw [result_eq_twoPhaseOutcome, htwo]
        refine ⟨hst, htotal_lt, ?_⟩
        change u64At (fun p => sf.mem.read p) a.out = total
        rw [hsf_mem]
        change readLE (s0.mem.writeN (addr a.out) (BitVec.ofNat 64 total) 8).read a.out 8 = total
        rw [readLE_write8 s0.mem a.out (BitVec.ofNat 64 total) hofit, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt htotal_lt]
      have hguar_writes : ∀ p ∈ (project e sf (preMidL2Tr ++ tailTr)).writes,
          spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [hproj_writes] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨accd, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
        simp only [fullAccesses, midAndLoop2Accesses, tailAccesses, hL1, htwo, List.mem_append] at hacc_in
        rcases hacc_in with ((h1 | h2) | h3) | hw
        · rw [← hacc_pro] at h1
          rw [(hpro_l1_reads accd (List.mem_append_left _ h1)).1] at hacc_w; simp at hacc_w
        · rw [← hacc_l1.1] at h2
          rw [(hpro_l1_reads accd (List.mem_append_right _ h2)).1] at hacc_w; simp at hacc_w
        · rw [← hacc_l2.1] at h3
          rw [(hreads_pre2 accd (List.mem_append_right _ h3)).1] at hacc_w; simp at hacc_w
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_of_add hofit hj)
          · simp at hacc_w
      have hguar_reads : ∀ p ∈ (project e sf (preMidL2Tr ++ tailTr)).reads, spec.readable m a p := by
        intro p hp
        rw [hproj_reads] at hp
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨accd, ⟨hacc_in, hacc_w⟩, hp_acc⟩, hnot_st, _⟩
        simp only [fullAccesses, midAndLoop2Accesses, tailAccesses, hL1, htwo, List.mem_append] at hacc_in
        rcases hacc_in with ((h1 | h2) | h3) | hw
        · rw [← hacc_pro] at h1
          exact (hpro_l1_reads accd (List.mem_append_left _ h1)).2 p hp_acc
        · rw [← hacc_l1.1] at h2
          exact (hpro_l1_reads accd (List.mem_append_right _ h2)).2 p hp_acc
        · rw [← hacc_l2.1] at h3
          exact (hreads_pre2 accd (List.mem_append_right _ h3)).2 p hp_acc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp at hacc_w
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
      have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
          (project e sf (preMidL2Tr ++ tailTr)).after p = m p := by
        intro p hnw _ _
        change sf.mem.read p = m p
        rw [hsf_mem, writeSize_q_unchanged s0.mem a.out _ hofit p hnw, hadm.memory p]
      have hguar_stack : (project e sf (preMidL2Tr ++ tailTr)).stack ≤ spec.stackBound .x86_64 m a := by
        have hne : observe s0 (fullInstrs m a) ≠ [] := by
          rw [hobs_full]; intro hc; apply hobs_pre2_ne; exact (List.append_eq_nil_iff.mp hc).1
        have hconst : ∀ y ∈ observe s0 (fullInstrs m a), (s0.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
          intro y hy
          rw [hobs_full, List.mem_append] at hy
          have hy_rsp : y.1.regs.get .rsp = s0.regs.get .rsp := by
            rcases hy with hy | hy
            · exact hobs_pre2_rsp y hy
            · rw [htail_obs] at hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · exact hsl2_rsp
              · rw [hsf1]; exact hsl2_rsp
              · exact hsf2_rsp
          rw [hy_rsp]
          have h8 : s0.regs.get .rsp + 8 - s0.regs.get .rsp = 8#64 := by bv_omega
          rw [h8]; decide
        have hsu := stackUse_eq_of_const e (observe s0 (fullInstrs m a)) 8 hconst hne
        simp only [project, hmap_full]; rw [show e.cpu = s0 from rfl, hsu]
        simp [spec, GetPendingBalanceToWithdrawForBuilder.spec]
      have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a
          (project e sf (preMidL2Tr ++ tailTr)) :=
        { result := hguar_result
          writes := hguar_writes
          reads := fun p hp => Or.inl (hguar_reads p hp)
          unchanged := hguar_unchanged
          rollback := fun hnz _ => absurd hst hnz
          noFailedEffects := fun hnz => absurd hst hnz
          calls := by rw [hproj_calls]; simp
          effects := by simp [project, spec, GetPendingBalanceToWithdrawForBuilder.spec]
          stack := hguar_stack
          steps := by rw [hproj_steps]; exact fullInstrs_length_le m a }
      have hret : Returned e sf := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact hret86.symm ▸ (by rw [hsf, hsf2_mem, hsf2_rsp])
        · rw [hsf]; change (sf2.regs.set .rsp (sf2.regs.get .rsp + 8)).get .rsp = _; rw [regs_set_same, hsf2_rsp]
        · intro g hg
          rw [hsf]; change (sf2.regs.set .rsp _).get g = _
          rw [regs_set_ne _ .rsp g (callee_saved_ne_rsp hg).symm,
            hsf2_regs g (callee_saved_ne_rax hg), hsf1]
          exact hsl2_cs g hg
        · rw [hsf]; dsimp only [Cpu.setReg]; exact hsf2_df
      refine ⟨sf, preMidL2Tr ++ tailTr, hrun_full, hcloses, hguar, hret,
        hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps, ?_⟩
      simp [expectedPCs, htwo, hpc_pre2, tailTr, htail_obs, hsl2_rip, hsf1_rip, hsf2_rip, pcsAt]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

def nonintegerState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx, s.fsBase, s.gsBase)

private theorem nonintegerState_halt (s : Cpu) (err : MsErr) :
    nonintegerState (s.halt err) = nonintegerState s := by
  unfold Cpu.halt
  split <;> rfl

private theorem nonintegerState_setRipChecked (s : Cpu) (addr : Val) :
    nonintegerState (s.setRipChecked addr) = nonintegerState s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · exact nonintegerState_halt _ _

set_option maxHeartbeats 4000000 in
private theorem decoded_preserves_nonintegerState (p : Preset) (s : Cpu) {off : Nat} {i : Instr}
    (hit : instrAt p off = some i) (live : s.ms = none) :
    nonintegerState (X86.step i s) = nonintegerState s := by
  unfold instrAt at hit
  split at hit <;> cases hit
  all_goals simp only [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14,
    i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i26, iRet]
  all_goals
    first
    | (rw [step_mov_reg_mem_q _ _ _ _ live rfl] <;> rfl)
    | (rw [step_mov_mem_reg_q _ _ _ _ live rfl] <;> rfl)
    | (rw [step_mov_reg_imm_d _ _ _ _ live] <;> rfl)
    | (rw [step_lea_q _ _ _ _ live rfl] <;> rfl)
    | (rw [step_cmp_reg_mem_q _ _ _ _ live rfl] <;> rfl)
    | (rw [step_add_reg_mem_q _ _ _ _ live rfl] <;> rfl)
    | (rw [step_add_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_add_reg_op .q _ false _ live rfl] <;> rfl)
    | (rw [step_xor_reg_reg .d _ _ live] <;> rfl)
    | (rw [step_test_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_dec_reg .q _ live] <;> rfl)
    | simp only [X86.step, stopped_of_live live, Op.lockIllegal, Op.anyLocked,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      first
      | apply nonintegerState_setRipChecked
      | (split <;> first | rfl | apply nonintegerState_setRipChecked | apply nonintegerState_halt)

private theorem fetched_preserves_nonintegerState (e : Env) (v : Variant) (img : HasImage e v)
    (s : Cpu) {i : Instr} (hit : e.fetch s = some i) (live : X86.Live s) :
    nonintegerState (X86.step i s) = nonintegerState s := by
  rw [img.2.1] at hit
  unfold fetchAt at hit
  dsimp only at hit
  split at hit
  · rename_i j decoded
    split at hit
    · cases hit
      exact decoded_preserves_nonintegerState v.preset s decoded live
    · contradiction
  · contradiction

private theorem run_preserves_nonintegerState (e : Env) (v : Variant) (img : HasImage e v)
    {s f : Cpu} {trace : List (Val × Instr)} (walked : Run e.fetch s trace f) :
    nonintegerState f = nonintegerState s := by
  induction walked with
  | nil _ => rfl
  | step live hit _ ih =>
    exact ih.trans (fetched_preserves_nonintegerState e v img _ hit live)

/-- The fetched leaf instructions preserve all modeled floating-point and segment-base state. -/
theorem exec_preserves_nonintegerState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (admitted : machine.admissible e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (execution : machine.exec e f run) :
    nonintegerState f = nonintegerState e.cpu := by
  obtain ⟨v, _, _, img⟩ := admitted.2
  obtain ⟨_, walked, _, _⟩ := execution
  exact run_preserves_nonintegerState e v img walked

/-! ### PublicTrace & NonVacuity -/

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {base : Nat}
    (_hfit : Fits base 8) (h : ∀ j, j < 8 → m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    u64At m₁ base = u64At m₂ base := by
  have hrec : ∀ w off, off + w ≤ 8 → readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw
      simp only [readLE]
      have h1 : m₁ (addr (base + off)) = m₂ (addr (base + off)) := h off (by omega)
      have hb : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by simp [byteAt, h1]
      have ih' := ih (off + 1) (by omega)
      rw [← Nat.add_assoc] at ih'
      rw [hb, ih']
  simpa [u64At] using hrec 8 0 (by omega)

private theorem loop1_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hvi : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hpo : partOffset m₁ a = partOffset m₂ a)
    (hitems : ∀ i < partCount m₁ a,
      withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i ∧
      withdrawalAmount m₁ a i = withdrawalAmount m₂ a i) :
    ∀ rem acc idx, idx + rem = partCount m₁ a →
      withdrawalsLoopOutcome m₁ a acc idx rem = withdrawalsLoopOutcome m₂ a acc idx rem ∧
      loop1Instrs m₁ a acc idx rem = loop1Instrs m₂ a acc idx rem ∧
      loop1Accesses m₁ a acc idx rem = loop1Accesses m₂ a acc idx rem
  | 0, acc, idx, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, acc, idx, hsum => by
    have hidx : idx < partCount m₁ a := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    have hwa : withdrawalAddr m₁ a idx = withdrawalAddr m₂ a idx := by simp only [withdrawalAddr, hpo]
    simp only [withdrawalsLoopOutcome, loop1Instrs, loop1Accesses, hevi, hvi, heamt, hwa]
    by_cases hm : withdrawalBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + withdrawalAmount m₂ a idx < 2 ^ 64
      · obtain ⟨ih1, ih2, ih3⟩ :=
          loop1_pub_eq hvi hpo hitems rem (acc + withdrawalAmount m₂ a idx) (idx + 1) (by omega)
        simp only [hs, ↓reduceIte, ih1, ih2, ih3, and_self]
      · simp [hs]
    · obtain ⟨ih1, ih2, ih3⟩ := loop1_pub_eq hvi hpo hitems rem acc (idx + 1) (by omega)
      simp only [hm, ↓reduceIte, ih1, ih2, ih3, and_self]

private theorem loop2_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hvi : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hitems : ∀ i < paymentsCount a.preset,
      paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i ∧
      paymentAmount m₁ a i = paymentAmount m₂ a i) :
    ∀ rem' acc idx, idx + (rem' + 1) = paymentsCount a.preset →
      paymentsLoopOutcome m₁ a acc idx (rem' + 1) = paymentsLoopOutcome m₂ a acc idx (rem' + 1) ∧
      loop2Instrs m₁ a acc idx rem' = loop2Instrs m₂ a acc idx rem' ∧
      loop2Accesses m₁ a acc idx rem' = loop2Accesses m₂ a acc idx rem'
  | 0, acc, idx, hsum => by
    have hidx : idx < paymentsCount a.preset := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    rw [paymentsLoopOutcome_succ m₁, paymentsLoopOutcome_succ m₂]
    simp only [paymentsLoopOutcome, loop2Instrs, loop2Accesses, hevi, hvi, heamt]
    exact ⟨trivial, trivial, trivial⟩
  | rem' + 1, acc, idx, hsum => by
    have hidx : idx < paymentsCount a.preset := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    rw [paymentsLoopOutcome_succ m₁, paymentsLoopOutcome_succ m₂]
    simp only [loop2Instrs, loop2Accesses, hevi, hvi, heamt]
    by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + paymentAmount m₂ a idx < 2 ^ 64
      · obtain ⟨ih1, ih2, ih3⟩ :=
          loop2_pub_eq hvi hitems rem' (acc + paymentAmount m₂ a idx) (idx + 1) (by omega)
        simp only [hs, ↓reduceIte, ih1, ih2, ih3, and_self]
      · simp [hs]
    · obtain ⟨ih1, ih2, ih3⟩ := loop2_pub_eq hvi hitems rem' acc (idx + 1) (by omega)
      simp only [hm, ↓reduceIte, ih1, ih2, ih3, and_self]

private theorem publicTraceOfInputs (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Cpu) (r₁ r₂ : Lantern.Contract.Run)
    (hent1 : spec.entry m₁ a) (hent2 : spec.entry m₂ a)
    (hadm1 : machine.admissible e₁ m₁ a) (hadm2 : machine.admissible e₂ m₂ a)
    (hpub : SamePublic e₁ e₂) (inputs : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a)
    (hex1 : machine.exec e₁ f₁ r₁) (hex2 : machine.exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ := hadm1
  obtain ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ := hadm2
  obtain ⟨f1', tr1', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f2', tr2', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr₂ hc₂
  obtain ⟨hvi, hpo, hpc, hwitems, hpitems⟩ := inputs
  obtain ⟨hlo1, hli1, hla1⟩ := loop1_pub_eq hvi hpo hwitems (partCount m₁ a) 0 0 (Nat.zero_add _)
  have hpc_ge : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
  have hpc_eq : paymentsCount a.preset - 1 + 1 = paymentsCount a.preset := Nat.sub_add_cancel hpc_ge
  have hmid :
      twoPhaseOutcome m₁ a = twoPhaseOutcome m₂ a ∧
      midAndLoop2Instrs m₁ a = midAndLoop2Instrs m₂ a ∧
      midAndLoop2Accesses m₁ a = midAndLoop2Accesses m₂ a := by
    have hlo1' : withdrawalsLoopOutcome m₁ a 0 0 (partCount m₁ a) =
        withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) := hpc ▸ hlo1
    simp only [twoPhaseOutcome, midAndLoop2Instrs, midAndLoop2Accesses, hlo1']
    cases withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some acc1 =>
      obtain ⟨hlo2, hli2, hla2⟩ := loop2_pub_eq hvi hpitems (paymentsCount a.preset - 1) acc1 0 (by omega)
      rw [hpc_eq] at hlo2
      exact ⟨hlo2, congrArg ([i14 a.preset, i15 a.preset] ++ ·) hli2, hla2⟩
  obtain ⟨htwo, hmi, hma⟩ := hmid
  have hfull_i : fullInstrs m₁ a = fullInstrs m₂ a := by
    simp only [fullInstrs, tailInstrs]; rw [hli1, hmi, htwo, hpc]
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hfull_a : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) = fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    simp only [fullAccesses, tailAccesses]; rw [hla1, hma, htwo, hrsp_eq, hpc]
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hpub.2.2, hb2]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hpub.1, hpub.2.1]
    simp [hst, hcd]
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrds1, hrds2, hfull_a, hfilt]
  · rw [hwrs1, hwrs2, hfull_a, hfilt]
  · rw [hstp1.1, hstp2.1, hfull_i]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ same agree run₁ run₂
  apply publicTraceOfInputs e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ same _ run₁ run₂
  exact Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree he₁ (fun p hp => agree p hp.inFootprint id)


private theorem expectedPCs_public (base : Val) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (h : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a) :
    expectedPCs base m₁ a = expectedPCs base m₂ a := by
  have loop2 (rem : Nat) : ∀ idx acc, idx + (rem + 1) ≤ paymentsCount a.preset →
      loop2PCs base m₁ a acc idx rem = loop2PCs base m₂ a acc idx rem := by
    induction rem with
    | zero =>
      intro idx acc hsum
      obtain ⟨hindex, hamount⟩ := h.payments idx (by omega)
      simp only [loop2PCs, h.index, hindex, hamount]
    | succ rem ih =>
      intro idx acc hsum
      obtain ⟨hindex, hamount⟩ := h.payments idx (by omega)
      simp only [loop2PCs, h.index, hindex, hamount]
      by_cases hm : paymentBuilderIndex m₂ a idx = builderIndexVal m₂ a
      · simp only [hm, ↓reduceIte]
        by_cases hs : acc + paymentAmount m₂ a idx < 2 ^ 64
        · simp only [hs, ↓reduceIte, ih (idx + 1) _ (by omega)]
        · simp only [hs, ↓reduceIte]
      · simp only [hm, ↓reduceIte, ih (idx + 1) acc (by omega)]
  have loop1 (rem : Nat) : ∀ idx acc, idx + rem ≤ partCount m₁ a →
      loop1PCs base m₁ a acc idx rem = loop1PCs base m₂ a acc idx rem := by
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hsum
      obtain ⟨hindex, hamount⟩ := h.withdrawals idx (by omega)
      simp only [loop1PCs, h.index, hindex, hamount]
      by_cases hm : withdrawalBuilderIndex m₂ a idx = builderIndexVal m₂ a
      · simp only [hm, ↓reduceIte]
        by_cases hs : acc + withdrawalAmount m₂ a idx < 2 ^ 64
        · simp only [hs, ↓reduceIte, ih (idx + 1) _ (by omega)]
        · simp only [hs, ↓reduceIte]
      · simp only [hm, ↓reduceIte, ih (idx + 1) acc (by omega)]
  obtain ⟨hw, _, _⟩ := loop1_pub_eq h.index h.offset h.withdrawals (partCount m₁ a) 0 0 (Nat.zero_add _)
  have hw' : withdrawalsLoopOutcome m₁ a 0 0 (partCount m₁ a) =
      withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) := h.count ▸ hw
  unfold expectedPCs midAndLoop2PCs twoPhaseOutcome
  rw [loop1 _ 0 0 (by omega), hw', h.count]
  cases withdrawalsLoopOutcome m₂ a 0 0 (partCount m₂ a) with
  | none => rfl
  | some acc =>
    have hcount : 1 ≤ paymentsCount a.preset := by cases a.preset <;> decide
    obtain ⟨hresult, _, _⟩ := loop2_pub_eq h.index h.payments
      (paymentsCount a.preset - 1) acc 0 (by omega)
    rw [Nat.sub_add_cancel hcount] at hresult
    dsimp only
    rw [loop2 (paymentsCount a.preset - 1) 0 acc (by omega), hresult]

/-- Every recorded RIP agrees across two actual linked executions of the loop. -/
theorem pcTrace_eq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (he₁ : spec.entry m₁ a) (he₂ : spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (same : SamePublic e₁ e₂) (inputs : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a)
    {f₁ f₂ : Cpu} {trace₁ trace₂ : List (Val × Instr)}
    (walk₁ : Lantern.Models.X86_64.Run e₁.fetch e₁.cpu trace₁ f₁)
    (walk₂ : Lantern.Models.X86_64.Run e₂.fetch e₂.cpu trace₂ f₂)
    (return₁ : closes 0 trace₁ = true) (return₂ : closes 0 trace₂ = true) :
    trace₁.map Prod.fst = trace₂.map Prod.fst := by
  obtain ⟨⟨hfix₁, hadm₁, bound₁⟩, variant₁⟩ := ha₁
  obtain ⟨⟨hfix₂, hadm₂, bound₂⟩, variant₂⟩ := ha₂
  obtain ⟨_, _, proof₁, closes₁, _, _, _, _, _, _, pcs₁⟩ :=
    eval_fn e₁ m₁ a he₁ hfix₁ hadm₁ bound₁ variant₁
  obtain ⟨_, _, proof₂, closes₂, _, _, _, _, _, _, pcs₂⟩ :=
    eval_fn e₂ m₂ a he₂ hfix₂ hadm₂ bound₂ variant₂
  obtain ⟨rfl, rfl⟩ := closes_unique walk₁ return₁ proof₁ closes₁
  obtain ⟨rfl, rfl⟩ := closes_unique walk₂ return₂ proof₂ closes₂
  rw [pcs₁.2, pcs₂.2, same.1, expectedPCs_public _ _ _ _ inputs]


private theorem abiWitness : ∃ (e : Env) (m : Lantern.Reference.Memory) (a : GetPendingBalanceToWithdrawForBuilder.ABI.Args),
    GetPendingBalanceToWithdrawForBuilder.ABI.Entry m a ∧ machine.admissible e m a.toArgs ∧
      (∀ p, Within a.state a.stateBytes p → (e.authority.readable p) ∧ ¬Contract.stack e p) := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem : Mem := mem0.writeSize .q (addr (a.state + builderPendingWithdrawalsOffset .minimal))
    (BitVec.ofNat 64 0x3948)
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set
    .rsi (addr a.builderIndex)).set .rdx (addr a.out)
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
  have hload0 : bytesLoaded bytes1 base mem0 := mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hload : bytesLoaded bytes1 base mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hnotW : ¬Within (a.state + builderPendingWithdrawalsOffset .minimal) 8
        (base + BitVec.ofNat 64 k.val) := by
      have hk : k.val < 93 := by simpa [show bytes1.size = 93 from by decide] using k.isLt
      dsimp only [base, a]
      unfold Within builderPendingWithdrawalsOffset
      rw [addr_add_nat _ _ (by omega)]
      intro h; simp only [addr, BitVec.toNat_ofNat] at h
      omega
    dsimp only [mem]
    rw [writeSize_q_unchanged mem0 _ _ (by dsimp only [a]; unfold Fits builderPendingWithdrawalsOffset; decide) _ hnotW]
    exact (hload0.2 k).2
  have hpoff_val : partOffset mem.read a = 0x3948 := by
    change readLE mem.read (a.state + builderPendingWithdrawalsOffset .minimal) 8 = 0x3948
    dsimp only [mem, Mem.writeSize, Size.bytes]
    rw [readLE_write8 mem0 _ _ (by dsimp only [a]; unfold Fits builderPendingWithdrawalsOffset; decide)]
    decide
  have hpcnt_val : partCount mem.read a = 0 := by
    have heq : ∀ j < 8, mem.read (addr (a.state + builderPendingWithdrawalsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      dsimp only [mem]
      rw [writeSize_q_unchanged mem0 _ _ (by dsimp only [a]; unfold Fits builderPendingWithdrawalsOffset; decide) _
        (by
          dsimp only [a]; unfold Within builderPendingWithdrawalsCountOffset builderPendingWithdrawalsOffset
          intro hw; bv_omega)]
      change (mkCodeMem base bytes1).read (addr (a.state + builderPendingWithdrawalsCountOffset .minimal + j)) = 0#8
      simp only [mkCodeMem, Mem.read]
      have hfind2 : (List.map (fun k : Fin bytes1.size => (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes1[k.val].toNat))
          (List.finRange bytes1.size)).find?
          (fun p => p.fst == addr (a.state + builderPendingWithdrawalsCountOffset .minimal + j)) = none := by
        rw [List.find?_eq_none]; intro p hp; simp only [List.mem_map] at hp
        rcases hp with ⟨k, _, rfl⟩
        simp only [beq_iff_eq]; intro h
        have h' : addr (a.state + builderPendingWithdrawalsCountOffset .minimal + j) = base + BitVec.ofNat 64 k.val := h.symm
        have h1 := congrArg BitVec.toNat h'
        have hk : k.val < 93 := by simpa [show bytes1.size = 93 from by decide] using k.isLt
        dsimp only [base, a] at h1; unfold builderPendingWithdrawalsCountOffset builderPendingWithdrawalsOffset at h1
        simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      rw [hfind2]; rfl
    have hrec : ∀ w off, off + w ≤ 8 →
        (∀ j < w, mem.read (addr (a.state + builderPendingWithdrawalsCountOffset .minimal + off + j)) = 0#8) →
        readLE mem.read (a.state + builderPendingWithdrawalsCountOffset .minimal + off) w = 0 := by
      intro w
      induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro off hw hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt mem.read (a.state + builderPendingWithdrawalsCountOffset .minimal + off)).toNat = 0 := by
          simp [byteAt, hb0]
        have hrest := ih (off + 1) (by omega) (fun j hj => by
          have h1 := hsub (j + 1) (by omega)
          rwa [show a.state + builderPendingWithdrawalsCountOffset .minimal + off + (j + 1) =
            a.state + builderPendingWithdrawalsCountOffset .minimal + (off + 1) + j from by omega] at h1)
        have hrest' : readLE mem.read
            (a.state + builderPendingWithdrawalsCountOffset .minimal + off + 1) w = 0 := by
          simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    exact hrec 8 0 (Nat.le_refl 8) (fun j hj => by simpa using heq j hj)
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  let fullArgs : GetPendingBalanceToWithdrawForBuilder.ABI.Args := ⟨a, 0x3948⟩
  refine ⟨e, mem.read, fullArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩, ?_⟩
  · exact ⟨by decide, by unfold Fits; decide, by change partOffset mem.read a % 8 = 0; rw [hpoff_val],
      by change GetPendingBalanceToWithdrawForBuilder.ABI.fixedStateBytes .minimal ≤ partOffset mem.read a; rw [hpoff_val]; decide,
      by change partOffset mem.read a + withdrawalMemBytes * partCount mem.read a ≤ 0x3948
         rw [hpoff_val, hpcnt_val]; decide,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by unfold Apart; decide, by unfold Apart; decide⟩
  · change Admissible (argsList a) (spec.readable mem.read a) (spec.writable mem.read a) e mem.read
    refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, GetPendingBalanceToWithdrawForBuilder.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, GetPendingBalanceToWithdrawForBuilder.argsList, a,
              sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr1 : mem.readSize .q rsp = mem0.readSize .q rsp := by
            apply readSize_eq_of_agree
            intro j hj
            dsimp only [mem]
            exact writeSize_q_unchanged mem0 _ _
              (by dsimp only [a]; unfold Fits builderPendingWithdrawalsOffset; decide) _ (by
              dsimp only [a, rsp]; unfold Within builderPendingWithdrawalsOffset; bv_omega)
          have hr0 : mem0.readSize .q rsp = 0#64 := by
            have hzero : ∀ j < 8, mem0.read (rsp + BitVec.ofNat 64 j) = ({} : Mem).read (rsp + BitVec.ofNat 64 j) := by
              intro j hj
              simp only [mem0, mkCodeMem, Mem.read]
              have hfind : (List.map (fun k : Fin bytes1.size =>
                  (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes1[k.val].toNat))
                  (List.finRange bytes1.size)).find? (fun p => p.fst == rsp + BitVec.ofNat 64 j) = none := by
                rw [List.find?_eq_none]; intro p hp; simp only [List.mem_map] at hp
                rcases hp with ⟨k, _, rfl⟩
                simp only [beq_iff_eq]; intro h
                have h1 := congrArg BitVec.toNat h
                have hk : k.val < 93 := by simpa [show bytes1.size = 93 from by decide] using k.isLt
                dsimp only [base, rsp] at h1
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
              rw [hfind]; rfl
            rw [readSize_eq_of_agree mem0 {} rsp hzero]; decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr1, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 93
            bv_omega
          · dsimp only [spec, GetPendingBalanceToWithdrawForBuilder.spec, readable]
            rw [hpoff_val, hpcnt_val]
            dsimp only [a]
            unfold Within beaconStateMinBytes builderPendingWithdrawalsCountOffset builderPendingWithdrawalsOffset
            bv_omega
          · dsimp only [spec, GetPendingBalanceToWithdrawForBuilder.spec, writable]
            dsimp only [a]; unfold Within; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 93
          dsimp only [a] at hp
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

  · intro p hp
    refine ⟨trivial, ?_⟩
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x3948 at hp
    intro hstack
    have hs : (p - 0x20008#64).toNat < 8 := by
      have hbound : e.bound = 8 := rfl
      have hrsp : e.cpu.regs.get .rsp = rsp := by
        dsimp only [e, cpu, regs]
        rw [Regs.get_set_ne _ .rdx .rsp _ (by decide), Regs.get_set_ne _ .rsi .rsp _ (by decide),
          Regs.get_set_ne _ .rdi .rsp _ (by decide), Regs.get_set_same]
      have hlow : Contract.stackLow e = 0x20008#64 := by
        unfold Contract.stackLow
        rw [hrsp, hbound]
        decide
      unfold Contract.stack at hstack
      rw [hlow, hbound] at hstack
      exact hstack
    have heq : ((p - 0x20008#64) + 0x20008#64).toNat = p.toNat :=
      congrArg BitVec.toNat (BitVec.sub_add_cancel p 0x20008#64)
    rw [BitVec.toNat_add] at heq
    change ((p - 0x20008#64).toNat + 0x20008) % 2 ^ 64 = p.toNat at heq
    rw [Nat.mod_eq_of_lt (by omega)] at heq
    omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, hav, _⟩ := abiWitness
  exact ⟨e, m, a.toArgs, he.footprint, hav⟩

end Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder

namespace Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine

abbrev stepBound : Lantern.Reference.Memory →
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound

theorem equal : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal

theorem publicTrace : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.nonVacuity

end Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder

namespace Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI

open Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder
open Lantern.Reference Lantern.Models
open Lantern.Proofs.X86_64.Contract

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args :=
  Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.machine Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine
    (fun e p => e.authority.readable p) (fun e f => nonintegerState f = nonintegerState e.cpu)

abbrev stepBound (m : Lantern.Reference.Memory) (a : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args) : Nat :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m a.toArgs

theorem equal : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.spec.Equal .x86_64 stepBound machine := by
  apply Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.equal _ _ Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal
  · intro e m a f r he hav run
    exact exec_preserves_nonintegerState e m a hav run
  · intro e m a p hav index stackRegion
    exact ((hav.1.2.1).stackApart p stackRegion).2.1 (Or.inr (Or.inr index))

theorem publicTrace : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ same agree run₁ run₂
  apply publicTraceOfInputs e₁ e₂ m₁ m₂ a.toArgs f₁ f₂ r₁ r₂
    he₁.footprint he₂.footprint ha₁.1 ha₂.1 same _ run₁ run₂
  exact Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree he₁.footprint (Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.agreePublicBytes he₁ agree)

def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Address) : Prop :=
  ∃ trace : List (X86.Val × X86.Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧
    closes 0 trace = true ∧ pcs = trace.map Prod.fst

theorem controlTrace : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ same agree
  rintro ⟨_, walk₁, return₁, rfl⟩ ⟨_, walk₂, return₂, rfl⟩
  apply pcTrace_eq e₁ e₂ m₁ m₂ a.toArgs he₁.footprint he₂.footprint ha₁.1 ha₂.1 same _ walk₁ walk₂ return₁ return₂
  exact Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree he₁.footprint (Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.agreePublicBytes he₁ agree)

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, hav, hfull⟩ := abiWitness
  exact ⟨e, m, a, he, hav, hfull⟩

end Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI
