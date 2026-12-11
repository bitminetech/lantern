import LanternReference.GetTotalBalance
import LanternModels.X86_64.lantern_get_total_balanceImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_total_balance` (`fork` object, 74 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_total_balance

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_total_balance
open Lantern.Reference
open Lantern.Reference.GetTotalBalance
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetTotalBalance.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  15 + 8 * indicesCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 74 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> · subst hp; rfl

private def i0 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private def i1 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsOffset p) }), 7⟩
private def i2 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i3 : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := BitVec.ofNat 64 indexListCountOffset }), 4⟩
private def i4 : Instr :=
  ⟨.lea .q .rsi { base := some .rsi, disp := BitVec.ofNat 64 indexListFixedOffset }, 4⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i6 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i7 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private def i8 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩
private def i9 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 8#64), 4⟩
private def i10 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 7#8), 4⟩
private def i11 : Instr :=
  ⟨.bin .add .q (.reg .rax)
    (.mem { base := some .r8, index := some .r9, scale := .s1, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset }), 5⟩
private def i12 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i13 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private def i14 : Instr := ⟨.mov .q (.reg .r9) (.imm (BitVec.ofNat 64 effectiveBalanceIncrement)), 7⟩
private def i15 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
private def i16 : Instr := ⟨.jcc .a 3#64, 2⟩
private def i17 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
private def i18 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i19 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i20 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some (i0 p)
  | 0x07 => some (i1 p)
  | 0x0e => some i2
  | 0x11 => some i3
  | 0x15 => some i4
  | 0x19 => some i5
  | 0x1b => some i6
  | 0x1e => some i7
  | 0x20 => some i8
  | 0x23 => some i9
  | 0x27 => some i10
  | 0x2b => some i11
  | 0x30 => some i12
  | 0x33 => some i13
  | 0x35 => some i14
  | 0x3c => some i15
  | 0x3f => some i16
  | 0x41 => some i17
  | 0x44 => some i18
  | 0x47 => some i19
  | 0x49 => some i20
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

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem index_list_count_fits (m : Lantern.Reference.Memory) (a : Args) :
    indexListCountOffset + 8 ≤ indexListFixedOffset + 8 * indicesCount m a := by
  unfold indexListCountOffset indexListFixedOffset; omega

private theorem fits_validators_off (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + validatorsOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := validators_offset_fits a.preset
  omega

private theorem fits_validators_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := validators_count_offset_fits a.preset
  omega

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

private theorem within_indices_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    {off : Nat} (hoff : off + 8 ≤ indexListFixedOffset + 8 * indicesCount m a)
    (j : Nat) (hj : j < 8) :
    Within a.indices (indexListFixedOffset + 8 * indicesCount m a)
      (addr (a.indices + off) + BitVec.ofNat 64 j) := by
  have hfit' : Fits (a.indices + off) 8 := by unfold Fits at hfit ⊢; omega
  have hadd : addr (a.indices + off) + BitVec.ofNat 64 j = addr (a.indices + off + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.indices + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_indices_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    {off : Nat} (hoff : off + 8 ≤ indexListFixedOffset + 8 * indicesCount m a)
    (j : Nat) (hj : j < 8) :
    Within a.indices (indexListFixedOffset + 8 * indicesCount m a) (addr (a.indices + off + j)) := by
  have hlt : a.indices + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_validator_eff (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {vidx : Nat} (hvidx : vidx < validatorsCount m a)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a vidx + validatorEffectiveBalanceOffset) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  have hmul : validatorMemBytes * vidx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    have : vidx + 1 ≤ validatorsCount m a := hvidx
    calc validatorMemBytes * vidx + validatorMemBytes
        = validatorMemBytes * vidx + validatorMemBytes * 1 := by rw [Nat.mul_one]
      _ = validatorMemBytes * (vidx + 1) := by rw [← Nat.mul_add]
      _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ this
  have h128 : validatorMemBytes = 128 := rfl
  have hoff : validatorEffectiveBalanceOffset = 80 := rfl
  have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
  rw [h128] at hfit hmul
  have hlt_base : validatorAddr m a vidx + validatorEffectiveBalanceOffset + j < 2 ^ 64 := by
    unfold validatorAddr validatorAddrAt
    rw [← hvpo, h128, hoff]
    omega
  have hadd : addr (validatorAddr m a vidx + validatorEffectiveBalanceOffset) + BitVec.ofNat 64 j =
      addr (validatorAddr m a vidx + validatorEffectiveBalanceOffset + j) :=
    addr_add_nat _ j (by omega)
  rw [hadd]
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_base]
  unfold validatorAddr validatorAddrAt
  rw [← hvpo, h128, hoff]
  omega

private theorem within_validator_eff_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {vidx : Nat} (hvidx : vidx < validatorsCount m a)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a vidx + validatorEffectiveBalanceOffset + j)) := by
  unfold Fits at hfit
  have hmul : validatorMemBytes * vidx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    have : vidx + 1 ≤ validatorsCount m a := hvidx
    calc validatorMemBytes * vidx + validatorMemBytes
        = validatorMemBytes * vidx + validatorMemBytes * 1 := by rw [Nat.mul_one]
      _ = validatorMemBytes * (vidx + 1) := by rw [← Nat.mul_add]
      _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ this
  have h128 : validatorMemBytes = 128 := rfl
  have hoff : validatorEffectiveBalanceOffset = 80 := rfl
  have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
  rw [h128] at hfit hmul
  have hlt_base : validatorAddr m a vidx + validatorEffectiveBalanceOffset + j < 2 ^ 64 := by
    unfold validatorAddr validatorAddrAt
    rw [← hvpo, h128, hoff]
    omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_base]
  unfold validatorAddr validatorAddrAt
  rw [← hvpo, h128, hoff]
  omega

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
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have had : a + BitVec.ofNat 64 off + 1#64 = a + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hstep := hsub (j + 1) (by omega)
        simpa [had, Nat.add_assoc, Nat.add_comm 1 j] using hstep)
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

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hload : bytesLoaded bytes base mem) (hfit : Fits a 8)
    (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  have hfit_b := hload.1
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    have hk : ((base + BitVec.ofNat 64 k.val) - base).toNat < bytes.size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have hlt := k.isLt; omega)]
      exact k.isLt
    exact hk
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

private theorem readLE_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat) :
    ∀ w, (∀ j, j < w → m₁ (addr (a + j)) = m₂ (addr (a + j))) →
      readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : byteAt m₁ a = byteAt m₂ a := by
      unfold byteAt
      simpa [Nat.add_zero] using h 0 (Nat.zero_lt_succ w)
    have hr := readLE_eq_of_agree m₁ m₂ (a + 1) w (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (Nat.succ_lt_succ hj))
    simp only [readLE, h0, hr]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j, j < 8 → m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_eq_of_agree m₁ m₂ a 8 h

/-! ### Byte-Slice Decode & Step Helpers -/

-- Instruction byte offsets match the extracted image.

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

private theorem step_mov_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat)
    (hlive : s.ms = none) :
    X86.step ⟨.mov .q (.reg r) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r v,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_imm .q r v (s := s) (len := len) (by simp [Live, hlive])
  simpa [Value.writeView_q, trunc_q] using h

private theorem step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat)
    (hlive : s.ms = none) :
    X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r'),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  simpa [Value.writeView_q, getReg_q] using h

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
    s'.regs.get r = s.regs.get r + s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_op .q r false (.mem ea) (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand, Cpu.readMem]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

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

private theorem step_shl_reg_7_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.shift .shl .q (.reg r) (.imm8 7#8), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = (s.regs.get r) <<< 7 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hc : Flags.shiftCount .q 7#8 = 7 := by decide
  have hne : Flags.shiftCount .q 7#8 ≠ 0 := by rw [hc]; decide
  have hstep := step_shift_reg_nonzero .shl .q r 7#8 (s := s) (len := len) (by simp [Live, hlive]) hne
  rw [hstep]
  dsimp only
  rw [hc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Flags.shiftFlags; simp [Flags.fromResult]
  · simp [Value.writeView_q, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem cc_e_test_self_q (v : Val) (b : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q (Value.trunc .q (v &&& v)) b f) = decide (v.toNat = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; simpa using h

private theorem cc_a_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.isZero, Flags.subResult,
    uval_q, trunc_q]
  have ha := a.isLt
  have hb := b.isLt
  have hsub : (a - b == (0 : Val)) = decide (a.toNat = b.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h0 : (a - b).toNat = 0 := by rw [h]; rfl
      rw [BitVec.toNat_sub] at h0
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, h, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rfl
  rw [hsub]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

/-! ### Trace & DataAccess Invariants -/

private def loopInstrs : Nat → List Instr
  | 0 => [i6, i7]
  | rem + 1 => [i6, i7, i8, i9, i10, i11, i12, i13] ++ loopInstrs rem

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0 a.preset, i1 a.preset, i2, i3, i4, i5] ++
    loopInstrs (indicesCount m a) ++
    (if effectiveBalanceIncrement < sumBalances m a then [i14, i15, i16, i18, i19, i20]
     else [i14, i15, i16, i17, i18, i19, i20])

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    ⟨false, addr (indexAddr a idx), 8⟩ ::
    ⟨false, addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset), 8⟩ ::
    loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
   ⟨false, addr (a.indices + indexListCountOffset), 8⟩] ++
    loopAccesses m a 0 (indicesCount m a) ++
    [⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩]

private theorem loopInstrs_length_le :
    ∀ rem, (loopInstrs rem).length ≤ 2 + 8 * rem
  | 0 => by simp [loopInstrs]
  | rem + 1 => by
    simp only [loopInstrs, List.length_append, List.length_cons, List.length_nil]
    have ih := loopInstrs_length_le rem
    omega

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  simp only [fullInstrs, stepBound]
  have h := loopInstrs_length_le (indicesCount m a)
  by_cases hgt : effectiveBalanceIncrement < sumBalances m a <;>
    simp [hgt, List.length_append] <;> omega

private theorem loopInstrs_no_call_ret :
    ∀ rem x, x ∈ loopInstrs rem → isReturn x = false ∧ isCall x = false
  | 0, x, hx => by
    simp only [loopInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [isReturn, isCall, i6, i7]
  | rem + 1, x, hx => by
    simp only [loopInstrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
    · simp [isReturn, isCall, i6]
    · simp [isReturn, isCall, i7]
    · simp [isReturn, isCall, i8]
    · simp [isReturn, isCall, i9]
    · simp [isReturn, isCall, i10]
    · simp [isReturn, isCall, i11]
    · simp [isReturn, isCall, i12]
    · simp [isReturn, isCall, i13]
    · exact loopInstrs_no_call_ret rem x hrest

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, ha => by
    simp only [loopAccesses, List.mem_cons] at ha
    rcases ha with rfl | rfl | hrest
    · rfl
    · rfl
    · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc,
      idx + rem ≤ indicesCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) →
      (∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ acc.addresses, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hle hfit_part hfit_ind hbounds ha p hp
    simp only [loopAccesses, List.mem_cons] at ha
    rcases ha with rfl | rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hoff : indexListFixedOffset + 8 * idx + 8 ≤
          indexListFixedOffset + 8 * indicesCount m a := by omega
      have hwithin := within_indices_field m a hfit_ind hoff j hj
      exact Or.inr (Or.inr (by
        simpa [indexAddr, Nat.add_assoc] using hwithin))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hv := hbounds idx (by omega)
      exact Or.inr (Or.inl (within_validator_eff m a hfit_part hv j hj))
    · exact ih (idx + 1) acc (by omega) hfit_part hfit_ind hbounds hrest p hp

private theorem ea_addr_base_idx_s1 (s : Cpu) (b idx : GPR) (disp rip : Val) :
    Ea.addr { base := some b, index := some idx, scale := .s1, disp := disp } s rip =
      s.regs.get b + s.regs.get idx + disp := by
  simp [Ea.addr, Ea.offset, Scale.toVal]

/-! ### Loop Induction -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    (hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a)
    (_hnoOv : sumBalances m a < 2 ^ 64) :
    ∀ rem idx acc s,
      idx + rem = indicesCount m a →
      acc + sumBalancesRem m a idx rem 0 = sumBalances m a →
      s.ms = none →
      s.rip = e.base + 27#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .r8 = addr (a.state + validatorsPartOffset m a) →
      s.regs.get .rcx = BitVec.ofNat 64 rem →
      s.regs.get .rsi = addr (indexAddr a idx) →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ sf, sf = (loopInstrs rem).foldl (fun st i => X86.step i st) s ∧
      Run e.fetch s ((observe s (loopInstrs rem)).map fun x => (x.1.rip, x.2)) sf ∧
      sf.ms = none ∧
      sf.rip = e.base + 53#64 ∧
      sf.mem = e.cpu.mem ∧
      sf.flags.df = false ∧
      sf.regs.get .rax = BitVec.ofNat 64 (sumBalances m a) ∧
      sf.regs.get .rdx = addr a.out ∧
      sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s (loopInstrs rem), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s (loopInstrs rem)) = loopAccesses m a idx rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hlive hrip hmem hdf _ hrcx _ hrax hrdx hrsp hcs
    have hsum0 : sumBalancesRem m a idx 0 0 = 0 := rfl
    have hacc_eq : acc = sumBalances m a := by omega
    have hsz := presetBytes_size a.preset
    -- i6: test %rcx, %rcx at 0x1b (27)
    have hf27 : e.fetch s = some i6 := by
      rw [hfetch]
      have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 27 i6 hm hrip
        rfl (by simp [i6, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i6 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.logic .q (Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx))
          (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := e.base + 30#64 } := by
      rw [hs1_raw]; dsimp only [i6]
      rw [step_test_reg_reg .q .rcx .rcx (by simp [Live, hlive])]
      have h30 : s.rip + BitVec.ofNat 64 3 = e.base + 30#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [h30]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 30#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    -- i7: je 0x15 -> 0x35 (53)
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    have hcc7 : Cc.eval .e s1.flags = true := by
      rw [hs1]; dsimp only
      rw [getReg_q, hrcx, cc_e_test_self_q]
      decide
    have hcan53 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 53 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 53#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan53), hcc7]
      have h53 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + 53#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h53]
    have hobs : observe s [i6, i7] = [(s, i6), (s1, i7)] := by simp [observe, ← hs1_raw]
    have hfold : ([i6, i7] : List Instr).foldl (fun st i => X86.step i st) s = s2 := by
      simp [← hs1_raw, ← hs2_raw]
    refine ⟨s2, by simp only [loopInstrs]; exact hfold.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopInstrs, hobs, List.map_cons, List.map_nil]
      exact .step hlive hf27 (hs1_raw ▸ .step hs1_live hf30 (hs2_raw ▸ .nil _))
    · rw [hs2]; exact hs1_live
    · rw [hs2]
    · rw [hs2]; exact hs1_mem
    · rw [hs2, hs1]; exact hdf
    · rw [hs2, hs1, hrax, hacc_eq]
    · rw [hs2, hs1]; exact hrdx
    · rw [hs2, hs1]; exact hrsp
    · intro g hg; rw [hs2, hs1]; exact hcs g hg
    · intro z hz
      simp only [loopInstrs, hobs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1]; exact hrsp
    · simp only [loopInstrs]
      rw [hobs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil,
        accessOf, dataAccesses, operandAccess, i6, i7, loopAccesses]
      rfl
  | succ rem ih =>
    intro idx acc s hidx_lt hacc hlive hrip hmem hdf hr8 hrcx hrsi hrax hrdx hrsp hcs
    have hsz := presetBytes_size a.preset
    have hidx_cnt : idx < indicesCount m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hcnt_lt := GetTotalBalance.u64At_lt m (a.indices + indexListCountOffset)
      change indicesCount m a < 2 ^ 64 at hcnt_lt
      omega
    -- i6: test %rcx, %rcx at 0x1b (27)
    have hf27 : e.fetch s = some i6 := by
      rw [hfetch]
      have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 27 i6 hm hrip
        rfl (by simp [i6, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i6 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.logic .q (Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx))
          (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := e.base + 30#64 } := by
      rw [hs1_raw]; dsimp only [i6]
      rw [step_test_reg_reg .q .rcx .rcx (by simp [Live, hlive])]
      have h30 : s.rip + BitVec.ofNat 64 3 = e.base + 30#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [h30]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 30#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    -- i7: je 0x15 (not taken since rem + 1 ≠ 0) -> 0x20 (32)
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    have hcc7 : Cc.eval .e s1.flags = false := by
      rw [hs1]; dsimp only
      rw [getReg_q, hrcx, cc_e_test_self_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
      exact decide_eq_false (by omega)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 32#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun hc => by rw [hcc7] at hc; cases hc), hcc7]
      have h32 : s1.rip + BitVec.ofNat 64 2 = e.base + 32#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ite_false, h32]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = e.base + 32#64 := by rw [hs2]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
    have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
    -- i8: mov (%rsi), %r9 at 0x20 (32)
    have hf32 : e.fetch s2 = some i8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 32 i8
        hs2_load hs2_rip rfl (by simp [i8, hsz])
    have ha8 : Ea.addr { base := some .rsi } s2 (s2.rip + 3#64) = addr (indexAddr a idx) := by
      have hs2_rsi : s2.regs.get .rsi = addr (indexAddr a idx) := by rw [hs2, hs1]; exact hrsi
      simp [Ea.addr, Ea.offset, hs2_rsi]
    have hidx_fit : Fits (indexAddr a idx) 8 := by
      unfold Fits at hfit_ind ⊢; unfold indexAddr; omega
    have hidx_val : s2.mem.readSize .q (addr (indexAddr a idx)) = BitVec.ofNat 64 (indexAt m a idx) := by
      rw [hs2_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hidx_fit
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with
        regs := s2.regs.set .r9 (BitVec.ofNat 64 (indexAt m a idx)),
        rip := e.base + 35#64 } := by
      rw [hs3_raw]; dsimp only [i8]
      rw [step_mov_reg_mem_q s2 .r9 { base := some .rsi } 3 hs2_live rfl, ha8, hidx_val]
      have h35 : s2.rip + BitVec.ofNat 64 3 = e.base + 35#64 := by
        rw [hs2_rip, BitVec.add_assoc]; congr 1
      rw [h35]
    have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
    have hs3_rip : s3.rip = e.base + 35#64 := by rw [hs3]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    -- i9: add $8, %rsi at 0x23 (35)
    have hf35 : e.fetch s3 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 35 i9
        hs3_load hs3_rip rfl (by simp [i9, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    have hs4_step := step_add_reg_imm_q s3 .rsi 8#64 4 hs3_live
    have hs4_r' : X86.step i9 s3 = s4 := hs4_raw.symm
    dsimp only [i9] at hs4_r'; dsimp only at hs4_step; rw [hs4_r'] at hs4_step
    obtain ⟨hs4_live, hs4_mem_eq, hs4_rip_raw, hs4_df_raw, hs4_rsi_raw, hs4_reg⟩ := hs4_step
    have hs4_mem : s4.mem = e.cpu.mem := hs4_mem_eq.trans hs3_mem
    have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
    have hs4_rip : s4.rip = e.base + 39#64 := by
      rw [hs4_rip_raw, hs3_rip, BitVec.add_assoc]; congr 1
    -- i10: shl $7, %r9 at 0x27 (39)
    have hf39 : e.fetch s4 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 39 i10
        hs4_load hs4_rip rfl (by simp [i10, hsz])
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
    have hs5_step := step_shl_reg_7_q s4 .r9 4 hs4_live
    have hs5_r' : X86.step i10 s4 = s5 := hs5_raw.symm
    dsimp only [i10] at hs5_r'; dsimp only at hs5_step; rw [hs5_r'] at hs5_step
    obtain ⟨hs5_live, hs5_mem_eq, hs5_rip_raw, hs5_df_raw, hs5_r9_raw, hs5_reg⟩ := hs5_step
    have hs5_mem : s5.mem = e.cpu.mem := hs5_mem_eq.trans hs4_mem
    have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
    have hs5_rip : s5.rip = e.base + 43#64 := by
      rw [hs5_rip_raw, hs4_rip, BitVec.add_assoc]; congr 1
    -- i11: add 0x50(%r8, %r9, 1), %rax at 0x2b (43)
    have hf43 : e.fetch s5 = some i11 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 43 i11
        hs5_load hs5_rip rfl (by simp [i11, hsz])
    have hvidx : indexAt m a idx < validatorsCount m a := hbounds idx hidx_cnt
    have hs5_r8 : s5.regs.get .r8 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs5_reg .r8 (by decide), hs4_reg .r8 (by decide), hs3, regs_set_ne _ _ _ (by decide),
        hs2, hs1]
      exact hr8
    have hs5_r9 : s5.regs.get .r9 = BitVec.ofNat 64 (validatorMemBytes * indexAt m a idx) := by
      have hs4_r9 : s4.regs.get .r9 = BitVec.ofNat 64 (indexAt m a idx) := by
        rw [hs4_reg .r9 (by decide), hs3, regs_set_same]
      rw [hs5_r9_raw, hs4_r9]
      apply BitVec.eq_of_toNat_eq
      have h128 : validatorMemBytes = 128 := rfl
      have hmul_lt : validatorMemBytes * indexAt m a idx < 2 ^ 64 := by
        unfold Fits at hfit_part
        have hle : validatorMemBytes * indexAt m a idx ≤ validatorMemBytes * validatorsCount m a :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hvidx)
        rw [h128] at hfit_part hle ⊢
        omega
      have hv_lt : indexAt m a idx < 2 ^ 64 := GetTotalBalance.u64At_lt m _
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt,
        Nat.mod_eq_of_lt hmul_lt]
      have hp2 : 2 ^ 7 = 128 := by decide
      rw [Nat.shiftLeft_eq, hp2, Nat.mul_comm, ← h128, Nat.mod_eq_of_lt hmul_lt]
    have ha11 : Ea.addr
        { base := some .r8, index := some .r9, scale := .s1,
          disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset }
        s5 (s5.rip + 5#64) =
        addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) := by
      rw [ea_addr_base_idx_s1, hs5_r8, hs5_r9]
      have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
      unfold validatorAddr validatorAddrAt addr
      rw [← hvpo, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hveb_fit : Fits (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) 8 := by
      unfold Fits at hfit_part ⊢
      have hmul : validatorMemBytes * indexAt m a idx + validatorMemBytes ≤
          validatorMemBytes * validatorsCount m a := by
        have : indexAt m a idx + 1 ≤ validatorsCount m a := hvidx
        calc validatorMemBytes * indexAt m a idx + validatorMemBytes
            = validatorMemBytes * indexAt m a idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
          _ = validatorMemBytes * (indexAt m a idx + 1) := by rw [← Nat.mul_add]
          _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ this
      have h128 : validatorMemBytes = 128 := rfl
      have hoff : validatorEffectiveBalanceOffset = 80 := rfl
      have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
      rw [h128] at hfit_part hmul
      unfold validatorAddr validatorAddrAt
      rw [← hvpo, h128, hoff]
      omega
    have hveb_val :
        s5.mem.readSize .q (addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset)) =
          BitVec.ofNat 64 (validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs5_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hveb_fit
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
    have hs6_step := step_add_reg_mem_q s5 .rax
      { base := some .r8, index := some .r9, scale := .s1,
        disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset } 5 hs5_live rfl
    have hs6_r' : X86.step i11 s5 = s6 := hs6_raw.symm
    dsimp only [i11] at hs6_r'; dsimp only at hs6_step; rw [hs6_r'] at hs6_step
    obtain ⟨hs6_live, hs6_mem_eq, hs6_rip_raw, hs6_df_raw, hs6_rax_raw, hs6_reg⟩ := hs6_step
    have hs6_mem : s6.mem = e.cpu.mem := hs6_mem_eq.trans hs5_mem
    have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
    have hs6_rip : s6.rip = e.base + 48#64 := by
      rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
    -- i12: dec %rcx at 0x30 (48)
    have hf48 : e.fetch s6 = some i12 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 48 i12
        hs6_load hs6_rip rfl (by simp [i12, hsz])
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i12 s6 := ⟨_, rfl⟩
    have hs7_step := step_dec_reg_q s6 .rcx 3 hs6_live
    have hs7_r' : X86.step i12 s6 = s7 := hs7_raw.symm
    dsimp only [i12] at hs7_r'; dsimp only at hs7_step; rw [hs7_r'] at hs7_step
    obtain ⟨hs7_live, hs7_mem_eq, hs7_rip_raw, hs7_df_raw, hs7_rcx_raw, hs7_reg⟩ := hs7_step
    have hs7_mem : s7.mem = e.cpu.mem := hs7_mem_eq.trans hs6_mem
    have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
    have hs7_rip : s7.rip = e.base + 51#64 := by
      rw [hs7_rip_raw, hs6_rip, BitVec.add_assoc]; congr 1
    -- i13: jmp 0xffffffffffffffe6 (-26) -> e.base + 27 at 0x33 (51)
    have hf51 : e.fetch s7 = some i13 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 51 i13
        hs7_load hs7_rip rfl (by simp [i13, hsz])
    have hcan27 : canonical (s7.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64) = true := by
      have h27 : s7.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 27#64 := by
        rw [hs7_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h27]
      exact bytesLoaded_canonical_at hload0 27 (by rw [hsz]; decide)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i13 s7 := ⟨_, rfl⟩
    have hs8 : s8 = { s7 with rip := e.base + 27#64 } := by
      rw [hs8_raw]; dsimp only [i13]
      rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs7_live]) hcan27]
      have h27 : s7.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 27#64 := by
        rw [hs7_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h27]
    have hs8_live : s8.ms = none := by rw [hs8]; exact hs7_live
    have hs8_rip : s8.rip = e.base + 27#64 := by rw [hs8]
    have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8]; exact hs7_mem
    have hs8_df : s8.flags.df = false := by
      rw [hs8, hs7_df_raw, hs6_df_raw, hs5_df_raw, hs4_df_raw, hs3, hs2, hs1]; exact hdf
    have hs8_r8 : s8.regs.get .r8 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs8, hs7_reg .r8 (by decide), hs6_reg .r8 (by decide)]; exact hs5_r8
    have hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 rem := by
      rw [hs8, hs7_rcx_raw, hs6_reg .rcx (by decide), hs5_reg .rcx (by decide),
        hs4_reg .rcx (by decide), hs3, regs_set_ne _ _ _ (by decide), hs2, hs1, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub]
      have : (BitVec.ofNat 64 (rem + 1)).toNat = rem + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
      have h1 : (1#64 : Val).toNat = 1 := rfl
      rw [this, h1]
      have hlt_r : rem < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_r]
      omega
    have hs8_rsi : s8.regs.get .rsi = addr (indexAddr a (idx + 1)) := by
      have hia : indexAddr a idx + 8 = indexAddr a (idx + 1) := by
        unfold indexAddr; omega
      rw [hs8, hs7_reg .rsi (by decide), hs6_reg .rsi (by decide), hs5_reg .rsi (by decide),
        hs4_rsi_raw, hs3, regs_set_ne _ _ _ (by decide), hs2, hs1, hrsi]
      change addr (indexAddr a idx) + BitVec.ofNat 64 8 = addr (indexAddr a (idx + 1))
      rw [← BitVec.ofNat_add, hia]
    have hs8_rax : s8.regs.get .rax =
        BitVec.ofNat 64 (acc + validatorEffectiveBalance m a (indexAt m a idx)) := by
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs5_reg .rax (by decide), hs4_reg .rax (by decide), hs3,
          regs_set_ne _ _ _ (by decide), hs2, hs1]; exact hrax
      rw [hs8, hs7_reg .rax (by decide), hs6_rax_raw, hs5_rax, ha11, hveb_val, ← BitVec.ofNat_add]
    have hs8_rdx : s8.regs.get .rdx = addr a.out := by
      rw [hs8, hs7_reg .rdx (by decide), hs6_reg .rdx (by decide), hs5_reg .rdx (by decide),
        hs4_reg .rdx (by decide), hs3, regs_set_ne _ _ _ (by decide), hs2, hs1]; exact hrdx
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs8, hs7_reg .rsp (by decide), hs6_reg .rsp (by decide), hs5_reg .rsp (by decide),
        hs4_reg .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide), hs2, hs1]; exact hrsp
    have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : ∀ r ∈ [GPR.rax, .rcx, .rsi, .r9], g ≠ r := by
        intro r hr
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hr with rfl | rfl | rfl | rfl <;> decide
      rw [hs8, hs7_reg g (hne .rcx (by simp)), hs6_reg g (hne .rax (by simp)),
        hs5_reg g (hne .r9 (by simp)), hs4_reg g (hne .rsi (by simp)),
        hs3, regs_set_ne _ _ _ (hne .r9 (by simp)).symm, hs2, hs1]
      exact hcs g hg
    have hacc' : (acc + validatorEffectiveBalance m a (indexAt m a idx)) +
        sumBalancesRem m a (idx + 1) rem 0 = sumBalances m a := by
      have hstep_sum : sumBalancesRem m a idx (rem + 1) 0 =
          validatorEffectiveBalance m a (indexAt m a idx) + sumBalancesRem m a (idx + 1) rem 0 := by
        simp only [sumBalancesRem, Nat.zero_add]
        rw [sumBalancesRem_acc]
      omega
    have hih := ih (idx + 1) (acc + validatorEffectiveBalance m a (indexAt m a idx)) s8
      (by omega) hacc' hs8_live hs8_rip hs8_mem hs8_df hs8_r8 hs8_rcx hs8_rsi hs8_rax
      hs8_rdx hs8_rsp hs8_cs
    have hli : loopInstrs (rem + 1) = [i6, i7, i8, i9, i10, i11, i12, i13] ++ loopInstrs rem := rfl
    have hpre_fold : ([i6, i7, i8, i9, i10, i11, i12, i13] : List Instr).foldl
        (fun st i => X86.step i st) s = s8 := by
      rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
        List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
        List.foldl_cons, ← hs7_raw, List.foldl_cons, ← hs8_raw, List.foldl_nil]
    have hpre_obs : observe s [i6, i7, i8, i9, i10, i11, i12, i13] =
        [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11), (s6, i12), (s7, i13)] := by
      simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
    have hr7 : Run e.fetch s7 [(s7.rip, i13)] s8 := hs8_raw ▸ .step hs7_live hf51 (.nil _)
    have hr6 : Run e.fetch s6 [(s6.rip, i12), (s7.rip, i13)] s8 := .step hs6_live hf48 (hs7_raw ▸ hr7)
    have hr5 : Run e.fetch s5 [(s5.rip, i11), (s6.rip, i12), (s7.rip, i13)] s8 := .step hs5_live hf43 (hs6_raw ▸ hr6)
    have hr4 : Run e.fetch s4 [(s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13)] s8 := .step hs4_live hf39 (hs5_raw ▸ hr5)
    have hr3 : Run e.fetch s3 [(s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13)] s8 := .step hs3_live hf35 (hs4_raw ▸ hr4)
    have hr2 : Run e.fetch s2 [(s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13)] s8 := .step hs2_live hf32 (hs3_raw ▸ hr3)
    have hr1 : Run e.fetch s1 [(s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13)] s8 := .step hs1_live hf30 (hs2_raw ▸ hr2)
    have hpre_run : Run e.fetch s
        ((observe s [i6, i7, i8, i9, i10, i11, i12, i13]).map fun x => (x.1.rip, x.2)) s8 := by
      rw [hpre_obs]
      exact .step hlive hf27 (hs1_raw ▸ hr1)
    have hpre_acc : accessList (observe s [i6, i7, i8, i9, i10, i11, i12, i13]) =
        [⟨false, addr (indexAddr a idx), 8⟩,
         ⟨false, addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset), 8⟩] := by
      rw [hpre_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, i6, i7, i8, i9, i10, i11, i12, i13, ha8, ha11]
      rfl
    rcases hih with ⟨sf, hsf_eq, hrun_tl, hl_live, hl_rip, hl_mem, hl_df, hl_rax, hl_rdx, hl_rsp, hl_cs, hl_obs_rsp, hl_acc⟩
    have hobs_rsp : ∀ z ∈ observe s (loopInstrs (rem + 1)), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [hli, observe_append, hpre_fold, List.mem_append] at hz
      rcases hz with hz | hz
      · have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1]; exact hrsp
        have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2]; exact hs1_rsp
        have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs3, regs_set_ne _ _ _ (by decide)]; exact hs2_rsp
        have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs4_reg .rsp (by decide)]; exact hs3_rsp
        have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs5_reg .rsp (by decide)]; exact hs4_rsp
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs6_reg .rsp (by decide)]; exact hs5_rsp
        have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs7_reg .rsp (by decide)]; exact hs6_rsp
        rw [hpre_obs] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrsp
        · exact hs1_rsp
        · exact hs2_rsp
        · exact hs3_rsp
        · exact hs4_rsp
        · exact hs5_rsp
        · exact hs6_rsp
        · exact hs7_rsp
      · exact hl_obs_rsp z hz
    refine ⟨sf, by rw [hli, List.foldl_append, hpre_fold]; exact hsf_eq, ?_, hl_live, hl_rip, hl_mem, hl_df, hl_rax, hl_rdx, hl_rsp, hl_cs, hobs_rsp, ?_⟩
    · rw [hli, observe_append, hpre_fold, List.map_append]
      exact Run.append hpre_run hrun_tl
    · rw [hli, observe_append, hpre_fold]
      simp only [accessList, List.flatMap_append]
      change accessList (observe s [i6, i7, i8, i9, i10, i11, i12, i13]) ++
          accessList (observe s8 (loopInstrs rem)) =
        loopAccesses m a idx (rem + 1)
      rw [hpre_acc, hl_acc]
      rfl

/-! ### Full Function Evaluation -/

private theorem accessList_append (l₁ l₂ : List (Cpu × Instr)) :
    accessList (l₁ ++ l₂) = accessList l₁ ++ accessList l₂ := by
  simp [accessList, List.flatMap_append]

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hout_fit : Fits a.out 8)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hdisj_out : ∀ p, Within a.out 8 p → ¬(p - e.base).toNat < (presetBytes a.preset).size)
    (s9 : Cpu)
    (hs9_live : s9.ms = none)
    (hs9_rip : s9.rip = e.base + 68#64)
    (hs9_mem : s9.mem = e.cpu.mem)
    (hs9_df : s9.flags.df = false)
    (hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (expectedTotalBalance m a))
    (hs9_rdx : s9.regs.get .rdx = addr a.out)
    (hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g) :
    ∃ s10 s11 s12,
      s10 = X86.step i18 s9 ∧
      s11 = X86.step i19 s10 ∧
      s12 = X86.step i20 s11 ∧
      Run e.fetch s9 [(s9.rip, i18), (s10.rip, i19), (s11.rip, i20)] s12 ∧
      observe s9 [i18, i19, i20] = [(s9, i18), (s10, i19), (s11, i20)] ∧
      accessList (observe s9 [i18, i19, i20]) =
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      s12.ms = none ∧
      (∀ p, s12.mem.read p =
        (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a))).read p) ∧
      s12.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      s12.flags.df = false ∧
      s12.regs.get .rax = 0#64 ∧
      s12.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      (∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s9 [i18, i19, i20], z.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  have hsz := presetBytes_size a.preset
  have hs9_load : bytesLoaded (presetBytes a.preset) e.base s9.mem := by rw [hs9_mem]; exact hload0
  have hf68 : e.fetch s9 = some i18 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 68 i18
      hs9_load hs9_rip rfl (by simp [i18, hsz])
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i18 s9 := ⟨_, rfl⟩
  have ha18 : Ea.addr { base := some .rdx } s9 (s9.rip + 3#64) = addr a.out := by
    simp [Ea.addr, Ea.offset, hs9_rdx]
  have hs10 : s10 = { s9 with
      mem := s9.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)),
      rip := e.base + 71#64 } := by
    rw [hs10_raw]; dsimp only [i18]
    rw [step_mov_mem_reg_q s9 _ .rax 3 hs9_live rfl, ha18, hs9_rax, hs9_rip, BitVec.add_assoc]; congr 1
  have hs10_live : s10.ms = none := by rw [hs10]; exact hs9_live
  have hs10_rip : s10.rip = e.base + 71#64 := by rw [hs10]
  have hs10_load : bytesLoaded (presetBytes a.preset) e.base s10.mem := by
    rw [hs10, hs9_mem]; exact bytesLoaded_of_writeSize_q hload0 hout_fit hdisj_out
  have hf71 : e.fetch s10 = some i19 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 71 i19
      hs10_load hs10_rip rfl (by simp [i19, hsz])
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i19 s10 := ⟨_, rfl⟩
  have hs11_step := step_xor_d_self s10 .rax 2 hs10_live
  have hs11_r' : X86.step i19 s10 = s11 := hs11_raw.symm
  dsimp only [i19] at hs11_r'; dsimp only at hs11_step; rw [hs11_r'] at hs11_step
  obtain ⟨hs11_live, hs11_mem_eq, hs11_rip_raw, hs11_df_raw, hs11_rax_raw, hs11_reg⟩ := hs11_step
  have hs11_rip : s11.rip = e.base + 73#64 := by rw [hs11_rip_raw, hs10_rip, BitVec.add_assoc]; congr 1
  have hs11_mem : s11.mem = s10.mem := hs11_mem_eq
  have hs11_load : bytesLoaded (presetBytes a.preset) e.base s11.mem := by rw [hs11_mem]; exact hs10_load
  have hf73 : e.fetch s11 = some i20 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 73 i20
      hs11_load hs11_rip rfl (by simp [i20, hsz])
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs11_reg .rsp (by decide), hs10]; exact hs9_rsp
  have hret_addr_eq : s11.mem.readSize .q (s11.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs11_mem, hs10, hs9_mem, hs11_rsp]
    apply readSize_eq_of_agree
    intro j hj
    have hdisj_stk : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        stack_slot_of_add hbound hadm.stackFits hj
      exact (hadm.stackApart _ hstk).2.2
    exact writeSize_q_unchanged e.cpu.mem a.out _ hout_fit _ hdisj_stk
  have hret_can : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
    rw [hret_addr_eq]; exact hadm.returnCanonical
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i20 s11 := ⟨_, rfl⟩
  have hs12 : s12 = { s11.setReg .q .rsp (s11.regs.get .rsp + 8) with
      rip := s11.mem.readSize .q (s11.regs.get .rsp) } := by
    rw [hs12_raw]; dsimp only [i20]
    exact step_ret_taken (by simp [Live, hs11_live]) (by simpa [Cpu.readMem] using hret_can)
  have hobs_tail : observe s9 [i18, i19, i20] = [(s9, i18), (s10, i19), (s11, i20)] := by
    simp only [observe, ← hs10_raw, ← hs11_raw]
  have hr19 : Run e.fetch s11 [(s11.rip, i20)] s12 := hs12_raw ▸ .step hs11_live hf73 (.nil _)
  have hr18 : Run e.fetch s10 [(s10.rip, i19), (s11.rip, i20)] s12 := .step hs10_live hf71 (hs11_raw ▸ hr19)
  have htail_run : Run e.fetch s9 [(s9.rip, i18), (s10.rip, i19), (s11.rip, i20)] s12 :=
    .step hs9_live hf68 (hs10_raw ▸ hr18)
  refine ⟨s10, s11, s12, hs10_raw, hs11_raw, hs12_raw, htail_run, hobs_tail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobs_tail]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i18, i19, i20, ha18, hs11_rsp]
    rfl
  · rw [hs12]; exact hs11_live
  · intro p; rw [hs12]; dsimp only [Cpu.setReg]; rw [hs11_mem, hs10, hs9_mem]
  · rw [hs12, hret_addr_eq]
  · rw [hs12]; dsimp only [Cpu.setReg]; rw [hs11_df_raw, hs10, hs9_df]
  · rw [hs12]; dsimp only [Cpu.setReg]; rw [regs_set_ne _ _ _ (by decide), hs11_rax_raw]
  · rw [hs12]; simp only [Cpu.setReg, Value.writeView_q, regs_set_same, hs11_rsp]; simp
  · intro g hg
    have hne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs12]; dsimp only [Cpu.setReg]; rw [regs_set_ne _ _ _ hne_rsp.symm, hs11_reg g hne_rax, hs10]
    exact hs9_cs g hg
  · intro z hz
    rw [hobs_tail] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hs9_rsp
    · rw [hs10]; exact hs9_rsp
    · exact hs11_rsp

private theorem eval_pkg (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (s12 : Cpu) (trace : List (Val × Instr))
    (hrun : Run e.fetch e.cpu trace s12)
    (hcl : closes 0 trace = true)
    (hmap : trace.map Prod.snd = fullInstrs m a)
    (hacc : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp))
    (hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false)
    (hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (_hs12_live : s12.ms = none)
    (hs12_mem : ∀ p, s12.mem.read p =
      (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a))).read p)
    (hs12_rip : s12.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hs12_df : s12.flags.df = false)
    (hs12_rax : s12.regs.get .rax = 0#64)
    (hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp + 8#64)
    (hs12_cs : ∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g) :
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
  have hent_orig := hent
  rcases hent with ⟨_, hstate_fit, _, _, hpart_fit, _, hind_fit, hbounds, _, hnoOv, _, hout_fit, _⟩
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hproj_reads : (project e s12 trace).reads =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_writes : (project e s12 trace).writes =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_calls : (project e s12 trace).calls = [] := by
    simp only [project, hmap]
    exact calls_eq_nil_of_no_call e _ hnocall
  have hproj_steps : (project e s12 trace).steps = (fullInstrs m a).length := by
    simp [project, ← hmap]
  have hst : (project e s12 trace).status = Status.OK := by
    simp only [project, Status.OK, hs12_rax]; rfl
  have hguar_result : spec.result m a (project e s12 trace).status (project e s12 trace).after := by
    have hexp_lt : expectedTotalBalance m a < 2 ^ 64 := expectedTotalBalance_lt m a hnoOv
    refine ⟨hst, UInt64.ofNat (expectedTotalBalance m a),
      getTotalBalance_stateAt_eq m a hent_orig, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [UInt64.toNat_ofNat_of_lt' hexp_lt]; exact hexp_lt
    · change u64At (fun p => s12.mem.read p) a.out = (UInt64.ofNat (expectedTotalBalance m a)).toNat
      have heq_mem : (fun p => s12.mem.read p) =
          (fun p => (e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 (expectedTotalBalance m a))).read p) :=
        funext hs12_mem
      rw [heq_mem, UInt64.toNat_ofNat_of_lt' hexp_lt]
      change readLE (e.cpu.mem.writeN (addr a.out)
        (BitVec.ofNat 64 (expectedTotalBalance m a)) 8).read a.out 8 = expectedTotalBalance m a
      rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (expectedTotalBalance m a)) hout_fit,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt]
  have hguar_writes : ∀ p ∈ (project e s12 trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_writes] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, _⟩
    rcases hacc_mem with ⟨hacc_in, hacc_w⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((h | h | h) | hlp) | (h | h))
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · have hw := loopAccesses_writes_empty m a (indicesCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hout_fit hj)
    · rw [h] at hacc_w; simp at hacc_w
  have hguar_reads : ∀ p ∈ (project e s12 trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_reads] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, hnot_st, _⟩
    rcases hacc_mem with ⟨hacc_in, hacc_r⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((h | h | h) | hlp) | (h | h))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validators_count_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validators_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (Or.inr (within_indices_field m a hind_fit (index_list_count_fits m a) j hj)))
    · exact Or.inl (loopAccesses_reads_subset m a (indicesCount m a) 0 acc (by omega)
        hpart_fit hind_fit hbounds hlp p hp_acc)
    · rw [h] at hacc_r; simp at hacc_r
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      (project e s12 trace).after p = m p := by
    intro p hnw _ _
    change s12.mem.read p = m p
    rw [hs12_mem, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0 p]
  have hguar_stack : (project e s12 trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hconst : ∀ y ∈ observe e.cpu (fullInstrs m a),
        (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
      intro y hy
      rw [hobs_rsp y hy]
      have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    have hne_nil : observe e.cpu (fullInstrs m a) ≠ [] := by
      simp only [fullInstrs]
      by_cases h : effectiveBalanceIncrement < sumBalances m a <;> simp [h, observe]
    have hsu := stackUse_eq_of_const e (observe e.cpu (fullInstrs m a)) 8 hconst hne_nil
    simp only [project, hmap, hsu]
    simp [spec, GetTotalBalance.spec]
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e s12 trace) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hne => absurd hst hne
      calls := by rw [hproj_calls]; simp
      stack := hguar_stack
      steps := by rw [hproj_steps]; exact fullInstrs_length_le m a
      effects := by simp [project, spec, GetTotalBalance.spec] }
  have hret : Returned e s12 := ⟨hs12_rip, hs12_rsp, hs12_cs, hs12_df⟩
  exact ⟨s12, trace, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩

private theorem eval_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hstate_fit : Fits a.state (beaconStateMinBytes a.preset))
    (hind_fit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hentry0 : e.entryOffset = 0) :
    ∃ s1 s2 s3 s4 s5 s6,
      s1 = X86.step (i0 a.preset) e.cpu ∧
      s2 = X86.step (i1 a.preset) s1 ∧
      s3 = X86.step i2 s2 ∧
      s4 = X86.step i3 s3 ∧
      s5 = X86.step i4 s4 ∧
      s6 = X86.step i5 s5 ∧
      Run e.fetch e.cpu ((observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]).map fun x => (x.1.rip, x.2)) s6 ∧
      observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5] =
        [(e.cpu, i0 a.preset), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5)] ∧
      ([i0 a.preset, i1 a.preset, i2, i3, i4, i5] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s6 ∧
      accessList (observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]) =
        [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
         ⟨false, addr (a.indices + indexListCountOffset), 8⟩] ∧
      s6.ms = none ∧ s6.rip = e.base + 27#64 ∧ s6.mem = e.cpu.mem ∧ s6.flags.df = false ∧
      s6.regs.get .r8 = addr (a.state + validatorsPartOffset m a) ∧
      s6.regs.get .rcx = BitVec.ofNat 64 (indicesCount m a) ∧
      s6.regs.get .rsi = addr (indexAddr a 0) ∧
      s6.regs.get .rax = BitVec.ofNat 64 0 ∧
      s6.regs.get .rdx = addr a.out ∧
      s6.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g) ∧
      s1.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s5.regs.get .rsp = e.cpu.regs.get .rsp := by
  have hsz := presetBytes_size a.preset
  have hlive0 : e.cpu.ms = none := by simpa [Live] using hadm.live
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, hentry0]
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have h0 := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h0
  have hrsi0 : e.cpu.regs.get .rsi = addr a.indices := by
    have h1 := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h1
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    have h2 := hadm.argValues 2 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h2
  -- i0: mov BeaconState_validators+8(%rdi), %r9 at 0x00 (0)
  have hf0 : e.fetch e.cpu = some (i0 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 (i0 a.preset)
      hload0 hrip0 rfl (by simp [i0, hsz])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i0 a.preset) e.cpu := ⟨_, rfl⟩
  have ha0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      e.cpu (e.cpu.rip + 7#64) = addr (a.state + validatorsCountOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hrdi0, ← BitVec.ofNat_add]
  have hv0 : e.cpu.mem.readSize .q (addr (a.state + validatorsCountOffset a.preset)) =
      BitVec.ofNat 64 (validatorsCount m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_validators_count a hstate_fit)
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .r9 (BitVec.ofNat 64 (validatorsCount m a)),
      rip := e.base + 7#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q e.cpu .r9 _ 7 hlive0 rfl, ha0, hv0, hrip0, BitVec.add_assoc]; congr 1
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 7#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: mov BeaconState_validators(%rdi), %r8 at 0x07 (7)
  have hf7 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 7 (i1 a.preset)
      hs1_load hs1_rip rfl (by simp [i1, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hs1_rdi : s1.regs.get .rdi = addr a.state := by
    rw [hs1]; exact (regs_set_ne _ _ _ (by decide) _).trans hrdi0
  have ha1 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsOffset a.preset) }
      s1 (s1.rip + 7#64) = addr (a.state + validatorsOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs1_rdi, ← BitVec.ofNat_add]
  have hv1 : s1.mem.readSize .q (addr (a.state + validatorsOffset a.preset)) =
      BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs1_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_validators_off a hstate_fit)
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .r8 (BitVec.ofNat 64 (validatorsPartOffset m a)),
      rip := e.base + 14#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_mov_reg_mem_q s1 .r8 _ 7 hs1_live rfl, ha1, hv1, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 14#64 := by rw [hs2]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  -- i2: add %rdi, %r8 at 0x0e (14)
  have hf14 : e.fetch s2 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 14 i2
      hs2_load hs2_rip rfl (by simp [i2, hsz])
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3_step := step_add_reg_reg_q s2 .r8 .rdi 3 hs2_live
  have hs3_r' : X86.step i2 s2 = s3 := hs3_raw.symm
  dsimp only [i2] at hs3_r'; dsimp only at hs3_step; rw [hs3_r'] at hs3_step
  obtain ⟨hs3_live, hs3_mem_eq, hs3_rip_raw, hs3_df_raw, hs3_r8_raw, hs3_reg⟩ := hs3_step
  have hs3_mem : s3.mem = e.cpu.mem := hs3_mem_eq.trans hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  have hs3_rip : s3.rip = e.base + 17#64 := by
    rw [hs3_rip_raw, hs2_rip, BitVec.add_assoc]; congr 1
  -- i3: mov 0x10(%rsi), %rcx at 0x11 (17)
  have hf17 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 17 i3
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs3_rsi : s3.regs.get .rsi = addr a.indices := by
    rw [hs3_reg .rsi (by decide), hs2, regs_set_ne _ _ _ (by decide),
      hs1, regs_set_ne _ _ _ (by decide)]
    exact hrsi0
  have ha3 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 indexListCountOffset }
      s3 (s3.rip + 4#64) = addr (a.indices + indexListCountOffset) := by
    simp [Ea.addr, Ea.offset, hs3_rsi, ← BitVec.ofNat_add]
  have hfit_ic : Fits (a.indices + indexListCountOffset) 8 := by
    unfold Fits at hind_fit ⊢; unfold indexListCountOffset indexListFixedOffset at *; omega
  have hv3 : s3.mem.readSize .q (addr (a.indices + indexListCountOffset)) =
      BitVec.ofNat 64 (indicesCount m a) := by
    rw [hs3_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_ic
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rcx (BitVec.ofNat 64 (indicesCount m a)),
      rip := e.base + 21#64 } := by
    rw [hs4_raw]; dsimp only [i3]
    rw [step_mov_reg_mem_q s3 .rcx _ 4 hs3_live rfl, ha3, hv3, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
  have hs4_rip : s4.rip = e.base + 21#64 := by rw [hs4]
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
  -- i4: lea 0x18(%rsi), %rsi at 0x15 (21)
  have hf21 : e.fetch s4 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 21 i4
      hs4_load hs4_rip rfl (by simp [i4, hsz])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs4_rsi : s4.regs.get .rsi = addr a.indices := by
    rw [hs4, regs_set_ne _ _ _ (by decide)]; exact hs3_rsi
  have hs5 : s5 = { s4 with
      regs := s4.regs.set .rsi (addr (indexAddr a 0)),
      rip := e.base + 25#64 } := by
    rw [hs5_raw]; dsimp only [i4]
    rw [step_lea_q s4 .rsi _ 4 hs4_live rfl, hs4_rip, BitVec.add_assoc]
    have h25 : (21#64 : Val) + 4#64 = 25#64 := rfl
    have hoff4 : Ea.offset { base := some .rsi, disp := BitVec.ofNat 64 indexListFixedOffset }
        s4 (e.base + 25#64) = addr (indexAddr a 0) := by
      simp [Ea.offset, hs4_rsi, indexAddr, addr, ← BitVec.ofNat_add]
    rw [h25, hoff4]
  have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
  have hs5_rip : s5.rip = e.base + 25#64 := by rw [hs5]
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5]; exact hs4_mem
  have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
  -- i5: xor %eax, %eax at 0x19 (25)
  have hf25 : e.fetch s5 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 25 i5
      hs5_load hs5_rip rfl (by simp [i5, hsz])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hs6_step := step_xor_d_self s5 .rax 2 hs5_live
  have hs6_r' : X86.step i5 s5 = s6 := hs6_raw.symm
  dsimp only [i5] at hs6_r'; dsimp only at hs6_step; rw [hs6_r'] at hs6_step
  obtain ⟨hs6_live, hs6_mem_eq, hs6_rip_raw, hs6_df_raw, hs6_rax_raw, hs6_reg⟩ := hs6_step
  have hs6_mem : s6.mem = e.cpu.mem := hs6_mem_eq.trans hs5_mem
  have hs6_rip : s6.rip = e.base + 27#64 := by rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
  have hs6_df : s6.flags.df = false := by
    rw [hs6_df_raw, hs5, hs4, hs3_df_raw, hs2, hs1]; exact hdf0
  have hs6_r8 : s6.regs.get .r8 = addr (a.state + validatorsPartOffset m a) := by
    have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
      rw [hs2, regs_set_same]
    have hs2_rdi : s2.regs.get .rdi = addr a.state := by
      rw [hs2, regs_set_ne _ _ _ (by decide)]; exact hs1_rdi
    rw [hs6_reg .r8 (by decide), hs5, regs_set_ne _ _ _ (by decide),
      hs4, regs_set_ne _ _ _ (by decide), hs3_r8_raw, hs2_r8, hs2_rdi]
    unfold addr
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (indicesCount m a) := by
    rw [hs6_reg .rcx (by decide), hs5, regs_set_ne _ _ _ (by decide), hs4, regs_set_same]
  have hs6_rsi : s6.regs.get .rsi = addr (indexAddr a 0) := by
    rw [hs6_reg .rsi (by decide), hs5, regs_set_same]
  have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 0 := hs6_rax_raw
  have hs6_rdx : s6.regs.get .rdx = addr a.out := by
    rw [hs6_reg .rdx (by decide), hs5, regs_set_ne _ _ _ (by decide),
      hs4, regs_set_ne _ _ _ (by decide), hs3_reg .rdx (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    exact hrdx0
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6_reg .rsp (by decide), hs5, regs_set_ne _ _ _ (by decide),
      hs4, regs_set_ne _ _ _ (by decide), hs3_reg .rsp (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
  have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : ∀ r ∈ [GPR.rax, .rcx, .rsi, .r8, .r9], g ≠ r := by
      intro r hr
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6_reg g (hne .rax (by simp)), hs5, regs_set_ne _ _ _ (hne .rsi (by simp)).symm,
      hs4, regs_set_ne _ _ _ (hne .rcx (by simp)).symm,
      hs3_reg g (hne .r8 (by simp)), hs2, regs_set_ne _ _ _ (hne .r8 (by simp)).symm,
      hs1, regs_set_ne _ _ _ (hne .r9 (by simp)).symm]
  have h1r : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1, regs_set_ne _ _ _ (by decide)]
  have h2r : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2, regs_set_ne _ _ _ (by decide)]; exact h1r
  have h3r : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_reg .rsp (by decide)]; exact h2r
  have h4r : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4, regs_set_ne _ _ _ (by decide)]; exact h3r
  have h5r : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5, regs_set_ne _ _ _ (by decide)]; exact h4r
  have hpre_fold : ([i0 a.preset, i1 a.preset, i2, i3, i4, i5] : List Instr).foldl
      (fun st i => X86.step i st) e.cpu = s6 := by
    rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
      List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
      List.foldl_nil]
  have hpre_obs : observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5] =
      [(e.cpu, i0 a.preset), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5)] := by
    simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hpr5 : Run e.fetch s5 [(s5.rip, i5)] s6 := hs6_raw ▸ .step hs5_live hf25 (.nil _)
  have hpr4 : Run e.fetch s4 [(s4.rip, i4), (s5.rip, i5)] s6 := .step hs4_live hf21 (hs5_raw ▸ hpr5)
  have hpr3 : Run e.fetch s3 [(s3.rip, i3), (s4.rip, i4), (s5.rip, i5)] s6 := .step hs3_live hf17 (hs4_raw ▸ hpr4)
  have hpr2 : Run e.fetch s2 [(s2.rip, i2), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5)] s6 := .step hs2_live hf14 (hs3_raw ▸ hpr3)
  have hpr1 : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5)] s6 :=
    .step hs1_live hf7 (hs2_raw ▸ hpr2)
  have hpre_run : Run e.fetch e.cpu
      ((observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]).map fun x => (x.1.rip, x.2)) s6 := by
    rw [hpre_obs]
    exact .step hlive0 hf0 (hs1_raw ▸ hpr1)
  have hpre_acc : accessList (observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]) =
      [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
       ⟨false, addr (a.indices + indexListCountOffset), 8⟩] := by
    rw [hpre_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i0, i1, i2, i3, i4, i5, ha0, ha1, ha3]
    rfl
  exact ⟨s1, s2, s3, s4, s5, s6, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hs5_raw, hs6_raw,
    hpre_run, hpre_obs, hpre_fold, hpre_acc,
    hs6_live, hs6_rip, hs6_mem, hs6_df, hs6_r8, hs6_rcx, hs6_rsi, hs6_rax, hs6_rdx, hs6_rsp, hs6_cs,
    h1r, h2r, h3r, h4r, h5r⟩

private theorem eval_epil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hts74 : e.textSize = 74)
    (hnoOv : sumBalances m a < 2 ^ 64)
    (hout_fit : Fits a.out 8)
    (s1 s2 s3 s4 s5 s6 sf : Cpu)
    (hpre_obs : observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5] =
      [(e.cpu, i0 a.preset), (s1, i1 a.preset), (s2, i2), (s3, i3), (s4, i4), (s5, i5)])
    (hpre_fold : ([i0 a.preset, i1 a.preset, i2, i3, i4, i5] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s6)
    (hpre_run : Run e.fetch e.cpu ((observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]).map fun x => (x.1.rip, x.2)) s6)
    (hpre_acc : accessList (observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]) =
      [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
       ⟨false, addr (a.indices + indexListCountOffset), 8⟩])
    (h1r : s1.regs.get .rsp = e.cpu.regs.get .rsp)
    (h2r : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (h3r : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (h4r : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (h5r : s5.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_eq : sf = (loopInstrs (indicesCount m a)).foldl (fun st i => X86.step i st) s6)
    (hloop_run : Run e.fetch s6 ((observe s6 (loopInstrs (indicesCount m a))).map fun x => (x.1.rip, x.2)) sf)
    (hsf_live : sf.ms = none)
    (hsf_rip : sf.rip = e.base + 53#64)
    (hsf_mem : sf.mem = e.cpu.mem)
    (hsf_df : sf.flags.df = false)
    (hsf_rax : sf.regs.get .rax = BitVec.ofNat 64 (sumBalances m a))
    (hsf_rdx : sf.regs.get .rdx = addr a.out)
    (hsf_rsp : sf.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_cs : ∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g)
    (hloop_obs_rsp : ∀ y ∈ observe s6 (loopInstrs (indicesCount m a)), y.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_acc : accessList (observe s6 (loopInstrs (indicesCount m a))) = loopAccesses m a 0 (indicesCount m a)) :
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
  have hsz := presetBytes_size a.preset
  have hsf_load : bytesLoaded (presetBytes a.preset) e.base sf.mem := by rw [hsf_mem]; exact hload0
  have hf53 : e.fetch sf = some i14 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf 53 i14
      hsf_load hsf_rip rfl (by simp [i14, hsz])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i14 sf := ⟨_, rfl⟩
  have hs7 : s7 = { sf with
      regs := sf.regs.set .r9 (BitVec.ofNat 64 effectiveBalanceIncrement),
      rip := e.base + 60#64 } := by
    rw [hs7_raw]; dsimp only [i14]
    rw [step_mov_reg_imm_q sf .r9 (BitVec.ofNat 64 effectiveBalanceIncrement) 7 hsf_live,
      hsf_rip, BitVec.add_assoc]; congr 1
  have hs7_live : s7.ms = none := by rw [hs7]; exact hsf_live
  have hs7_rip : s7.rip = e.base + 60#64 := by rw [hs7]
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hsf_mem
  have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
  have hf60 : e.fetch s7 = some i15 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 60 i15
      hs7_load hs7_rip rfl (by simp [i15, hsz])
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i15 s7 := ⟨_, rfl⟩
  have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rax
  have hs7_r9 : s7.regs.get .r9 = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs7, regs_set_same]
  have hs8 : s8 = { s7 with
      flags := Flags.sub .q (BitVec.ofNat 64 (sumBalances m a))
        (BitVec.ofNat 64 effectiveBalanceIncrement) s7.flags,
      rip := e.base + 63#64 } := by
    rw [hs8_raw]; dsimp only [i15]
    rw [step_cmp_reg_reg .q .rax .r9 (by simp [Live, hs7_live])]
    have h63 : s7.rip + BitVec.ofNat 64 3 = e.base + 63#64 := by
      rw [hs7_rip, BitVec.add_assoc]; congr 1
    simp only [getReg_q, hs7_rax, hs7_r9, h63]
  have hs8_live : s8.ms = none := by rw [hs8]; exact hs7_live
  have hs8_rip : s8.rip = e.base + 63#64 := by rw [hs8]
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8]; exact hs7_mem
  have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
  have hf63 : e.fetch s8 = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 63 i16
      hs8_load hs8_rip rfl (by simp [i16, hsz])
  have hebi_lt : effectiveBalanceIncrement < 2 ^ 64 := by unfold effectiveBalanceIncrement; decide
  have hcc16 : Cc.eval .a s8.flags = decide (effectiveBalanceIncrement < sumBalances m a) := by
    rw [hs8]; dsimp only
    rw [cc_a_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hebi_lt, Nat.mod_eq_of_lt hnoOv]
  have hdisj_out : ∀ p, Within a.out 8 p → ¬(p - e.base).toNat < (presetBytes a.preset).size := by
    intro p hp hc
    apply hadm.dataApart p hp
    change (p - e.base).toNat < e.textSize
    rw [hts74]; simpa [hsz] using hc
  have hpre_nc : ∀ x ∈ [i0 a.preset, i1 a.preset, i2, i3, i4, i5],
      isReturn x = false ∧ isCall x = false := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isReturn, isCall, i0, i1, i2, i3, i4, i5]
  let preTrace := (observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5]).map fun x => (x.1.rip, x.2)
  let loopTrace := (observe s6 (loopInstrs (indicesCount m a))).map fun x => (x.1.rip, x.2)
  by_cases hgt : effectiveBalanceIncrement < sumBalances m a
  · have hcc16_true : Cc.eval .a s8.flags = true := by rw [hcc16, decide_eq_true hgt]
    have hcan68 : canonical (s8.rip + 2#64 + 3#64) = true := by
      rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 68 (by rw [hsz]; decide)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i16 s8 := ⟨_, rfl⟩
    have hs9 : s9 = { s8 with rip := e.base + 68#64 } := by
      rw [hs9_raw]; dsimp only [i16]
      rw [step_jcc .a 3#64 (by simp [Live, hs8_live]) (fun _ => hcan68), hcc16_true]
      have h68 : s8.rip + BitVec.ofNat 64 2 + 3#64 = e.base + 68#64 := by
        rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h68]
    have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
    have hs9_rip : s9.rip = e.base + 68#64 := by rw [hs9]
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
    have hs9_df : s9.flags.df = false := by rw [hs9, hs8, hs7]; exact hsf_df
    have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (expectedTotalBalance m a) := by
      have hexp : expectedTotalBalance m a = sumBalances m a := by
        unfold expectedTotalBalance; exact Nat.max_eq_right (Nat.le_of_lt hgt)
      rw [hexp, hs9, hs8]; exact hs7_rax
    have hs9_rdx : s9.regs.get .rdx = addr a.out := by
      rw [hs9, hs8, hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rdx
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs9, hs8, hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rsp
    have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne_r9 : g ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs9, hs8, hs7, regs_set_ne _ _ _ hne_r9.symm]; exact hsf_cs g hg
    obtain ⟨s10, s11, s12, hs10_raw, hs11_raw, _, htail_run, htail_obs, htail_acc,
      hs12_live, hs12_mem, hs12_rip, hs12_df, hs12_rax, hs12_rsp, hs12_cs, htail_obs_rsp⟩ :=
      eval_tail e m a hfetch hload0 hout_fit hbound hadm hdisj_out s9
        hs9_live hs9_rip hs9_mem hs9_df hs9_rax hs9_rdx hs9_rsp hs9_cs
    have hepil1_run : Run e.fetch sf [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16)] s9 :=
      .step hsf_live hf53 (hs7_raw ▸ .step hs7_live hf60 (hs8_raw ▸ .step hs8_live hf63 (hs9_raw ▸ .nil _)))
    let tailTrace := (observe sf [i14, i15, i16, i18, i19, i20]).map fun x => (x.1.rip, x.2)
    have htail_obs_full : observe sf [i14, i15, i16, i18, i19, i20] =
        [(sf, i14), (s7, i15), (s8, i16)] ++ observe s9 [i18, i19, i20] := by
      simp only [observe, ← hs7_raw, ← hs8_raw, ← hs9_raw]; rfl
    have htail_trace_run : Run e.fetch sf tailTrace s12 := by
      simpa [tailTrace, htail_obs_full, htail_obs] using Run.append hepil1_run htail_run
    have hrun_full : Run e.fetch e.cpu (preTrace ++ loopTrace ++ tailTrace) s12 :=
      Run.append (Run.append hpre_run hloop_run) htail_trace_run
    have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++
        [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16), (s9.rip, i18), (s10.rip, i19)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)
      · have h := hpre_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · have h := loopInstrs_no_call_ret (indicesCount m a) x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · exact ⟨by simp [isCall, i14], by simp [isReturn, i14]⟩
      · exact ⟨by simp [isCall, i15], by simp [isReturn, i15]⟩
      · exact ⟨by simp [isCall, i16], by simp [isReturn, i16]⟩
      · exact ⟨by simp [isCall, i18], by simp [isReturn, i18]⟩
      · exact ⟨by simp [isCall, i19], by simp [isReturn, i19]⟩
    have htail_trace_eq : tailTrace =
        [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16), (s9.rip, i18), (s10.rip, i19)] ++
        [(s11.rip, i20)] := by
      simp [tailTrace, htail_obs_full, htail_obs]
    have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
      rw [htail_trace_eq, ← List.append_assoc]
      exact closes_append_ret hnc_pre (by simp [isReturn, i20])
    have hobs_full : observe e.cpu (fullInstrs m a) =
        observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5] ++
        observe s6 (loopInstrs (indicesCount m a)) ++
        observe sf [i14, i15, i16, i18, i19, i20] := by
      have hfi : fullInstrs m a = [i0 a.preset, i1 a.preset, i2, i3, i4, i5] ++
          loopInstrs (indicesCount m a) ++ [i14, i15, i16, i18, i19, i20] := by
        simp [fullInstrs, hgt]
      rw [hfi, observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, ← hsf_eq]
    have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
      simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
      rw [observe_map_snd, observe_map_snd, observe_map_snd]
      simp [fullInstrs, hgt]
    have hacc_tail : accessList (observe sf [i14, i15, i16, i18, i19, i20]) =
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      have h0 : accessList [(sf, i14), (s7, i15), (s8, i16)] = [] := rfl
      rw [htail_obs_full, accessList_append, h0, List.nil_append, htail_acc]
    have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
        fullAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full, accessList_append, accessList_append, hpre_acc, hsf_acc, hacc_tail]
      rfl
    have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
      intro y hy
      rw [hobs_full, List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact (hpre_nc y.snd (observe_mem_snd hy)).2
      · exact (loopInstrs_no_call_ret (indicesCount m a) y.snd (observe_mem_snd hy)).2
      · have hy' := observe_mem_snd hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
        rcases hy' with h | h | h | h | h | h <;>
          simp [h, isCall, i14, i15, i16, i18, i19, i20]
    have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [hobs_full, List.mem_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · rw [hpre_obs] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact h1r
        · exact h2r
        · exact h3r
        · exact h4r
        · exact h5r
      · exact hloop_obs_rsp z hz
      · rw [htail_obs_full, List.mem_append] at hz
        rcases hz with hz | hz
        · have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rsp
          have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs8]; exact hs7_rsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsf_rsp
          · exact hs7_rsp
          · exact hs8_rsp
        · exact htail_obs_rsp z hz
    exact eval_pkg e m a hent hadm hbound s12 (preTrace ++ loopTrace ++ tailTrace)
      hrun_full hcloses hmap_full hacc_full hnocall hobs_rsp hs12_live hs12_mem hs12_rip
      hs12_df hs12_rax hs12_rsp hs12_cs
  · have hcc16_false : Cc.eval .a s8.flags = false := by
      rw [hcc16, decide_eq_false hgt]
    obtain ⟨s9a, hs9a_raw⟩ : ∃ s9a, s9a = X86.step i16 s8 := ⟨_, rfl⟩
    have hs9a : s9a = { s8 with rip := e.base + 65#64 } := by
      rw [hs9a_raw]; dsimp only [i16]
      rw [step_jcc .a 3#64 (by simp [Live, hs8_live]) (fun hc => by rw [hcc16_false] at hc; cases hc),
        hcc16_false]
      have h65 : s8.rip + BitVec.ofNat 64 2 = e.base + 65#64 := by
        rw [hs8_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ite_false, h65]
    have hs9a_live : s9a.ms = none := by rw [hs9a]; exact hs8_live
    have hs9a_rip : s9a.rip = e.base + 65#64 := by rw [hs9a]
    have hs9a_mem : s9a.mem = e.cpu.mem := by rw [hs9a]; exact hs8_mem
    have hs9a_load : bytesLoaded (presetBytes a.preset) e.base s9a.mem := by
      rw [hs9a_mem]; exact hload0
    have hf65 : e.fetch s9a = some i17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9a 65 i17
        hs9a_load hs9a_rip rfl (by simp [i17, hsz])
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i17 s9a := ⟨_, rfl⟩
    have hs9 : s9 = { s9a with
        regs := s9a.regs.set .rax (BitVec.ofNat 64 effectiveBalanceIncrement),
        rip := e.base + 68#64 } := by
      have hs9a_r9 : s9a.regs.get .r9 = BitVec.ofNat 64 effectiveBalanceIncrement := by
        rw [hs9a, hs8]; exact hs7_r9
      rw [hs9_raw]; dsimp only [i17]
      rw [step_mov_reg_reg_q s9a .rax .r9 3 hs9a_live, hs9a_r9, hs9a_rip, BitVec.add_assoc]; congr 1
    have hs9_live : s9.ms = none := by rw [hs9]; exact hs9a_live
    have hs9_rip : s9.rip = e.base + 68#64 := by rw [hs9]
    have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs9a_mem
    have hs9_df : s9.flags.df = false := by rw [hs9, hs9a, hs8, hs7]; exact hsf_df
    have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (expectedTotalBalance m a) := by
      have hexp : expectedTotalBalance m a = effectiveBalanceIncrement := by
        unfold expectedTotalBalance; exact Nat.max_eq_left (Nat.not_lt.mp hgt)
      rw [hexp, hs9, regs_set_same]
    have hs9_rdx : s9.regs.get .rdx = addr a.out := by
      rw [hs9, regs_set_ne _ _ _ (by decide), hs9a, hs8, hs7, regs_set_ne _ _ _ (by decide)]
      exact hsf_rdx
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs9, regs_set_ne _ _ _ (by decide), hs9a, hs8, hs7, regs_set_ne _ _ _ (by decide)]
      exact hsf_rsp
    have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_r9 : g ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs9, regs_set_ne _ _ _ hne_rax.symm, hs9a, hs8, hs7, regs_set_ne _ _ _ hne_r9.symm]
      exact hsf_cs g hg
    obtain ⟨s10, s11, s12, hs10_raw, hs11_raw, _, htail_run, htail_obs, htail_acc,
      hs12_live, hs12_mem, hs12_rip, hs12_df, hs12_rax, hs12_rsp, hs12_cs, htail_obs_rsp⟩ :=
      eval_tail e m a hfetch hload0 hout_fit hbound hadm hdisj_out s9
        hs9_live hs9_rip hs9_mem hs9_df hs9_rax hs9_rdx hs9_rsp hs9_cs
    have hepil1_run : Run e.fetch sf [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16), (s9a.rip, i17)] s9 :=
      .step hsf_live hf53 (hs7_raw ▸ .step hs7_live hf60
        (hs8_raw ▸ .step hs8_live hf63 (hs9a_raw ▸ .step hs9a_live hf65 (hs9_raw ▸ .nil _))))
    let tailTrace := (observe sf [i14, i15, i16, i17, i18, i19, i20]).map fun x => (x.1.rip, x.2)
    have htail_obs_full : observe sf [i14, i15, i16, i17, i18, i19, i20] =
        [(sf, i14), (s7, i15), (s8, i16), (s9a, i17)] ++ observe s9 [i18, i19, i20] := by
      simp only [observe, ← hs7_raw, ← hs8_raw, ← hs9a_raw, ← hs9_raw]; rfl
    have htail_trace_run : Run e.fetch sf tailTrace s12 := by
      simpa [tailTrace, htail_obs_full, htail_obs] using Run.append hepil1_run htail_run
    have hrun_full : Run e.fetch e.cpu (preTrace ++ loopTrace ++ tailTrace) s12 :=
      Run.append (Run.append hpre_run hloop_run) htail_trace_run
    have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++
        [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16), (s9a.rip, i17), (s9.rip, i18), (s10.rip, i19)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
      · have h := hpre_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · have h := loopInstrs_no_call_ret (indicesCount m a) x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · exact ⟨by simp [isCall, i14], by simp [isReturn, i14]⟩
      · exact ⟨by simp [isCall, i15], by simp [isReturn, i15]⟩
      · exact ⟨by simp [isCall, i16], by simp [isReturn, i16]⟩
      · exact ⟨by simp [isCall, i17], by simp [isReturn, i17]⟩
      · exact ⟨by simp [isCall, i18], by simp [isReturn, i18]⟩
      · exact ⟨by simp [isCall, i19], by simp [isReturn, i19]⟩
    have htail_trace_eq : tailTrace =
        [(sf.rip, i14), (s7.rip, i15), (s8.rip, i16), (s9a.rip, i17), (s9.rip, i18), (s10.rip, i19)] ++
        [(s11.rip, i20)] := by
      simp [tailTrace, htail_obs_full, htail_obs]
    have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
      rw [htail_trace_eq, ← List.append_assoc]
      exact closes_append_ret hnc_pre (by simp [isReturn, i20])
    have hobs_full : observe e.cpu (fullInstrs m a) =
        observe e.cpu [i0 a.preset, i1 a.preset, i2, i3, i4, i5] ++
        observe s6 (loopInstrs (indicesCount m a)) ++
        observe sf [i14, i15, i16, i17, i18, i19, i20] := by
      have hfi : fullInstrs m a = [i0 a.preset, i1 a.preset, i2, i3, i4, i5] ++
          loopInstrs (indicesCount m a) ++ [i14, i15, i16, i17, i18, i19, i20] := by
        simp [fullInstrs, hgt]
      rw [hfi, observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, ← hsf_eq]
    have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
      simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
      rw [observe_map_snd, observe_map_snd, observe_map_snd]
      simp [fullInstrs, hgt]
    have hacc_tail : accessList (observe sf [i14, i15, i16, i17, i18, i19, i20]) =
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      have h0 : accessList [(sf, i14), (s7, i15), (s8, i16), (s9a, i17)] = [] := rfl
      rw [htail_obs_full, accessList_append, h0, List.nil_append, htail_acc]
    have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
        fullAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full, accessList_append, accessList_append, hpre_acc, hsf_acc, hacc_tail]
      rfl
    have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
      intro y hy
      rw [hobs_full, List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact (hpre_nc y.snd (observe_mem_snd hy)).2
      · exact (loopInstrs_no_call_ret (indicesCount m a) y.snd (observe_mem_snd hy)).2
      · have hy' := observe_mem_snd hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
        rcases hy' with h | h | h | h | h | h | h <;>
          simp [h, isCall, i14, i15, i16, i17, i18, i19, i20]
    have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [hobs_full, List.mem_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · rw [hpre_obs] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact h1r
        · exact h2r
        · exact h3r
        · exact h4r
        · exact h5r
      · exact hloop_obs_rsp z hz
      · rw [htail_obs_full, List.mem_append] at hz
        rcases hz with hz | hz
        · have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rsp
          have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs8]; exact hs7_rsp
          have hs9a_rsp : s9a.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs9a]; exact hs8_rsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hsf_rsp
          · exact hs7_rsp
          · exact hs8_rsp
          · exact hs9a_rsp
        · exact htail_obs_rsp z hz
    exact eval_pkg e m a hent hadm hbound s12 (preTrace ++ loopTrace ++ tailTrace)
      hrun_full hcloses hmap_full hacc_full hnocall hobs_rsp hs12_live hs12_mem hs12_rip
      hs12_df hs12_rax hs12_rsp hs12_cs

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
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = (fullInstrs m a).length := by
  have hent_orig := hent
  rcases hent with ⟨_, hstate_fit, _, _, hpart_fit, _, hind_fit, hbounds, _, hnoOv, _, hout_fit, _⟩
  rcases hvm with ⟨v, hv, hvp, hts, hfetch, hload_eq, hentry0, _⟩
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv hvp
  rw [hvb] at hts hfetch hload_eq
  rw [hvp] at hfetch
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rwa [hload_eq] at hl
  have hts74 : e.textSize = 74 := hts.trans (presetBytes_size a.preset)
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  obtain ⟨s1, s2, s3, s4, s5, s6, _, _, _, _, _, _, hpre_run, hpre_obs, hpre_fold, hpre_acc,
    hs6_live, hs6_rip, hs6_mem, hs6_df, hs6_r8, hs6_rcx, hs6_rsi, hs6_rax, hs6_rdx, hs6_rsp, hs6_cs,
    h1r, h2r, h3r, h4r, h5r⟩ := eval_pre e m a hstate_fit hind_fit hadm hfetch hload0 hentry0
  have hloop := loop_eval e m a hfetch hload0 hmem0 hpart_fit hind_fit hbounds hnoOv
    (indicesCount m a) 0 0 s6 (Nat.zero_add _) (Nat.zero_add _) hs6_live hs6_rip hs6_mem hs6_df
    hs6_r8 hs6_rcx hs6_rsi hs6_rax hs6_rdx hs6_rsp hs6_cs
  rcases hloop with ⟨sf, hsf_eq, hloop_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax,
    hsf_rdx, hsf_rsp, hsf_cs, hloop_obs_rsp, hsf_acc⟩
  exact eval_epil e m a hent_orig hadm hbound hfetch hload0 hts74 hnoOv hout_fit
    s1 s2 s3 s4 s5 s6 sf hpre_obs hpre_fold hpre_run hpre_acc h1r h2r h3r h4r h5r
    hsf_eq hloop_run hsf_live hsf_rip hsf_mem hsf_df hsf_rax hsf_rdx hsf_rsp hsf_cs
    hloop_obs_rsp hsf_acc

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f₂', tr₂', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr2 hc2
  have hfit_st := hent1.2.1
  have hfit_part := hent1.2.2.2.2.1
  have hfit_ind := hent1.2.2.2.2.2.2.1
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (validators_offset_fits a.preset) j hj))
      (fun h => h)
  have hic_eq : indicesCount m₁ a = indicesCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inr (within_indices_field_add m₁ a hfit_ind (index_list_count_fits m₁ a) j hj)))
      (fun h => h)
  have hidx_eq : ∀ k < indicesCount m₁ a, indexAt m₁ a k = indexAt m₂ a k := by
    intro k hk
    apply u64At_eq_of_agree
    intro j hj
    have hoff : indexListFixedOffset + 8 * k + 8 ≤ indexListFixedOffset + 8 * indicesCount m₁ a := by omega
    have hw := within_indices_field_add m₁ a hfit_ind hoff j hj
    exact hnonsec _ (Or.inr (Or.inr (by simpa [indexAddr, Nat.add_assoc] using hw))) (fun h => h)
  have hveb_eq : ∀ k < indicesCount m₁ a,
      validatorEffectiveBalance m₁ a (indexAt m₁ a k) =
      validatorEffectiveBalance m₂ a (indexAt m₂ a k) := by
    intro k hk
    rw [← hidx_eq k hk]
    unfold validatorEffectiveBalance validatorEffectiveBalanceAt
    have hva_eq : validatorAddrAt a.preset m₂ a.state (indexAt m₁ a k) =
        validatorAddrAt a.preset m₁ a.state (indexAt m₁ a k) := by
      unfold validatorAddrAt
      have hpo' : validatorsPartOffsetAt a.preset m₂ a.state =
          validatorsPartOffsetAt a.preset m₁ a.state := hpo_eq.symm
      rw [hpo']
    rw [hva_eq]
    apply u64At_eq_of_agree
    intro j hj
    have hv := hent1.2.2.2.2.2.2.2.1 k hk
    exact hnonsec _ (Or.inr (Or.inl (within_validator_eff_add m₁ a hfit_part hv j hj))) (fun h => h)
  have hsum_rem_eq : ∀ rem idx, idx + rem ≤ indicesCount m₁ a →
      sumBalancesRem m₁ a idx rem 0 = sumBalancesRem m₂ a idx rem 0 := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro idx hle
      simp only [sumBalancesRem, Nat.zero_add]
      rw [sumBalancesRem_acc m₁, sumBalancesRem_acc m₂, hveb_eq idx (by omega),
        ih (idx + 1) (by omega)]
  have hsum_eq : sumBalances m₁ a = sumBalances m₂ a := by
    unfold sumBalances
    rw [← hic_eq]
    exact hsum_rem_eq (indicesCount m₁ a) 0 (by omega)
  have hloop_acc_eq : ∀ rem idx, idx + rem ≤ indicesCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro idx hle
      have hva : validatorAddr m₂ a (indexAt m₂ a idx) = validatorAddr m₁ a (indexAt m₁ a idx) := by
        unfold validatorAddr validatorAddrAt
        rw [← hidx_eq idx (by omega)]
        change a.state + validatorsPartOffset m₂ a + _ = a.state + validatorsPartOffset m₁ a + _
        rw [hpo_eq]
      simp only [loopAccesses, hva, ih (idx + 1) (by omega)]
  have hfull_eq : fullInstrs m₁ a = fullInstrs m₂ a := by
    simp only [fullInstrs, hic_eq, hsum_eq]
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  have hacc_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    simp only [fullAccesses, hic_eq, hrsp]
    rw [← hic_eq, hloop_acc_eq (indicesCount m₁ a) 0 (by omega)]
  have hpred_eq : ∀ p,
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hrsp, hbd]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hbase, hts]
    have hd1 : ∀ (q1 q2 : Prop) [Decidable q1] [Decidable q2], (q1 ↔ q2) → decide q1 = decide q2 := by
      intro q1 q2 _ _ hq
      by_cases h1 : q1
      · simp [h1, hq.mp h1]
      · simp [h1, mt hq.mpr h1]
    rw [hd1 _ _ hst, hd1 _ _ hcd]
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2,
    hacc_eq, hfull_eq]
  refine ⟨List.filter_congr fun p _ => hpred_eq p, List.filter_congr fun p _ => hpred_eq p,
    rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem : Mem := mem0.writeSize .q (addr (a.state + validatorsOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.indices)).set .rdx (addr a.out)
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
      entryOffset := 0
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8 }
  have hload0 : bytesLoaded bytes1 base mem0 :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hdisj_part_code : ∀ p, Within (a.state + validatorsOffset .minimal) 8 p →
      ¬(p - base).toNat < bytes1.size := by
    intro p hp hc
    unfold Within a validatorsOffset at hp
    have hp1 : 0x101128 ≤ p.toNat := hp.1
    have hp2 : p.toNat < 0x101130 := hp.2
    have hle : base.toNat ≤ p.toNat := by change 0x10000 ≤ p.toNat; omega
    rw [BitVec.toNat_sub_of_le hle] at hc
    have hsz : bytes1.size = 74 := by decide
    change p.toNat - 0x10000 < bytes1.size at hc
    omega
  have hload : bytesLoaded bytes1 base mem :=
    bytesLoaded_of_writeSize_q hload0 (by unfold Fits a validatorsOffset; decide) hdisj_part_code
  have hv : Variant.mk none .minimal (some .phase0) 1 ∈ variants := by
    simp [variants]
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpart_off : validatorsPartOffset m a = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt m mem
    change readLE (mem0.writeN (addr (a.state + validatorsOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) 8).read
      (a.state + validatorsOffset .minimal) 8 = beaconStateMinBytes .minimal
    rw [readLE_write8 mem0 _ _ (by unfold Fits a validatorsOffset; decide), BitVec.toNat_ofNat]
    decide
  have hmk_outside : ∀ p : Val, (∀ k : Fin bytes1.size, base + BitVec.ofNat 64 k.val ≠ p) →
      (mkCodeMem base bytes1).read p = 0#8 := by
    intro p hp
    unfold mkCodeMem Mem.read
    have hnone : ((List.finRange bytes1.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes1[i.val].toNat)).find? (fun x => x.1 == p) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_map, List.mem_finRange] at hx
      rcases hx with ⟨k, _, rfl⟩
      simp [hp k]
    rw [hnone]
    rfl
  have hpart_cnt : validatorsCount m a = 0 := by
    unfold validatorsCount validatorsCountAt
    change readLE m (a.state + validatorsCountOffset .minimal) 8 = 0
    have h0 : ∀ j < 8, m (addr (a.state + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      dsimp only [m, mem]
      have hnw : ¬Within (a.state + validatorsOffset .minimal) 8
          (addr (a.state + validatorsCountOffset .minimal + j)) := by
        unfold Within addr a validatorsCountOffset validatorsOffset
        have hlt : 0x100000 + 0x1130 + j < 2 ^ 64 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        change ¬(0x101128 ≤ 0x101130 + j ∧ 0x101130 + j < 0x101130)
        omega
      rw [writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ hnw]
      apply hmk_outside
      intro k heq
      have h1 := congrArg BitVec.toNat heq
      have hklt : k.val < 74 := by simpa [show bytes1.size = 74 by decide] using k.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base, addr, a, validatorsCountOffset, validatorsOffset] at h1
      omega
    have hz : ∀ w ≤ 8, ∀ off, (∀ j < w, m (addr (a.state + validatorsCountOffset .minimal + off + j)) = 0#8) →
        readLE m (a.state + validatorsCountOffset .minimal + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro hw off hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt m (a.state + validatorsCountOffset .minimal + off)).toNat = 0 := by
          simp [byteAt, hb0]
        have hrest := ih (by omega) (off + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
        have hrest' : readLE m (a.state + validatorsCountOffset .minimal + off + 1) w = 0 := by
          simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    exact hz 8 (Nat.le_refl 8) 0 (fun j hj => by simpa using h0 j hj)
  have hind_cnt : indicesCount m a = 0 := by
    unfold indicesCount
    change readLE m (a.indices + indexListCountOffset) 8 = 0
    have h0 : ∀ j < 8, m (addr (a.indices + indexListCountOffset + j)) = 0#8 := by
      intro j hj
      dsimp only [m, mem]
      have hnw : ¬Within (a.state + validatorsOffset .minimal) 8
          (addr (a.indices + indexListCountOffset + j)) := by
        unfold Within addr a indexListCountOffset validatorsOffset
        have hlt : 0x200000 + 16 + j < 2 ^ 64 := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        change ¬(0x101128 ≤ 0x200010 + j ∧ 0x200010 + j < 0x101130)
        omega
      rw [writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ hnw]
      apply hmk_outside
      intro k heq
      have h1 := congrArg BitVec.toNat heq
      have hklt : k.val < 74 := by simpa [show bytes1.size = 74 by decide] using k.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base, addr, a, indexListCountOffset] at h1
      omega
    have hz : ∀ w ≤ 8, ∀ off, (∀ j < w, m (addr (a.indices + indexListCountOffset + off + j)) = 0#8) →
        readLE m (a.indices + indexListCountOffset + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro hw off hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt m (a.indices + indexListCountOffset + off)).toNat = 0 := by
          simp [byteAt, hb0]
        have hrest := ih (by omega) (off + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
        have hrest' : readLE m (a.indices + indexListCountOffset + off + 1) w = 0 := by
          simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    exact hz 8 (Nat.le_refl 8) 0 (fun j hj => by simpa using h0 j hj)
  have hsum0 : sumBalances m a = 0 := by
    unfold sumBalances; rw [hind_cnt]; rfl
  refine ⟨e, m, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide,
      ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_,
      by decide, by unfold Fits a; decide,
      by unfold Apart a beaconStateMinBytes; decide, ?_, ?_⟩
    · rw [hpart_off]; decide
    · rw [hpart_off]; decide
    · rw [hpart_off, hpart_cnt]; unfold Fits a beaconStateMinBytes; decide
    · rw [hind_cnt]; unfold Fits a indexListFixedOffset; decide
    · intro k hk; rw [hind_cnt] at hk; omega
    · intro k₁ k₂ hk₁; rw [hind_cnt] at hk₁; omega
    · rw [hsum0]; decide
    · rw [hpart_off, hpart_cnt]; unfold Apart a beaconStateMinBytes; decide
    · rw [hind_cnt]; unfold Apart a indexListFixedOffset; decide
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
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
            exact writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ (by
              unfold Within a validatorsOffset rsp; bv_omega)
          have hr0 : mem0.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr1, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 74
            bv_omega
          · dsimp only [spec, GetTotalBalance.spec, readable]
            rw [hpart_off, hpart_cnt, hind_cnt]
            unfold Within a beaconStateMinBytes indexListFixedOffset
            bv_omega
          · dsimp only [spec, GetTotalBalance.spec, writable]
            unfold Within a; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 74
          unfold Within a at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.Proofs.X86_64.lantern_get_total_balance

namespace Lantern.X86_64.lantern_get_total_balance

abbrev machine := Lantern.Proofs.X86_64.lantern_get_total_balance.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_total_balance.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_get_total_balance.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_get_total_balance.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_get_total_balance.nonVacuity

end Lantern.X86_64.lantern_get_total_balance
