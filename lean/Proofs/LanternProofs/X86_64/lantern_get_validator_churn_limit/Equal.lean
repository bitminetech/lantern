import LanternReference.GetValidatorChurnLimit
import LanternModels.X86_64.lantern_get_validator_churn_limitImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_validator_churn_limit` (`fork` object, 91 bytes,
presets `mainnet` and `minimal`, forks `phase0`..`deneb`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_validator_churn_limit

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_validator_churn_limit
open Lantern.Reference
open Lantern.Reference.GetValidatorChurnLimit
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetValidatorChurnLimit.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  17 + 10 * validatorsCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 91 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

private def i0 : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 beaconStateSlotOffset }), 4⟩
private def i1 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private def i3 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsOffset p) }), 7⟩
private def i4 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i6 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i7 : Instr := ⟨.jcc .e 0x1b#64, 2⟩
private def i8 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .r9, disp := BitVec.ofNat 64 validatorActivationEpochOffset }) (.reg .r8), 4⟩
private def i9 : Instr := ⟨.jcc .a 0x09#64, 2⟩
private def i10 : Instr :=
  ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .r9, disp := BitVec.ofNat 64 validatorExitEpochOffset }), 4⟩
private def i11 : Instr := ⟨.jcc .ae 0x03#64, 2⟩
private def i12 : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def i13 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (BitVec.ofNat 64 validatorMemBytes)), 7⟩
private def i14 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i15 : Instr := ⟨.jmp (.rel 0xffffffffffffffe0#64), 2⟩
private def i16 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
private def i17 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i18 : Instr :=
  ⟨.muldiv .div .q (.mem { base := some .rsi, disp := BitVec.ofNat 64 churnLimitQuotientOffset }), 7⟩
private def i19 : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := BitVec.ofNat 64 minPerEpochChurnLimitOffset }), 7⟩
private def i20 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def i21 : Instr := ⟨.cmov .b .q .rax (.reg .rcx), 4⟩
private def i22 : Instr := ⟨.mov .q (.mem { base := some .r9 }) (.reg .rax), 3⟩
private def i23 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i24 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x04 => some (i1 p)
  | 0x08 => some (i2 p)
  | 0x0f => some (i3 p)
  | 0x16 => some i4
  | 0x19 => some i5
  | 0x1b => some i6
  | 0x1e => some i7
  | 0x20 => some i8
  | 0x24 => some i9
  | 0x26 => some i10
  | 0x2a => some i11
  | 0x2c => some i12
  | 0x2f => some i13
  | 0x36 => some i14
  | 0x39 => some i15
  | 0x3b => some i16
  | 0x3e => some i17
  | 0x40 => some i18
  | 0x47 => some i19
  | 0x4e => some i20
  | 0x51 => some i21
  | 0x55 => some i22
  | 0x58 => some i23
  | 0x5a => some i24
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

private theorem slot_offset_fits (p : Preset) :
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem quotient_offset_fits :
    churnLimitQuotientOffset + 8 ≤ configSize := by decide

private theorem min_churn_offset_fits :
    minPerEpochChurnLimitOffset + 8 ≤ configSize := by decide

private theorem fits_state_slot (a : Args) (h : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + beaconStateSlotOffset) 8 := by
  unfold Fits at h ⊢
  have hle := slot_offset_fits a.preset
  omega

private theorem fits_validators_off (a : Args) (h : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + validatorsOffset a.preset) 8 := by
  unfold Fits at h ⊢
  have hle := validators_offset_fits a.preset
  omega

private theorem fits_validators_count (a : Args) (h : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at h ⊢
  have hle := validators_count_offset_fits a.preset
  omega

private theorem fits_config_quotient (a : Args) (h : Fits a.config configSize) :
    Fits (a.config + churnLimitQuotientOffset) 8 := by
  unfold Fits at h ⊢
  have hle := quotient_offset_fits
  omega

private theorem fits_config_min (a : Args) (h : Fits a.config configSize) :
    Fits (a.config + minPerEpochChurnLimitOffset) 8 := by
  unfold Fits at h ⊢
  have hle := min_churn_offset_fits
  omega

private theorem fits_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {idx off : Nat} (hi : idx < validatorsCount m a) (hoff : off + 8 ≤ validatorMemBytes) :
    Fits (validatorAddr m a idx + off) 8 := by
  unfold validatorAddr validatorAddrAt validatorsPartOffset Fits at *
  have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (idx + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left _ hi
    omega
  omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  have hk : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (a.state + off) j hk, Nat.add_assoc, ← addr_add_nat a.state (off + j) (by unfold Fits at hfit; omega)]
  exact within_of_add hfit (by omega)

private theorem within_state_field_add (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  rw [Nat.add_assoc, ← addr_add_nat a.state (off + j) (by unfold Fits at hfit; omega)]
  exact within_of_add hfit (by omega)

private theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    {off : Nat} (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  have hk : a.config + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat (a.config + off) j hk, Nat.add_assoc, ← addr_add_nat a.config (off + j) (by unfold Fits at hfit; omega)]
  exact within_of_add hfit (by omega)

private theorem within_config_field_add (a : Args) (hfit : Fits a.config configSize)
    {off : Nat} (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off + j)) := by
  rw [Nat.add_assoc, ← addr_add_nat a.config (off + j) (by unfold Fits at hfit; omega)]
  exact within_of_add hfit (by omega)

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {idx off : Nat} (hi : idx < validatorsCount m a) (hoff : off + 8 ≤ validatorMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a idx + off) + BitVec.ofNat 64 j) := by
  have hfit_v := fits_validator_field m a hpart hi hoff
  have hk : validatorAddr m a idx + off + j < 2 ^ 64 := by unfold Fits at hfit_v; omega
  rw [addr_add_nat _ j hk]
  have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (idx + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left _ hi
    omega
  have hfit_sub : a.state + validatorsPartOffset m a + (validatorMemBytes * idx + off + j) < 2 ^ 64 := by
    unfold Fits at hpart; omega
  have hw := within_of_add hpart (show validatorMemBytes * idx + off + j < validatorMemBytes * validatorsCount m a by omega)
  rw [addr_add_nat _ _ hfit_sub] at hw
  simpa only [validatorAddr, validatorAddrAt, validatorsPartOffset, Nat.add_assoc] using hw

private theorem within_validator_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {idx off : Nat} (hi : idx < validatorsCount m a) (hoff : off + 8 ≤ validatorMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a idx + off + j)) := by
  have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (idx + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left _ hi
    omega
  have hfit_sub : a.state + validatorsPartOffset m a + (validatorMemBytes * idx + off + j) < 2 ^ 64 := by
    unfold Fits at hpart; omega
  have hw := within_of_add hpart (show validatorMemBytes * idx + off + j < validatorMemBytes * validatorsCount m a by omega)
  rw [addr_add_nat _ _ hfit_sub] at hw
  simpa only [validatorAddr, validatorAddrAt, validatorsPartOffset, Nat.add_assoc] using hw

private theorem stack_slot_of_add {e : Env} (hbound : e.bound = 8)
    (_hstk : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  unfold stack stackLow
  rw [hbound]
  have h8 : (BitVec.ofNat 64 8 : Val) = 8 := rfl
  rw [h8, BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hj

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hload : bytesLoaded bytes base mem) (hfit : Fits a 8)
    (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have hlt := k.isLt; have h1 := hload.1; omega)]
    exact k.isLt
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

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j, j < 8 → m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_eq_of_agree m₁ m₂ a 8 h

private theorem readSize_eq_of_agree (m₁ m₂ : Mem) (p : Val)
    (h : ∀ j, j < 8 → m₁.read (p + BitVec.ofNat 64 j) = m₂.read (p + BitVec.ofNat 64 j)) :
    m₁.readSize .q p = m₂.readSize .q p := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁.read (p + BitVec.ofNat 64 (off + j)) =
      m₂.read (p + BitVec.ofNat 64 (off + j))) →
      m₁.readN (p + BitVec.ofNat 64 off) n = m₂.readN (p + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have had : p + BitVec.ofNat 64 off + (1 : Val) = p + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hstep := hsub (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hstep)
      simp only [Mem.readN, h0]
      rw [had, hrest]
  have h0 : p + BitVec.ofNat 64 0 = p := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

/-! ### Step Lemmas -/

private theorem step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Value.writeView_q, Cpu.readMem] using h

private theorem step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r'),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  simpa [Value.writeView_q, getReg_q] using h

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [getReg_q] using h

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

private theorem step_inc_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .inc .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_inc_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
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

private theorem step_cmp_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.mem ea) (.reg r), len⟩ s
    let lhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    let rhs := s.regs.get r
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .a s'.flags = decide (rhs.toNat < lhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem ea) (.reg r), len⟩ s =
      (s.setFlags (Flags.sub .q
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        (s.regs.get r) s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.isZero, Flags.subResult, trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hnlt, hne⟩
    have hne' : s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ≠ s.regs.get r := by
      intro he; exact hne (by rw [he, BitVec.sub_self]; rfl)
    have hne_nat : (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))).toNat ≠ (s.regs.get r).toNat :=
      fun h => hne' (BitVec.eq_of_toNat_eq h)
    omega
  · intro hgt
    refine ⟨by omega, ?_⟩
    intro h0
    have he : s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) = s.regs.get r := by
      have := congrArg (· + s.regs.get r) h0
      simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have he_nat := congrArg BitVec.toNat he
    omega

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s
    let lhs := s.regs.get r
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .ae s'.flags = decide (rhs.toNat ≤ lhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      (s.setFlags (Flags.sub .q
        (s.regs.get r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.sub, Flags.subCF, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem step_div_mem (s : Cpu) (ea : Ea) (hlive : s.ms = none)
    (hlock : ea.lock = false) (hrdx : s.regs.get .rdx = 0#64)
    (hdiv_nz : s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) ≠ 0#64) :
    let s' := X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s
    let divisor := s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / divisor.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem ea) =
      s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) := by
    simp [Cpu.readOperand, Cpu.readMem]
  have hcnz : (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≠ 0 := by
    intro h0
    apply hdiv_nz
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem ea)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat /
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat %
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat /
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem ea)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2,
      setReg_q_ne _ .rax g _ hg1]

private theorem step_cmov_b_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem cc_e_test_self_q (v : Val) (b : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q (Value.trunc .q (v &&& v)) b f) = decide (v.toNat = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem cc_b_cmp_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]

/-! ### Instruction & Access Trace Lists -/

private def loopInstrs (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List Instr
  | 0 => [i6, i7]
  | rem + 1 =>
    (if validatorActivationEpoch m a idx ≤ currentEpoch m a then
      if currentEpoch m a < validatorExitEpoch m a idx then
        [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15]
      else
        [i6, i7, i8, i9, i10, i11, i13, i14, i15]
    else
      [i6, i7, i8, i9, i13, i14, i15]) ++ loopInstrs m a (idx + 1) rem

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] ++
    loopInstrs m a 0 (validatorsCount m a) ++
    [i16, i17, i18, i19, i20, i21, i22, i23, i24]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    (if validatorActivationEpoch m a idx ≤ currentEpoch m a then
      [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
       ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩]
    else
      [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩]) ++
    loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ++
    loopAccesses m a 0 (validatorsCount m a) ++
    [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩,
     ⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, rsp0, 8⟩]

private theorem loopInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, (loopInstrs m a idx rem).length ≤ 2 + 10 * rem
  | 0, _ => by simp [loopInstrs]
  | rem + 1, idx => by
    simp only [loopInstrs, List.length_append]
    have ih := loopInstrs_length_le m a rem (idx + 1)
    by_cases h1 : validatorActivationEpoch m a idx ≤ currentEpoch m a <;>
      by_cases h2 : currentEpoch m a < validatorExitEpoch m a idx <;>
      simp [h1, h2] <;> omega

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  simp only [fullInstrs, stepBound, List.length_append]
  have h := loopInstrs_length_le m a (validatorsCount m a) 0
  simp only [List.length_cons, List.length_nil] at h ⊢
  omega

private theorem loopInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx x, x ∈ loopInstrs m a idx rem → isReturn x = false ∧ isCall x = false
  | 0, _, x, hx => by
    simp only [loopInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [isReturn, isCall, i6, i7]
  | rem + 1, idx, x, hx => by
    simp only [loopInstrs, List.mem_append] at hx
    rcases hx with hhead | hrest
    · by_cases h1 : validatorActivationEpoch m a idx ≤ currentEpoch m a <;>
        by_cases h2 : currentEpoch m a < validatorExitEpoch m a idx <;>
        simp only [h1, h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hhead
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isReturn, isCall, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15]
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isReturn, isCall, i6, i7, i8, i9, i10, i11, i13, i14, i15]
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isReturn, isCall, i6, i7, i8, i9, i13, i14, i15]
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isReturn, isCall, i6, i7, i8, i9, i13, i14, i15]
    · exact loopInstrs_no_call_ret m a rem (idx + 1) x hrest

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, ha => by
    simp only [loopAccesses, List.mem_append] at ha
    rcases ha with hhead | hrest
    · by_cases h1 : validatorActivationEpoch m a idx ≤ currentEpoch m a <;>
        simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hhead
      · rcases hhead with rfl | rfl <;> rfl
      · rcases hhead with rfl; rfl
    · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc,
      idx + rem ≤ validatorsCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ acc.addresses, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hle hpart ha p hp
    simp only [loopAccesses, List.mem_append] at ha
    rcases ha with hhead | hrest
    · have hv : idx < validatorsCount m a := by omega
      by_cases h1 : validatorActivationEpoch m a idx ≤ currentEpoch m a <;>
        simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hhead
      · rcases hhead with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (within_validator_field m a hpart hv (by decide) j hj))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (within_validator_field m a hpart hv (by decide) j hj))
      · rcases hhead with rfl
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inl (within_validator_field m a hpart hv (by decide) j hj))
    · exact ih (idx + 1) acc (by omega) hpart hrest p hp

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i rest ih => simp [observe, ih]

private theorem accessList_append (l1 l2 : List (Cpu × Instr)) :
    accessList (l1 ++ l2) = accessList l1 ++ accessList l2 := by
  simp [accessList, List.flatMap_append]

/-! ### Packaging Theorem (`eval_pkg`) -/

private theorem eval_pkg (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (sEnd : Cpu) (trace : List (Val × Instr))
    (hrun : Run e.fetch e.cpu trace sEnd)
    (hcl : closes 0 trace = true)
    (hmap : trace.map Prod.snd = fullInstrs m a)
    (hacc : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp))
    (hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false)
    (hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (_hs_live : sEnd.ms = none)
    (hs_mem : ∀ p, sEnd.mem.read p =
      (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a))).read p)
    (hs_rip : sEnd.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hs_df : sEnd.flags.df = e.cpu.flags.df)
    (hs_rax : sEnd.regs.get .rax = 0#64)
    (hs_rsp : sEnd.regs.get .rsp = e.cpu.regs.get .rsp + 8#64)
    (hs_cs : ∀ g ∈ sysvCalleeSaved, sEnd.regs.get g = e.cpu.regs.get g) :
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
  rcases hent with ⟨_, hstate_fit, _, _, hpart_fit, _, hcfg_fit, _, _, hout_fit, _⟩
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hproj_reads : (project e sEnd trace).reads =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_writes : (project e sEnd trace).writes =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap, hacc]
  have hproj_calls : (project e sEnd trace).calls = [] := by
    simp only [project, hmap]
    exact calls_eq_nil_of_no_call e _ hnocall
  have hproj_steps : (project e sEnd trace).steps = (fullInstrs m a).length := by
    simp [project, ← hmap]
  have hst : (project e sEnd trace).status = Status.OK := by
    simp only [project, Status.OK, hs_rax]; rfl
  have hguar_result : spec.result m a (project e sEnd trace).status (project e sEnd trace).after := by
    dsimp only [spec, GetValidatorChurnLimit.spec]
    rw [result_iff hent_orig]
    refine ⟨hst, expectedChurnLimit_lt m a, ?_⟩
    change u64At (fun p => sEnd.mem.read p) a.out = expectedChurnLimit m a
    have heq_mem : (fun p => sEnd.mem.read p) =
        (fun p => (e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (expectedChurnLimit m a))).read p) :=
      funext hs_mem
    rw [heq_mem]
    change readLE (e.cpu.mem.writeN (addr a.out)
      (BitVec.ofNat 64 (expectedChurnLimit m a)) 8).read a.out 8 = expectedChurnLimit m a
    rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (expectedChurnLimit m a)) hout_fit,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (expectedChurnLimit_lt m a)]
  have hguar_writes : ∀ p ∈ (project e sEnd trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_writes] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, _⟩
    rcases hacc_mem with ⟨hacc_in, hacc_w⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((h | h | h) | hlp) | (h | h | h | h))
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · have hw := loopAccesses_writes_empty m a (validatorsCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hout_fit hj)
    · rw [h] at hacc_w; simp at hacc_w
  have hguar_reads : ∀ p ∈ (project e sEnd trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_reads] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, hnot_st, _⟩
    rcases hacc_mem with ⟨hacc_in, _⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((h | h | h) | hlp) | (h | h | h | h))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hstate_fit (slot_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validators_count_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validators_offset_fits a.preset) j hj))
    · exact Or.inl (loopAccesses_reads_subset m a (validatorsCount m a) 0 acc
        (by omega) hpart_fit hlp p hp_acc)
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (Or.inr (within_config_field a hcfg_fit quotient_offset_fits j hj)))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (Or.inr (within_config_field a hcfg_fit min_churn_offset_fits j hj)))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inl (within_of_add hout_fit hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact absurd (stack_slot_of_add (by simpa [spec, GetValidatorChurnLimit.spec] using hbound) hadm.stackFits hj) hnot_st
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (project e sEnd trace).after p = m p := by
    intro p hnw _ _
    change sEnd.mem.read p = m p
    rw [hs_mem p, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0 p]
  have hguar_stack : (project e sEnd trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hconst : ∀ x ∈ observe e.cpu (fullInstrs m a),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
      intro x hx
      rw [hobs_rsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
      decide
    have hne_nil : observe e.cpu (fullInstrs m a) ≠ [] := by
      simp [fullInstrs, observe]
    have hsu := stackUse_eq_of_const e (observe e.cpu (fullInstrs m a)) 8 hconst hne_nil
    simp only [project, hmap, hsu]
    simp [spec, GetValidatorChurnLimit.spec]
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e sEnd trace) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hne => absurd hst hne
      calls := by rw [hproj_calls]; simp
      stack := hguar_stack
      steps := by rw [hproj_steps]; exact fullInstrs_length_le m a
      effects := by simp [project, spec, GetValidatorChurnLimit.spec] }
  have hret : Returned e sEnd := ⟨hs_rip, hs_rsp, hs_cs, hs_df.trans hadm.direction⟩
  exact ⟨sEnd, trace, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩

/-! ### Prologue Evaluation (`eval_pre`) -/

private theorem eval_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hstate_fit : Fits a.state (beaconStateMinBytes a.preset))
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hentry0 : e.entryOffset = 0) :
    ∃ s1 s2 s3 s4 s5 s6,
      s1 = X86.step i0 e.cpu ∧
      s2 = X86.step (i1 a.preset) s1 ∧
      s3 = X86.step (i2 a.preset) s2 ∧
      s4 = X86.step (i3 a.preset) s3 ∧
      s5 = X86.step i4 s4 ∧
      s6 = X86.step i5 s5 ∧
      Run e.fetch e.cpu ((observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)) s6 ∧
      observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] =
        [(e.cpu, i0), (s1, i1 a.preset), (s2, i2 a.preset), (s3, i3 a.preset), (s4, i4), (s5, i5)] ∧
      ([i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s6 ∧
      accessList (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]) =
        [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] ∧
      s6.ms = none ∧ s6.rip = e.base + 27#64 ∧ s6.mem = e.cpu.mem ∧ s6.flags.df = false ∧
      s6.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) ∧
      s6.regs.get .rcx = BitVec.ofNat 64 (validatorsCount m a) ∧
      s6.regs.get .r9 = addr (validatorAddr m a 0) ∧
      s6.regs.get .rax = BitVec.ofNat 64 0 ∧
      s6.regs.get .rsi = addr a.config ∧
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
  have hrsi0 : e.cpu.regs.get .rsi = addr a.config := by
    have h1 := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h1
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    have h2 := hadm.argValues 2 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h2
  -- i0: mov 0x30(%rdi), %r8 at 0x00 (0)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0 rfl (by simp [i0, hsz])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have ha0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 beaconStateSlotOffset }
      e.cpu (e.cpu.rip + 4#64) = addr (a.state + beaconStateSlotOffset) := by
    simp [Ea.addr, Ea.offset, hrdi0, ← BitVec.ofNat_add]
  have hv0 : e.cpu.mem.readSize .q (addr (a.state + beaconStateSlotOffset)) =
      BitVec.ofNat 64 (stateSlotAt m a.state) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_state_slot a hstate_fit)
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .r8 (BitVec.ofNat 64 (stateSlotAt m a.state)),
      rip := e.base + 4#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q e.cpu .r8 _ 4 hlive0 rfl, ha0, hv0, hrip0, BitVec.add_assoc]; congr 1
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: shr $LOG2_SLOTS_PER_EPOCH, %r8 at 0x04 (4)
  have hf4 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 4 (i1 a.preset)
      hs1_load hs1_rip rfl (by simp [i1, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hc_nz : (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)).toNat % 64 ≠ 0 := by
    cases a.preset <;> decide
  have hs2_step := step_shr_q_nz s1 .r8 (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)) 4 hs1_live hc_nz
  have hs2_r' : X86.step (i1 a.preset) s1 = s2 := hs2_raw.symm
  dsimp only [i1] at hs2_r'; dsimp only at hs2_step; rw [hs2_r'] at hs2_step
  obtain ⟨hs2_live, hs2_mem_raw, hs2_rip_raw, hs2_df_raw, hs2_r8_raw, hs2_reg⟩ := hs2_step
  have hs2_rip : s2.rip = e.base + 8#64 := by rw [hs2_rip_raw, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem_raw, hs1_mem]
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hs2_r8_raw, hs1, regs_set_same]
    apply BitVec.eq_of_toNat_eq
    have hslot_lt : stateSlotAt m a.state < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      unfold currentEpoch currentEpochAt
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hslot_lt]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
    cases hp : a.preset <;>
      simp [hp, currentEpoch, currentEpochAt, slotsPerEpoch, log2SlotsPerEpoch, Nat.shiftRight_eq_div_pow]
  -- i2: mov validatorsCountOffset(%rdi), %rcx at 0x08 (8)
  have hf8 : e.fetch s2 = some (i2 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 8 (i2 a.preset)
      hs2_load hs2_rip rfl (by simp [i2, hsz])
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i2 a.preset) s2 := ⟨_, rfl⟩
  have ha2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      s2 (s2.rip + 7#64) = addr (a.state + validatorsCountOffset a.preset) := by
    have hrdi2 : s2.regs.get .rdi = addr a.state := by
      rw [hs2_reg .rdi (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrdi0
    simp [Ea.addr, Ea.offset, hrdi2, ← BitVec.ofNat_add]
  have hv2 : s2.mem.readSize .q (addr (a.state + validatorsCountOffset a.preset)) =
      BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs2_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_validators_count a hstate_fit)
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (validatorsCount m a)),
      rip := e.base + 15#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    rw [step_mov_reg_mem_q s2 .rcx _ 7 hs2_live rfl, ha2, hv2, hs2_rip, BitVec.add_assoc]; congr 1
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 15#64 := by rw [hs3]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: mov validatorsOffset(%rdi), %r9 at 0x0f (15)
  have hf15 : e.fetch s3 = some (i3 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 15 (i3 a.preset)
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i3 a.preset) s3 := ⟨_, rfl⟩
  have ha3 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsOffset a.preset) }
      s3 (s3.rip + 7#64) = addr (a.state + validatorsOffset a.preset) := by
    have hrdi3 : s3.regs.get .rdi = addr a.state := by
      rw [hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rdi (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      exact hrdi0
    simp [Ea.addr, Ea.offset, hrdi3, ← BitVec.ofNat_add]
  have hv3 : s3.mem.readSize .q (addr (a.state + validatorsOffset a.preset)) =
      BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs3_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_validators_off a hstate_fit)
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .r9 (BitVec.ofNat 64 (validatorsPartOffset m a)),
      rip := e.base + 22#64 } := by
    rw [hs4_raw]; dsimp only [i3]
    rw [step_mov_reg_mem_q s3 .r9 _ 7 hs3_live rfl, ha3, hv3, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
  have hs4_rip : s4.rip = e.base + 22#64 := by rw [hs4]
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
  -- i4: add %rdi, %r9 at 0x16 (22)
  have hf22 : e.fetch s4 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 22 i4
      hs4_load hs4_rip rfl (by simp [i4, hsz])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs5_step := step_add_reg_reg_q s4 .r9 .rdi 3 hs4_live
  have hs5_r' : X86.step i4 s4 = s5 := hs5_raw.symm
  dsimp only [i4] at hs5_r'; dsimp only at hs5_step; rw [hs5_r'] at hs5_step
  obtain ⟨hs5_live, hs5_mem_raw, hs5_rip_raw, hs5_df_raw, hs5_r9_raw, hs5_reg⟩ := hs5_step
  have hs5_rip : s5.rip = e.base + 25#64 := by rw [hs5_rip_raw, hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_raw, hs4_mem]
  have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
  have hs5_r9 : s5.regs.get .r9 = addr (validatorAddr m a 0) := by
    have hs4_r9 : s4.regs.get .r9 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
      rw [hs4, regs_set_same]
    have hs4_rdi : s4.regs.get .rdi = addr a.state := by
      rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide),
        hs2_reg .rdi (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      exact hrdi0
    rw [hs5_r9_raw, hs4_r9, hs4_rdi]
    simp [validatorAddr, validatorAddrAt, validatorsPartOffset, addr, ← BitVec.ofNat_add, Nat.add_comm]
  -- i5: xor %eax, %eax at 0x19 (25)
  have hf25 : e.fetch s5 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 25 i5
      hs5_load hs5_rip rfl (by simp [i5, hsz])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hs6_step := step_xor_d_self s5 .rax 2 hs5_live
  have hs6_r' : X86.step i5 s5 = s6 := hs6_raw.symm
  dsimp only [i5] at hs6_r'; dsimp only at hs6_step; rw [hs6_r'] at hs6_step
  obtain ⟨hs6_live, hs6_mem_raw, hs6_rip_raw, hs6_df_raw, hs6_rax_raw, hs6_reg⟩ := hs6_step
  have hs6_rip : s6.rip = e.base + 27#64 := by rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem_raw, hs5_mem]
  have hs6_df : s6.flags.df = false := by rw [hs6_df_raw, hs5_df_raw, hs4, hs3, hs2_df_raw, hs1]; exact hdf0
  have hs6_r8 : s6.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hs6_reg .r8 (by decide), hs5_reg .r8 (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide)]
    exact hs2_r8
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs6_reg .rcx (by decide), hs5_reg .rcx (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_same]
  have hs6_r9 : s6.regs.get .r9 = addr (validatorAddr m a 0) := by
    rw [hs6_reg .r9 (by decide)]; exact hs5_r9
  have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 0 := hs6_rax_raw
  have hs6_rsi : s6.regs.get .rsi = addr a.config := by
    rw [hs6_reg .rsi (by decide), hs5_reg .rsi (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsi (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    exact hrsi0
  have hs6_rdx : s6.regs.get .rdx = addr a.out := by
    rw [hs6_reg .rdx (by decide), hs5_reg .rdx (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rdx (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    exact hrdx0
  have h1r : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1, regs_set_ne _ _ _ (by decide)]
  have h2r : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_reg .rsp (by decide)]; exact h1r
  have h3r : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3, regs_set_ne _ _ _ (by decide)]; exact h2r
  have h4r : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4, regs_set_ne _ _ _ (by decide)]; exact h3r
  have h5r : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_reg .rsp (by decide)]; exact h4r
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_reg .rsp (by decide)]; exact h5r
  have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : ∀ x ∈ ([.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9] : List GPR), g ≠ x := by
      intro x hx
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg hx
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6_reg g (hne .rax (by simp)), hs5_reg g (hne .r9 (by simp)),
      hs4, regs_set_ne _ _ _ (hne .r9 (by simp)).symm,
      hs3, regs_set_ne _ _ _ (hne .rcx (by simp)).symm,
      hs2_reg g (hne .r8 (by simp)),
      hs1, regs_set_ne _ _ _ (hne .r8 (by simp)).symm]
  have hpre_fold : ([i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] : List Instr).foldl
      (fun st i => X86.step i st) e.cpu = s6 := by
    rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
      List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
      List.foldl_nil]
  have hpre_obs : observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] =
      [(e.cpu, i0), (s1, i1 a.preset), (s2, i2 a.preset), (s3, i3 a.preset), (s4, i4), (s5, i5)] := by
    simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hpr5 : Run e.fetch s5 [(s5.rip, i5)] s6 := hs6_raw ▸ .step hs5_live hf25 (.nil _)
  have hpr4 : Run e.fetch s4 [(s4.rip, i4), (s5.rip, i5)] s6 := .step hs4_live hf22 (hs5_raw ▸ hpr5)
  have hpr3 : Run e.fetch s3 [(s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 :=
    .step hs3_live hf15 (hs4_raw ▸ hpr4)
  have hpr2 : Run e.fetch s2 [(s2.rip, i2 a.preset), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 :=
    .step hs2_live hf8 (hs3_raw ▸ hpr3)
  have hpr1 : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2 a.preset), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 :=
    .step hs1_live hf4 (hs2_raw ▸ hpr2)
  have hpre_run : Run e.fetch e.cpu
      ((observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)) s6 := by
    rw [hpre_obs]
    exact .step hlive0 hf0 (hs1_raw ▸ hpr1)
  have hpre_acc : accessList (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]) =
      [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
       ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] := by
    rw [hpre_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i0, i1, i2, i3, i4, i5, ha0, ha2, ha3]
    rfl
  exact ⟨s1, s2, s3, s4, s5, s6, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hs5_raw, hs6_raw,
    hpre_run, hpre_obs, hpre_fold, hpre_acc,
    hs6_live, hs6_rip, hs6_mem, hs6_df, hs6_r8, hs6_rcx, hs6_r9, hs6_rax, hs6_rsi, hs6_rdx,
    hs6_rsp, hs6_cs, h1r, h2r, h3r, h4r, h5r⟩

/-! ### Loop Induction (`loop_eval`) -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)) :
    ∀ rem idx acc s,
      idx + rem = validatorsCount m a →
      acc + activeCountRem a.preset m a.state idx rem 0 = activeCount m a →
      s.ms = none →
      s.rip = e.base + 27#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) →
      s.regs.get .rcx = BitVec.ofNat 64 rem →
      s.regs.get .r9 = addr (validatorAddr m a idx) →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      s.regs.get .rsi = addr a.config →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ sf, sf = (loopInstrs m a idx rem).foldl (fun st i => X86.step i st) s ∧
      Run e.fetch s ((observe s (loopInstrs m a idx rem)).map fun x => (x.1.rip, x.2)) sf ∧
      sf.ms = none ∧
      sf.rip = e.base + 59#64 ∧
      sf.mem = e.cpu.mem ∧
      sf.flags.df = false ∧
      sf.regs.get .rax = BitVec.ofNat 64 (activeCount m a) ∧
      sf.regs.get .rsi = addr a.config ∧
      sf.regs.get .rdx = addr a.out ∧
      sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s (loopInstrs m a idx rem), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s (loopInstrs m a idx rem)) = loopAccesses m a idx rem := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hlive hrip hmem hdf _ hrcx _ hrax hrsi hrdx hrsp hcs
    have hact0 : activeCountRem a.preset m a.state idx 0 0 = 0 := rfl
    have hacc_eq : acc = activeCount m a := by omega
    have hsz := presetBytes_size a.preset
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
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    have hcc7 : Cc.eval .e s1.flags = true := by
      rw [hs1]; dsimp only
      rw [getReg_q, hrcx, cc_e_test_self_q]
      decide
    have hcan59 : canonical (s1.rip + 2#64 + 0x1b#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 59 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 59#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .e 0x1b#64 (by simp [Live, hs1_live]) (fun _ => hcan59), hcc7]
      have h59 : s1.rip + BitVec.ofNat 64 2 + 0x1b#64 = e.base + 59#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h59]
    have hobs : observe s [i6, i7] = [(s, i6), (s1, i7)] := by simp [observe, ← hs1_raw]
    have hfold : ([i6, i7] : List Instr).foldl (fun st i => X86.step i st) s = s2 := by
      simp [← hs1_raw, ← hs2_raw]
    refine ⟨s2, by simp only [loopInstrs]; exact hfold.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopInstrs, hobs, List.map_cons, List.map_nil]
      exact .step hlive hf27 (hs1_raw ▸ .step hs1_live hf30 (hs2_raw ▸ .nil _))
    · rw [hs2]; exact hs1_live
    · rw [hs2]
    · rw [hs2]; exact hs1_mem
    · rw [hs2, hs1]; exact hdf
    · rw [hs2, hs1, hrax, hacc_eq]
    · rw [hs2, hs1]; exact hrsi
    · rw [hs2, hs1]; exact hrdx
    · rw [hs2, hs1]; exact hrsp
    · intro g hg; rw [hs2, hs1]; exact hcs g hg
    · intro z hz
      simp only [loopInstrs, hobs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1]; exact hrsp
    · simp only [loopInstrs, accessList,
        accessOf, dataAccesses, operandAccess, i6, i7, loopAccesses]
      rfl
  | succ rem ih =>
    intro idx acc s hidx_lt hacc hlive hrip hmem hdf hr8 hrcx hr9 hrax hrsi hrdx hrsp hcs
    have hsz := presetBytes_size a.preset
    have hrem_nz : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hv_lt : validatorsCount m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
      omega
    have hidx_v : idx < validatorsCount m a := by omega
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      unfold currentEpoch currentEpochAt
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (GetValidatorChurnLimit.u64At_lt m _)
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
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    have hcc7 : Cc.eval .e s1.flags = false := by
      rw [hs1]; dsimp only
      rw [getReg_q, hrcx, cc_e_test_self_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
      simp
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 32#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .e 0x1b#64 (by simp [Live, hs1_live]) (fun hc => by rw [hcc7] at hc; cases hc), hcc7]
      have h32 : s1.rip + BitVec.ofNat 64 2 = e.base + 32#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ite_false, h32]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = e.base + 32#64 := by rw [hs2]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
    have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
    have hf32 : e.fetch s2 = some i8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 32 i8
        hs2_load hs2_rip rfl (by simp [i8, hsz])
    have ha8 : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 validatorActivationEpochOffset }
        s2 (s2.rip + 4#64) = addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
      have hs2_r9 : s2.regs.get .r9 = addr (validatorAddr m a idx) := by rw [hs2, hs1]; exact hr9
      simp [Ea.addr, Ea.offset, hs2_r9, ← BitVec.ofNat_add]
    have hv8 : s2.mem.readSize .q (addr (validatorAddr m a idx + validatorActivationEpochOffset)) =
        BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs2_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0
        (fits_validator_field m a hfit_part hidx_v (by decide))
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
    have hs3_step := step_cmp_mem_reg_q s2
      { base := some .r9, disp := BitVec.ofNat 64 validatorActivationEpochOffset } .r8 4 hs2_live rfl
    have hs3_r' : X86.step i8 s2 = s3 := hs3_raw.symm
    dsimp only [i8] at hs3_r'; dsimp only at hs3_step; rw [hs3_r'] at hs3_step
    obtain ⟨hs3_live, hs3_mem_raw, hs3_rip_raw, hs3_df_raw, hs3_cca_raw, hs3_reg⟩ := hs3_step
    have hs3_rip : s3.rip = e.base + 36#64 := by rw [hs3_rip_raw, hs2_rip, BitVec.add_assoc]; congr 1
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem_raw, hs2_mem]
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    have hs3_cca : Cc.eval .a s3.flags =
        decide (currentEpoch m a < validatorActivationEpoch m a idx) := by
      have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs2, hs1]; exact hr8
      have hv_lt : validatorActivationEpoch m a idx < 2 ^ 64 := by
        unfold validatorActivationEpoch validatorActivationEpochAt
        exact GetValidatorChurnLimit.u64At_lt m _
      rw [hs3_cca_raw, ha8, hv8, hs2_r8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hv_lt]
    have hf36 : e.fetch s3 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 36 i9
        hs3_load hs3_rip rfl (by simp [i9, hsz])
    have run_tail : ∀ (sTail : Cpu) (nextAcc : Nat)
        (hsT_live : sTail.ms = none)
        (hsT_rip : sTail.rip = e.base + 47#64)
        (hsT_mem : sTail.mem = e.cpu.mem)
        (hsT_df : sTail.flags.df = false)
        (hsT_r8 : sTail.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a))
        (hsT_rcx : sTail.regs.get .rcx = BitVec.ofNat 64 (rem + 1))
        (hsT_r9 : sTail.regs.get .r9 = addr (validatorAddr m a idx))
        (hsT_rax : sTail.regs.get .rax = BitVec.ofNat 64 nextAcc)
        (hsT_rsi : sTail.regs.get .rsi = addr a.config)
        (hsT_rdx : sTail.regs.get .rdx = addr a.out)
        (hsT_rsp : sTail.regs.get .rsp = e.cpu.regs.get .rsp)
        (hsT_cs : ∀ g ∈ sysvCalleeSaved, sTail.regs.get g = e.cpu.regs.get g)
        (hnextAcc : nextAcc + activeCountRem a.preset m a.state (idx + 1) rem 0 = activeCount m a),
        ∃ sNext sf,
          sNext = ([i13, i14, i15] : List Instr).foldl (fun st i => X86.step i st) sTail ∧
          Run e.fetch sTail ((observe sTail [i13, i14, i15]).map fun x => (x.1.rip, x.2)) sNext ∧
          accessList (observe sTail [i13, i14, i15]) = [] ∧
          (∀ z ∈ observe sTail [i13, i14, i15], z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
          sf = (loopInstrs m a (idx + 1) rem).foldl (fun st i => X86.step i st) sNext ∧
          Run e.fetch sNext ((observe sNext (loopInstrs m a (idx + 1) rem)).map fun x => (x.1.rip, x.2)) sf ∧
          sf.ms = none ∧ sf.rip = e.base + 59#64 ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
          sf.regs.get .rax = BitVec.ofNat 64 (activeCount m a) ∧
          sf.regs.get .rsi = addr a.config ∧ sf.regs.get .rdx = addr a.out ∧
          sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
          (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
          (∀ z ∈ observe sNext (loopInstrs m a (idx + 1) rem), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
          accessList (observe sNext (loopInstrs m a (idx + 1) rem)) = loopAccesses m a (idx + 1) rem := by
      intro sTail nextAcc hsT_live hsT_rip hsT_mem hsT_df hsT_r8 hsT_rcx hsT_r9 hsT_rax hsT_rsi
        hsT_rdx hsT_rsp hsT_cs hnextAcc
      have hsT_load : bytesLoaded (presetBytes a.preset) e.base sTail.mem := by
        rw [hsT_mem]; exact hload0
      have hf47 : e.fetch sTail = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sTail 47 i13
          hsT_load hsT_rip rfl (by simp [i13, hsz])
      obtain ⟨sA, hsA_raw⟩ : ∃ sA, sA = X86.step i13 sTail := ⟨_, rfl⟩
      have hsA_step := step_add_reg_imm_q sTail .r9 (BitVec.ofNat 64 validatorMemBytes) 7 hsT_live
      have hsA_r' : X86.step i13 sTail = sA := hsA_raw.symm
      dsimp only [i13] at hsA_r'; dsimp only at hsA_step; rw [hsA_r'] at hsA_step
      obtain ⟨hsA_live, hsA_mem_raw, hsA_rip_raw, hsA_df_raw, hsA_r9_raw, hsA_reg⟩ := hsA_step
      have hsA_rip : sA.rip = e.base + 54#64 := by rw [hsA_rip_raw, hsT_rip, BitVec.add_assoc]; congr 1
      have hsA_mem : sA.mem = e.cpu.mem := by rw [hsA_mem_raw, hsT_mem]
      have hsA_load : bytesLoaded (presetBytes a.preset) e.base sA.mem := by rw [hsA_mem]; exact hload0
      have hsA_r9 : sA.regs.get .r9 = addr (validatorAddr m a (idx + 1)) := by
        rw [hsA_r9_raw, hsT_r9]
        simp [validatorAddr, validatorAddrAt, addr, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
      have hf54 : e.fetch sA = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sA 54 i14
          hsA_load hsA_rip rfl (by simp [i14, hsz])
      obtain ⟨sB, hsB_raw⟩ : ∃ sB, sB = X86.step i14 sA := ⟨_, rfl⟩
      have hsB_step := step_dec_reg_q sA .rcx 3 hsA_live
      have hsB_r' : X86.step i14 sA = sB := hsB_raw.symm
      dsimp only [i14] at hsB_r'; dsimp only at hsB_step; rw [hsB_r'] at hsB_step
      obtain ⟨hsB_live, hsB_mem_raw, hsB_rip_raw, hsB_df_raw, hsB_rcx_raw, hsB_reg⟩ := hsB_step
      have hsB_rip : sB.rip = e.base + 57#64 := by rw [hsB_rip_raw, hsA_rip, BitVec.add_assoc]; congr 1
      have hsB_mem : sB.mem = e.cpu.mem := by rw [hsB_mem_raw, hsA_mem]
      have hsB_load : bytesLoaded (presetBytes a.preset) e.base sB.mem := by rw [hsB_mem]; exact hload0
      have hsB_rcx : sB.regs.get .rcx = BitVec.ofNat 64 rem := by
        rw [hsB_rcx_raw, hsA_reg .rcx (by decide), hsT_rcx, BitVec.ofNat_add,
          show (BitVec.ofNat 64 1 : Val) = 1#64 from rfl, BitVec.add_sub_cancel]
      have hf57 : e.fetch sB = some i15 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sB 57 i15
          hsB_load hsB_rip rfl (by simp [i15, hsz])
      have hcan27 : canonical (sB.rip + 2#64 + 0xffffffffffffffe0#64) = true := by
        rw [hsB_rip, BitVec.add_assoc, BitVec.add_assoc,
          show (57#64 : Val) + (2#64 + 0xffffffffffffffe0#64) = 27#64 by decide]
        exact bytesLoaded_canonical_at hload0 27 (by rw [hsz]; decide)
      obtain ⟨sNext, hsN_raw⟩ : ∃ sNext, sNext = X86.step i15 sB := ⟨_, rfl⟩
      have hsNext : sNext = { sB with rip := e.base + 27#64 } := by
        rw [hsN_raw]; dsimp only [i15]
        rw [step_jmp_rel 0xffffffffffffffe0#64 (by simp [Live, hsB_live]) hcan27]
        have h27 : sB.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe0#64 = e.base + 27#64 := by
          rw [hsB_rip, BitVec.add_assoc, BitVec.add_assoc,
            show (57#64 : Val) + (2#64 + 0xffffffffffffffe0#64) = 27#64 by decide]
        rw [h27]
      have hsN_live : sNext.ms = none := by rw [hsNext]; exact hsB_live
      have hsN_rip : sNext.rip = e.base + 27#64 := by rw [hsNext]
      have hsN_mem : sNext.mem = e.cpu.mem := by rw [hsNext]; exact hsB_mem
      have hsN_df : sNext.flags.df = false := by rw [hsNext, hsB_df_raw, hsA_df_raw]; exact hsT_df
      have hsN_r8 : sNext.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hsNext, hsB_reg .r8 (by decide), hsA_reg .r8 (by decide)]; exact hsT_r8
      have hsN_rcx : sNext.regs.get .rcx = BitVec.ofNat 64 rem := by rw [hsNext]; exact hsB_rcx
      have hsN_r9 : sNext.regs.get .r9 = addr (validatorAddr m a (idx + 1)) := by
        rw [hsNext, hsB_reg .r9 (by decide)]; exact hsA_r9
      have hsN_rax : sNext.regs.get .rax = BitVec.ofNat 64 nextAcc := by
        rw [hsNext, hsB_reg .rax (by decide), hsA_reg .rax (by decide)]; exact hsT_rax
      have hsN_rsi : sNext.regs.get .rsi = addr a.config := by
        rw [hsNext, hsB_reg .rsi (by decide), hsA_reg .rsi (by decide)]; exact hsT_rsi
      have hsN_rdx : sNext.regs.get .rdx = addr a.out := by
        rw [hsNext, hsB_reg .rdx (by decide), hsA_reg .rdx (by decide)]; exact hsT_rdx
      have hsA_rsp : sA.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hsA_reg .rsp (by decide)]; exact hsT_rsp
      have hsB_rsp : sB.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hsB_reg .rsp (by decide)]; exact hsA_rsp
      have hsN_rsp : sNext.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hsNext]; exact hsB_rsp
      have hsN_cs : ∀ g ∈ sysvCalleeSaved, sNext.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hne : g ≠ .rcx ∧ g ≠ .r9 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
        rw [hsNext, hsB_reg g hne.1, hsA_reg g hne.2]; exact hsT_cs g hg
      have hsub := ih (idx + 1) nextAcc sNext (by omega) hnextAcc hsN_live hsN_rip hsN_mem hsN_df
        hsN_r8 hsN_rcx hsN_r9 hsN_rax hsN_rsi hsN_rdx hsN_rsp hsN_cs
      rcases hsub with ⟨sf, hsf_eq, hsub_run, hsub_live, hsub_rip, hsub_mem, hsub_df, hsub_rax,
        hsub_rsi, hsub_rdx, hsub_rsp, hsub_cs, hsub_obs_rsp, hsub_acc⟩
      have hfold_tail : ([i13, i14, i15] : List Instr).foldl (fun st i => X86.step i st) sTail = sNext := by
        rw [List.foldl_cons, ← hsA_raw, List.foldl_cons, ← hsB_raw, List.foldl_cons, ← hsN_raw, List.foldl_nil]
      have hobs_tail : observe sTail [i13, i14, i15] = [(sTail, i13), (sA, i14), (sB, i15)] := by
        simp only [observe, ← hsA_raw, ← hsB_raw]
      have hrun_tail : Run e.fetch sTail
          ((observe sTail [i13, i14, i15]).map fun x => (x.1.rip, x.2)) sNext := by
        rw [hobs_tail]
        exact .step hsT_live hf47 (hsA_raw ▸ .step hsA_live hf54 (hsB_raw ▸ .step hsB_live hf57 (hsN_raw ▸ .nil _)))
      have hacc_tail : accessList (observe sTail [i13, i14, i15]) = [] := by
        rw [hobs_tail]; rfl
      have hrsp_tail : ∀ z ∈ observe sTail [i13, i14, i15], z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        rw [hobs_tail] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsT_rsp
        · exact hsA_rsp
        · exact hsB_rsp
      exact ⟨sNext, sf, hfold_tail.symm, hrun_tail, hacc_tail, hrsp_tail, hsf_eq, hsub_run,
        hsub_live, hsub_rip, hsub_mem, hsub_df, hsub_rax, hsub_rsi, hsub_rdx, hsub_rsp,
        hsub_cs, hsub_obs_rsp, hsub_acc⟩
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1]; exact hrsp
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2]; exact hs1_rsp
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_reg .rsp]; exact hs2_rsp
    by_cases h1 : validatorActivationEpoch m a idx ≤ currentEpoch m a
    · have hcc9 : Cc.eval .a s3.flags = false := by rw [hs3_cca]; simp [Nat.not_lt.mpr h1]
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 38#64 } := by
        rw [hs4_raw]; dsimp only [i9]
        rw [step_jcc .a 0x09#64 (by simp [Live, hs3_live]) (fun hc => by rw [hcc9] at hc; cases hc), hcc9]
        have h38 : s3.rip + BitVec.ofNat 64 2 = e.base + 38#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp only [Bool.false_eq_true, ite_false, h38]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 38#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      have hs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4, hs3_reg .r8, hs2, hs1]; exact hr8
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (rem + 1) := by
        rw [hs4, hs3_reg .rcx, hs2, hs1]; exact hrcx
      have hs4_r9 : s4.regs.get .r9 = addr (validatorAddr m a idx) := by
        rw [hs4, hs3_reg .r9, hs2, hs1]; exact hr9
      have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs4, hs3_reg .rax, hs2, hs1]; exact hrax
      have hs4_rsi : s4.regs.get .rsi = addr a.config := by
        rw [hs4, hs3_reg .rsi, hs2, hs1]; exact hrsi
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by
        rw [hs4, hs3_reg .rdx, hs2, hs1]; exact hrdx
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4]; exact hs3_rsp
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
        intro g hg; rw [hs4, hs3_reg g, hs2, hs1]; exact hcs g hg
      have hs4_df : s4.flags.df = false := by rw [hs4, hs3_df_raw, hs2, hs1]; exact hdf
      have hf38 : e.fetch s4 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 38 i10
          hs4_load hs4_rip rfl (by simp [i10, hsz])
      have ha10 : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 validatorExitEpochOffset }
          s4 (s4.rip + 4#64) = addr (validatorAddr m a idx + validatorExitEpochOffset) := by
        simp [Ea.addr, Ea.offset, hs4_r9, ← BitVec.ofNat_add]
      have hv10 : s4.mem.readSize .q (addr (validatorAddr m a idx + validatorExitEpochOffset)) =
          BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
        rw [hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0
          (fits_validator_field m a hfit_part hidx_v (by decide))
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
      have hs5_step := step_cmp_reg_mem_q s4 .r8
        { base := some .r9, disp := BitVec.ofNat 64 validatorExitEpochOffset } 4 hs4_live rfl
      have hs5_r' : X86.step i10 s4 = s5 := hs5_raw.symm
      dsimp only [i10] at hs5_r'; dsimp only at hs5_step; rw [hs5_r'] at hs5_step
      obtain ⟨hs5_live, hs5_mem_raw, hs5_rip_raw, hs5_df_raw, hs5_ccae_raw, hs5_reg⟩ := hs5_step
      have hs5_rip : s5.rip = e.base + 42#64 := by rw [hs5_rip_raw, hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_raw, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hs5_ccae : Cc.eval .ae s5.flags =
          decide (validatorExitEpoch m a idx ≤ currentEpoch m a) := by
        have hv_lt : validatorExitEpoch m a idx < 2 ^ 64 := by
          unfold validatorExitEpoch validatorExitEpochAt
          exact GetValidatorChurnLimit.u64At_lt m _
        rw [hs5_ccae_raw, ha10, hv10, hs4_r8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hcur_lt]
      have hf42 : e.fetch s5 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 42 i11
          hs5_load hs5_rip rfl (by simp [i11, hsz])
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_reg .rsp]; exact hs4_rsp
      by_cases h2 : currentEpoch m a < validatorExitEpoch m a idx
      · have hact_true : isActiveAt a.preset m a.state idx = true := by
          unfold isActiveAt
          exact decide_eq_true ⟨h1, h2⟩
        have hnextAcc : (acc + 1) + activeCountRem a.preset m a.state (idx + 1) rem 0 = activeCount m a := by
          have hstep_rec : activeCountRem a.preset m a.state idx (rem + 1) 0 =
              activeCountRem a.preset m a.state (idx + 1) rem 1 := by
            simp [activeCountRem, hact_true]
          rw [hstep_rec, activeCountRem_acc a.preset m a.state rem (idx + 1) 1] at hacc
          omega
        have hcc11 : Cc.eval .ae s5.flags = false := by rw [hs5_ccae]; simp [Nat.not_le.mpr h2]
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 44#64 } := by
          rw [hs6_raw]; dsimp only [i11]
          rw [step_jcc .ae 0x03#64 (by simp [Live, hs5_live]) (fun hc => by rw [hcc11] at hc; cases hc), hcc11]
          have h44 : s5.rip + BitVec.ofNat 64 2 = e.base + 44#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp only [Bool.false_eq_true, ite_false, h44]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 44#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6]; exact hs5_rsp
        have hf44 : e.fetch s6 = some i12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 44 i12
            hs6_load hs6_rip rfl (by simp [i12, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i12 s6 := ⟨_, rfl⟩
        have hs7_step := step_inc_reg_q s6 .rax 3 hs6_live
        have hs7_r' : X86.step i12 s6 = s7 := hs7_raw.symm
        dsimp only [i12] at hs7_r'; dsimp only at hs7_step; rw [hs7_r'] at hs7_step
        obtain ⟨hs7_live, hs7_mem_raw, hs7_rip_raw, hs7_df_raw, hs7_rax_raw, hs7_reg⟩ := hs7_step
        have hs7_rip : s7.rip = e.base + 47#64 := by rw [hs7_rip_raw, hs6_rip, BitVec.add_assoc]; congr 1
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem_raw, hs6_mem]
        have hs7_df : s7.flags.df = false := by rw [hs7_df_raw, hs6, hs5_df_raw]; exact hs4_df
        have hs7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs7_reg .r8 (by decide), hs6, hs5_reg .r8]; exact hs4_r8
        have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 (rem + 1) := by
          rw [hs7_reg .rcx (by decide), hs6, hs5_reg .rcx]; exact hs4_rcx
        have hs7_r9 : s7.regs.get .r9 = addr (validatorAddr m a idx) := by
          rw [hs7_reg .r9 (by decide), hs6, hs5_reg .r9]; exact hs4_r9
        have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (acc + 1) := by
          rw [hs7_rax_raw, hs6, hs5_reg .rax, hs4_rax, ← BitVec.ofNat_add]
        have hs7_rsi : s7.regs.get .rsi = addr a.config := by
          rw [hs7_reg .rsi (by decide), hs6, hs5_reg .rsi]; exact hs4_rsi
        have hs7_rdx : s7.regs.get .rdx = addr a.out := by
          rw [hs7_reg .rdx (by decide), hs6, hs5_reg .rdx]; exact hs4_rdx
        have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_reg .rsp (by decide)]; exact hs6_rsp
        have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs7_reg g hne, hs6, hs5_reg g]; exact hs4_cs g hg
        obtain ⟨sNext, sf, hsN_fold, hsN_run, hsN_acc, hsN_rsp_obs, hsf_eq, hsub_run,
          hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs,
          hsub_obs_rsp, hsub_acc⟩ :=
          run_tail s7 (acc + 1) hs7_live hs7_rip hs7_mem hs7_df hs7_r8 hs7_rcx hs7_r9 hs7_rax
            hs7_rsi hs7_rdx hs7_rsp hs7_cs hnextAcc
        have hli_eq : loopInstrs m a idx (rem + 1) =
            [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] ++ loopInstrs m a (idx + 1) rem := by
          simp [loopInstrs, h1, h2]
        have hla_eq : loopAccesses m a idx (rem + 1) =
            [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
             ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩] ++
            loopAccesses m a (idx + 1) rem := by
          simp [loopAccesses, h1]
        have hfold_head : ([i6, i7, i8, i9, i10, i11, i12] : List Instr).foldl (fun st i => X86.step i st) s = s7 := by
          rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
            List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
            List.foldl_cons, ← hs7_raw, List.foldl_nil]
        have hfold_body : ([i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] : List Instr).foldl
            (fun st i => X86.step i st) s = sNext := by
          rw [show [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] =
              [i6, i7, i8, i9, i10, i11, i12] ++ [i13, i14, i15] from rfl,
            List.foldl_append, hfold_head, ← hsN_fold]
        have hobs_head : observe s [i6, i7, i8, i9, i10, i11, i12] =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11), (s6, i12)] := by
          simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hobs_body : observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11), (s6, i12)] ++
            observe s7 [i13, i14, i15] := by
          rw [show [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] =
              [i6, i7, i8, i9, i10, i11, i12] ++ [i13, i14, i15] from rfl,
            observe_append, hfold_head, hobs_head]
        have hobs_full : observe s (loopInstrs m a idx (rem + 1)) =
            observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14, i15] ++
            observe sNext (loopInstrs m a (idx + 1) rem) := by
          rw [hli_eq, observe_append, hfold_body]
        have hrun_head : Run e.fetch s
            [(s.rip, i6), (s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12)] s7 :=
          .step hlive hf27 (hs1_raw ▸ .step hs1_live hf30 (hs2_raw ▸ .step hs2_live hf32
            (hs3_raw ▸ .step hs3_live hf36 (hs4_raw ▸ .step hs4_live hf38
              (hs5_raw ▸ .step hs5_live hf42 (hs6_raw ▸ .step hs6_live hf44 (hs7_raw ▸ .nil _)))))))
        refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx,
          hsf_rsp, hsf_cs, ?_, ?_⟩
        · rw [hli_eq, List.foldl_append, hfold_body, hsf_eq]
        · rw [hobs_full, List.map_append, hobs_body, List.map_append]
          exact Run.append (Run.append hrun_head hsN_run) hsub_run
        · intro z hz
          rw [hobs_full, List.mem_append] at hz
          rcases hz with hz | hz
          · rw [hobs_body, List.mem_append] at hz
            rcases hz with hz | hz
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hrsp
              · exact hs1_rsp
              · exact hs2_rsp
              · exact hs3_rsp
              · exact hs4_rsp
              · exact hs5_rsp
              · exact hs6_rsp
            · exact hsN_rsp_obs z hz
          · exact hsub_obs_rsp z hz
        · rw [hobs_full, hobs_body, accessList_append, accessList_append, hsN_acc, hsub_acc, hla_eq]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            accessOf, dataAccesses, operandAccess, i6, i7, i8, i9, i10, i11, i12, ha8, ha10]
          rfl
      · have hact_false : isActiveAt a.preset m a.state idx = false := by
          unfold isActiveAt
          exact decide_eq_false (fun h => h2 h.2)
        have hnextAcc : acc + activeCountRem a.preset m a.state (idx + 1) rem 0 = activeCount m a := by
          have hstep_rec : activeCountRem a.preset m a.state idx (rem + 1) 0 =
              activeCountRem a.preset m a.state (idx + 1) rem 0 := by
            simp [activeCountRem, hact_false]
          rw [hstep_rec] at hacc
          exact hacc
        have hcc11 : Cc.eval .ae s5.flags = true := by
          rw [hs5_ccae]; exact decide_eq_true (Nat.le_of_not_lt h2)
        have hcan47 : canonical (s5.rip + 2#64 + 0x03#64) = true := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact bytesLoaded_canonical_at hload0 47 (by rw [hsz]; decide)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 47#64 } := by
          rw [hs6_raw]; dsimp only [i11]
          rw [step_jcc .ae 0x03#64 (by simp [Live, hs5_live]) (fun _ => hcan47), hcc11]
          have h47 : s5.rip + BitVec.ofNat 64 2 + 0x03#64 = e.base + 47#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [ite_true, h47]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 47#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_df : s6.flags.df = false := by rw [hs6, hs5_df_raw]; exact hs4_df
        have hs6_r8 : s6.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs6, hs5_reg .r8]; exact hs4_r8
        have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (rem + 1) := by
          rw [hs6, hs5_reg .rcx]; exact hs4_rcx
        have hs6_r9 : s6.regs.get .r9 = addr (validatorAddr m a idx) := by
          rw [hs6, hs5_reg .r9]; exact hs4_r9
        have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 acc := by
          rw [hs6, hs5_reg .rax]; exact hs4_rax
        have hs6_rsi : s6.regs.get .rsi = addr a.config := by
          rw [hs6, hs5_reg .rsi]; exact hs4_rsi
        have hs6_rdx : s6.regs.get .rdx = addr a.out := by
          rw [hs6, hs5_reg .rdx]; exact hs4_rdx
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6]; exact hs5_rsp
        have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
          intro g hg; rw [hs6, hs5_reg g]; exact hs4_cs g hg
        obtain ⟨sNext, sf, hsN_fold, hsN_run, hsN_acc, hsN_rsp_obs, hsf_eq, hsub_run,
          hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs,
          hsub_obs_rsp, hsub_acc⟩ :=
          run_tail s6 acc hs6_live hs6_rip hs6_mem hs6_df hs6_r8 hs6_rcx hs6_r9 hs6_rax
            hs6_rsi hs6_rdx hs6_rsp hs6_cs hnextAcc
        have hli_eq : loopInstrs m a idx (rem + 1) =
            [i6, i7, i8, i9, i10, i11, i13, i14, i15] ++ loopInstrs m a (idx + 1) rem := by
          simp [loopInstrs, h1, h2]
        have hla_eq : loopAccesses m a idx (rem + 1) =
            [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
             ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩] ++
            loopAccesses m a (idx + 1) rem := by
          simp [loopAccesses, h1]
        have hfold_head : ([i6, i7, i8, i9, i10, i11] : List Instr).foldl (fun st i => X86.step i st) s = s6 := by
          rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
            List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
            List.foldl_nil]
        have hfold_body : ([i6, i7, i8, i9, i10, i11, i13, i14, i15] : List Instr).foldl
            (fun st i => X86.step i st) s = sNext := by
          rw [show [i6, i7, i8, i9, i10, i11, i13, i14, i15] =
              [i6, i7, i8, i9, i10, i11] ++ [i13, i14, i15] from rfl,
            List.foldl_append, hfold_head, ← hsN_fold]
        have hobs_head : observe s [i6, i7, i8, i9, i10, i11] =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11)] := by
          simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        have hobs_body : observe s [i6, i7, i8, i9, i10, i11, i13, i14, i15] =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11)] ++
            observe s6 [i13, i14, i15] := by
          rw [show [i6, i7, i8, i9, i10, i11, i13, i14, i15] =
              [i6, i7, i8, i9, i10, i11] ++ [i13, i14, i15] from rfl,
            observe_append, hfold_head, hobs_head]
        have hobs_full : observe s (loopInstrs m a idx (rem + 1)) =
            observe s [i6, i7, i8, i9, i10, i11, i13, i14, i15] ++
            observe sNext (loopInstrs m a (idx + 1) rem) := by
          rw [hli_eq, observe_append, hfold_body]
        have hrun_head : Run e.fetch s
            [(s.rip, i6), (s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11)] s6 :=
          .step hlive hf27 (hs1_raw ▸ .step hs1_live hf30 (hs2_raw ▸ .step hs2_live hf32
            (hs3_raw ▸ .step hs3_live hf36 (hs4_raw ▸ .step hs4_live hf38
              (hs5_raw ▸ .step hs5_live hf42 (hs6_raw ▸ .nil _))))))
        refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx,
          hsf_rsp, hsf_cs, ?_, ?_⟩
        · rw [hli_eq, List.foldl_append, hfold_body, hsf_eq]
        · rw [hobs_full, List.map_append, hobs_body, List.map_append]
          exact Run.append (Run.append hrun_head hsN_run) hsub_run
        · intro z hz
          rw [hobs_full, List.mem_append] at hz
          rcases hz with hz | hz
          · rw [hobs_body, List.mem_append] at hz
            rcases hz with hz | hz
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hrsp
              · exact hs1_rsp
              · exact hs2_rsp
              · exact hs3_rsp
              · exact hs4_rsp
              · exact hs5_rsp
            · exact hsN_rsp_obs z hz
          · exact hsub_obs_rsp z hz
        · rw [hobs_full, hobs_body, accessList_append, accessList_append, hsN_acc, hsub_acc, hla_eq]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            accessOf, dataAccesses, operandAccess, i6, i7, i8, i9, i10, i11, ha8, ha10]
          rfl
    · have hact_false : isActiveAt a.preset m a.state idx = false := by
        unfold isActiveAt
        exact decide_eq_false (fun h => h1 h.1)
      have hnextAcc : acc + activeCountRem a.preset m a.state (idx + 1) rem 0 = activeCount m a := by
        have hstep_rec : activeCountRem a.preset m a.state idx (rem + 1) 0 =
            activeCountRem a.preset m a.state (idx + 1) rem 0 := by
          simp [activeCountRem, hact_false]
        rw [hstep_rec] at hacc
        exact hacc
      have hcc9 : Cc.eval .a s3.flags = true := by
        rw [hs3_cca]; exact decide_eq_true (Nat.lt_of_not_le h1)
      have hcan47 : canonical (s3.rip + 2#64 + 0x09#64) = true := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 47 (by rw [hsz]; decide)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 47#64 } := by
        rw [hs4_raw]; dsimp only [i9]
        rw [step_jcc .a 0x09#64 (by simp [Live, hs3_live]) (fun _ => hcan47), hcc9]
        have h47 : s3.rip + BitVec.ofNat 64 2 + 0x09#64 = e.base + 47#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [ite_true, h47]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 47#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_df : s4.flags.df = false := by rw [hs4, hs3_df_raw, hs2, hs1]; exact hdf
      have hs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4, hs3_reg .r8, hs2, hs1]; exact hr8
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (rem + 1) := by
        rw [hs4, hs3_reg .rcx, hs2, hs1]; exact hrcx
      have hs4_r9 : s4.regs.get .r9 = addr (validatorAddr m a idx) := by
        rw [hs4, hs3_reg .r9, hs2, hs1]; exact hr9
      have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs4, hs3_reg .rax, hs2, hs1]; exact hrax
      have hs4_rsi : s4.regs.get .rsi = addr a.config := by
        rw [hs4, hs3_reg .rsi, hs2, hs1]; exact hrsi
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by
        rw [hs4, hs3_reg .rdx, hs2, hs1]; exact hrdx
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4]; exact hs3_rsp
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
        intro g hg; rw [hs4, hs3_reg g, hs2, hs1]; exact hcs g hg
      obtain ⟨sNext, sf, hsN_fold, hsN_run, hsN_acc, hsN_rsp_obs, hsf_eq, hsub_run,
        hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs,
        hsub_obs_rsp, hsub_acc⟩ :=
        run_tail s4 acc hs4_live hs4_rip hs4_mem hs4_df hs4_r8 hs4_rcx hs4_r9 hs4_rax
          hs4_rsi hs4_rdx hs4_rsp hs4_cs hnextAcc
      have hli_eq : loopInstrs m a idx (rem + 1) =
          [i6, i7, i8, i9, i13, i14, i15] ++ loopInstrs m a (idx + 1) rem := by
        simp [loopInstrs, h1]
      have hla_eq : loopAccesses m a idx (rem + 1) =
          [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩] ++
          loopAccesses m a (idx + 1) rem := by
        simp [loopAccesses, h1]
      have hfold_head : ([i6, i7, i8, i9] : List Instr).foldl (fun st i => X86.step i st) s = s4 := by
        rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
          List.foldl_cons, ← hs4_raw, List.foldl_nil]
      have hfold_body : ([i6, i7, i8, i9, i13, i14, i15] : List Instr).foldl
          (fun st i => X86.step i st) s = sNext := by
        rw [show [i6, i7, i8, i9, i13, i14, i15] = [i6, i7, i8, i9] ++ [i13, i14, i15] from rfl,
          List.foldl_append, hfold_head, ← hsN_fold]
      have hobs_head : observe s [i6, i7, i8, i9] =
          [(s, i6), (s1, i7), (s2, i8), (s3, i9)] := by
        simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
      have hobs_body : observe s [i6, i7, i8, i9, i13, i14, i15] =
          [(s, i6), (s1, i7), (s2, i8), (s3, i9)] ++ observe s4 [i13, i14, i15] := by
        rw [show [i6, i7, i8, i9, i13, i14, i15] = [i6, i7, i8, i9] ++ [i13, i14, i15] from rfl,
          observe_append, hfold_head, hobs_head]
      have hobs_full : observe s (loopInstrs m a idx (rem + 1)) =
          observe s [i6, i7, i8, i9, i13, i14, i15] ++
          observe sNext (loopInstrs m a (idx + 1) rem) := by
        rw [hli_eq, observe_append, hfold_body]
      have hrun_head : Run e.fetch s [(s.rip, i6), (s1.rip, i7), (s2.rip, i8), (s3.rip, i9)] s4 :=
        .step hlive hf27 (hs1_raw ▸ .step hs1_live hf30 (hs2_raw ▸ .step hs2_live hf32
          (hs3_raw ▸ .step hs3_live hf36 (hs4_raw ▸ .nil _))))
      refine ⟨sf, ?_, ?_, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax, hsf_rsi, hsf_rdx,
        hsf_rsp, hsf_cs, ?_, ?_⟩
      · rw [hli_eq, List.foldl_append, hfold_body, hsf_eq]
      · rw [hobs_full, List.map_append, hobs_body, List.map_append]
        exact Run.append (Run.append hrun_head hsN_run) hsub_run
      · intro z hz
        rw [hobs_full, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [hobs_body, List.mem_append] at hz
          rcases hz with hz | hz
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact hrsp
            · exact hs1_rsp
            · exact hs2_rsp
            · exact hs3_rsp
          · exact hsN_rsp_obs z hz
        · exact hsub_obs_rsp z hz
      · rw [hobs_full, hobs_body, accessList_append, accessList_append, hsN_acc, hsub_acc, hla_eq]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          accessOf, dataAccesses, operandAccess, i6, i7, i8, i9, ha8]
        rfl

/-! ### Epilogue Evaluation (`eval_epil`) -/

private theorem eval_epil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hts91 : e.textSize = 91)
    (s1 s2 s3 s4 s5 s6 sf : Cpu)
    (hpre_obs : observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] =
      [(e.cpu, i0), (s1, i1 a.preset), (s2, i2 a.preset), (s3, i3 a.preset), (s4, i4), (s5, i5)])
    (hpre_fold : ([i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] : List Instr).foldl
      (fun st i => X86.step i st) e.cpu = s6)
    (hpre_run : Run e.fetch e.cpu
      ((observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)) s6)
    (hpre_acc : accessList (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]) =
      [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
       ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩])
    (h1r : s1.regs.get .rsp = e.cpu.regs.get .rsp)
    (h2r : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (h3r : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (h4r : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (h5r : s5.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_eq : sf = (loopInstrs m a 0 (validatorsCount m a)).foldl (fun st i => X86.step i st) s6)
    (hloop_run : Run e.fetch s6
      ((observe s6 (loopInstrs m a 0 (validatorsCount m a))).map fun x => (x.1.rip, x.2)) sf)
    (hsf_live : sf.ms = none)
    (hsf_rip : sf.rip = e.base + 59#64)
    (hsf_mem : sf.mem = e.cpu.mem)
    (hsf_df : sf.flags.df = false)
    (hsf_rax : sf.regs.get .rax = BitVec.ofNat 64 (activeCount m a))
    (hsf_rsi : sf.regs.get .rsi = addr a.config)
    (hsf_rdx : sf.regs.get .rdx = addr a.out)
    (hsf_rsp : sf.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_cs : ∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g)
    (hloop_obs_rsp : ∀ z ∈ observe s6 (loopInstrs m a 0 (validatorsCount m a)),
      z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsf_acc : accessList (observe s6 (loopInstrs m a 0 (validatorsCount m a))) =
      loopAccesses m a 0 (validatorsCount m a)) :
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
  rcases hent with ⟨_, _, _, _, _, _, hcfg_fit, hq_pos, _, hout_fit, _⟩
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hsz := presetBytes_size a.preset
  have hload_sf : bytesLoaded (presetBytes a.preset) e.base sf.mem := by rw [hsf_mem]; exact hload0
  have hf59 : e.fetch sf = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf 59 i16
      hload_sf hsf_rip rfl (by simp [i16, hsz])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i16 sf := ⟨_, rfl⟩
  have hs7 : s7 = { sf with regs := sf.regs.set .r9 (addr a.out), rip := e.base + 62#64 } := by
    rw [hs7_raw]; dsimp only [i16]
    rw [step_mov_reg_reg_q sf .r9 .rdx 3 hsf_live, hsf_rdx, hsf_rip, BitVec.add_assoc]; congr 1
  have hs7_live : s7.ms = none := by rw [hs7]; exact hsf_live
  have hs7_rip : s7.rip = e.base + 62#64 := by rw [hs7]
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hsf_mem
  have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
  have hf62 : e.fetch s7 = some i17 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 62 i17
      hs7_load hs7_rip rfl (by simp [i17, hsz])
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i17 s7 := ⟨_, rfl⟩
  have hs8_step := step_xor_d_self s7 .rdx 2 hs7_live
  have hs8_r' : X86.step i17 s7 = s8 := hs8_raw.symm
  dsimp only [i17] at hs8_r'; dsimp only at hs8_step; rw [hs8_r'] at hs8_step
  obtain ⟨hs8_live, hs8_mem_raw, hs8_rip_raw, hs8_df_raw, hs8_rdx_raw, hs8_reg⟩ := hs8_step
  have hs8_rip : s8.rip = e.base + 64#64 := by rw [hs8_rip_raw, hs7_rip, BitVec.add_assoc]; congr 1
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem_raw, hs7_mem]
  have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
  have hf64 : e.fetch s8 = some i18 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 64 i18
      hs8_load hs8_rip rfl (by simp [i18, hsz])
  have ha18 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 churnLimitQuotientOffset }
      s8 (s8.rip + 7#64) = addr (a.config + churnLimitQuotientOffset) := by
    have hs8_rsi : s8.regs.get .rsi = addr a.config := by
      rw [hs8_reg .rsi (by decide), hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rsi
    simp [Ea.addr, Ea.offset, hs8_rsi, ← BitVec.ofNat_add]
  have hv18 : s8.mem.readSize .q (addr (a.config + churnLimitQuotientOffset)) =
      BitVec.ofNat 64 (churnLimitQuotient m a) := by
    rw [hs8_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_config_quotient a hcfg_fit)
  have hdiv_nz : s8.mem.readSize .q
      (Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 churnLimitQuotientOffset }
        s8 (s8.rip + 7#64)) ≠ 0#64 := by
    rw [ha18, hv18]
    intro hz
    have h0 := congrArg BitVec.toNat hz
    unfold churnLimitQuotient at *
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetValidatorChurnLimit.u64At_lt m _),
      show (0#64 : Val).toNat = 0 from rfl] at h0
    omega
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i18 s8 := ⟨_, rfl⟩
  have hs9_step := step_div_mem s8
    { base := some .rsi, disp := BitVec.ofNat 64 churnLimitQuotientOffset }
    hs8_live rfl hs8_rdx_raw hdiv_nz
  have hs9_r' : X86.step i18 s8 = s9 := hs9_raw.symm
  dsimp only [i18] at hs9_r'; dsimp only at hs9_step; rw [hs9_r'] at hs9_step
  obtain ⟨hs9_live, hs9_mem_raw, hs9_rip_raw, hs9_df_raw, hs9_rax_raw, hs9_reg⟩ := hs9_step
  have hs9_rip : s9.rip = e.base + 71#64 := by rw [hs9_rip_raw, hs8_rip, BitVec.add_assoc]; congr 1
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_mem_raw, hs8_mem]
  have hs9_load : bytesLoaded (presetBytes a.preset) e.base s9.mem := by rw [hs9_mem]; exact hload0
  have hs9_rax : s9.regs.get .rax =
      BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
    have hs8_rax : s8.regs.get .rax = BitVec.ofNat 64 (activeCount m a) := by
      rw [hs8_reg .rax (by decide), hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rax
    have hq_lt : churnLimitQuotient m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
    rw [hs9_rax_raw, ha18, hv18, hs8_rax, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (activeCount_lt m a), Nat.mod_eq_of_lt hq_lt]
  have hf71 : e.fetch s9 = some i19 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 71 i19
      hs9_load hs9_rip rfl (by simp [i19, hsz])
  have ha19 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 minPerEpochChurnLimitOffset }
      s9 (s9.rip + 7#64) = addr (a.config + minPerEpochChurnLimitOffset) := by
    have hs9_rsi : s9.regs.get .rsi = addr a.config := by
      rw [hs9_reg .rsi (by decide) (by decide), hs8_reg .rsi (by decide),
        hs7, regs_set_ne _ _ _ (by decide)]
      exact hsf_rsi
    simp [Ea.addr, Ea.offset, hs9_rsi, ← BitVec.ofNat_add]
  have hv19 : s9.mem.readSize .q (addr (a.config + minPerEpochChurnLimitOffset)) =
      BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
    rw [hs9_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_config_min a hcfg_fit)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i19 s9 := ⟨_, rfl⟩
  have hs10 : s10 = { s9 with
      regs := s9.regs.set .rcx (BitVec.ofNat 64 (minPerEpochChurnLimit m a)),
      rip := e.base + 78#64 } := by
    rw [hs10_raw]; dsimp only [i19]
    rw [step_mov_reg_mem_q s9 .rcx _ 7 hs9_live rfl, ha19, hv19, hs9_rip, BitVec.add_assoc]; congr 1
  have hs10_live : s10.ms = none := by rw [hs10]; exact hs9_live
  have hs10_rip : s10.rip = e.base + 78#64 := by rw [hs10]
  have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10]; exact hs9_mem
  have hs10_load : bytesLoaded (presetBytes a.preset) e.base s10.mem := by rw [hs10_mem]; exact hload0
  have hf78 : e.fetch s10 = some i20 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 78 i20
      hs10_load hs10_rip rfl (by simp [i20, hsz])
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i20 s10 := ⟨_, rfl⟩
  have hs11 : s11 = { s10 with
      flags := Flags.sub .q (s10.regs.get .rax) (s10.regs.get .rcx) s10.flags,
      rip := e.base + 81#64 } := by
    rw [hs11_raw]; dsimp only [i20]
    rw [step_cmp_reg_reg .q .rax .rcx (by simp [Live, hs10_live])]
    simp only [getReg_q, hs10_rip, BitVec.add_assoc]
    congr 1
  have hs11_live : s11.ms = none := by rw [hs11]; exact hs10_live
  have hs11_rip : s11.rip = e.base + 81#64 := by rw [hs11]
  have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11]; exact hs10_mem
  have hs11_load : bytesLoaded (presetBytes a.preset) e.base s11.mem := by rw [hs11_mem]; exact hload0
  have hf81 : e.fetch s11 = some i21 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s11 81 i21
      hs11_load hs11_rip rfl (by simp [i21, hsz])
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i21 s11 := ⟨_, rfl⟩
  have hs12_step := step_cmov_b_q s11 .rax .rcx 4 hs11_live
  have hs12_r' : X86.step i21 s11 = s12 := hs12_raw.symm
  dsimp only [i21] at hs12_r'; dsimp only at hs12_step; rw [hs12_r'] at hs12_step
  obtain ⟨hs12_live, hs12_mem_raw, hs12_rip_raw, hs12_df_raw, hs12_rax_raw, hs12_reg⟩ := hs12_step
  have hs12_rip : s12.rip = e.base + 85#64 := by rw [hs12_rip_raw, hs11_rip, BitVec.add_assoc]; congr 1
  have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_mem_raw, hs11_mem]
  have hs12_load : bytesLoaded (presetBytes a.preset) e.base s12.mem := by rw [hs12_mem]; exact hload0
  have hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    have hs10_rax : s10.regs.get .rax = BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
      rw [hs10, regs_set_ne _ _ _ (by decide)]; exact hs9_rax
    have hs10_rcx : s10.regs.get .rcx = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
      rw [hs10, regs_set_same]
    have hdiv_lt : activeCount m a / churnLimitQuotient m a < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (activeCount_lt m a)
    have hmin_lt : minPerEpochChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
    have hccb : Cc.eval .b s11.flags =
        decide (activeCount m a / churnLimitQuotient m a < minPerEpochChurnLimit m a) := by
      rw [hs11]; dsimp only
      rw [cc_b_cmp_q, hs10_rax, hs10_rcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hmin_lt]
    have hs11_rax : s11.regs.get .rax = BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
      rw [hs11]; exact hs10_rax
    have hs11_rcx : s11.regs.get .rcx = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
      rw [hs11]; exact hs10_rcx
    rw [hs12_rax_raw, hccb, hs11_rcx, hs11_rax]
    unfold expectedChurnLimit
    by_cases hlt : activeCount m a / churnLimitQuotient m a < minPerEpochChurnLimit m a
    · simp [hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.max_eq_right (Nat.le_of_not_lt hlt)]
  have hf85 : e.fetch s12 = some i22 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s12 85 i22
      hs12_load hs12_rip rfl (by simp [i22, hsz])
  have ha22 : Ea.addr { base := some .r9 } s12 (s12.rip + 3#64) = addr a.out := by
    have hs12_r9 : s12.regs.get .r9 = addr a.out := by
      rw [hs12_reg .r9 (by decide), hs11, hs10, regs_set_ne _ _ _ (by decide),
        hs9_reg .r9 (by decide) (by decide), hs8_reg .r9 (by decide), hs7, regs_set_same]
    simp [Ea.addr, Ea.offset, hs12_r9]
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i22 s12 := ⟨_, rfl⟩
  have hs13 : s13 = { s12 with
      mem := e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)),
      rip := e.base + 88#64 } := by
    rw [hs13_raw]; dsimp only [i22]
    rw [step_mov_mem_reg_q s12 _ .rax 3 hs12_live rfl, ha22, hs12_rax, hs12_mem, hs12_rip, BitVec.add_assoc]
    congr 1
  have hs13_live : s13.ms = none := by rw [hs13]; exact hs12_live
  have hs13_rip : s13.rip = e.base + 88#64 := by rw [hs13]
  have hdisj_out : ∀ p, Within a.out 8 p → ¬(p - e.base).toNat < (presetBytes a.preset).size := by
    intro p hp hc
    exact hadm.dataApart p hp (by rw [code, hts91]; simpa [presetBytes_size a.preset] using hc)
  have hs13_load : bytesLoaded (presetBytes a.preset) e.base s13.mem := by
    rw [hs13]; exact bytesLoaded_of_writeSize_q hload0 hout_fit hdisj_out
  have hf88 : e.fetch s13 = some i23 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s13 88 i23
      hs13_load hs13_rip rfl (by simp [i23, hsz])
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i23 s13 := ⟨_, rfl⟩
  have hs14_step := step_xor_d_self s13 .rax 2 hs13_live
  have hs14_r' : X86.step i23 s13 = s14 := hs14_raw.symm
  dsimp only [i23] at hs14_r'; dsimp only at hs14_step; rw [hs14_r'] at hs14_step
  obtain ⟨hs14_live, hs14_mem_raw, hs14_rip_raw, hs14_df_raw, hs14_rax_raw, hs14_reg⟩ := hs14_step
  have hs14_rip : s14.rip = e.base + 90#64 := by rw [hs14_rip_raw, hs13_rip, BitVec.add_assoc]; congr 1
  have hs14_mem : s14.mem = s13.mem := hs14_mem_raw
  have hs14_load : bytesLoaded (presetBytes a.preset) e.base s14.mem := by rw [hs14_mem]; exact hs13_load
  have hf90 : e.fetch s14 = some i24 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s14 90 i24
      hs14_load hs14_rip rfl (by simp [i24, hsz])
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7, regs_set_ne _ _ _ (by decide)]; exact hsf_rsp
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_reg .rsp (by decide)]; exact hs7_rsp
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs9_reg .rsp (by decide) (by decide)]; exact hs8_rsp
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs10, regs_set_ne _ _ _ (by decide)]; exact hs9_rsp
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11]; exact hs10_rsp
  have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs12_reg .rsp (by decide)]; exact hs11_rsp
  have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13]; exact hs12_rsp
  have hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs14_reg .rsp (by decide)]; exact hs13_rsp
  have hret_addr_eq : s14.mem.readSize .q (s14.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs14_mem, hs13, hs14_rsp]
    apply readSize_eq_of_agree
    intro j hj
    have hdisj_stk : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        stack_slot_of_add (by simpa [spec, GetValidatorChurnLimit.spec] using hbound) hadm.stackFits hj
      exact (hadm.stackApart _ hstk).2.2
    exact writeSize_q_unchanged e.cpu.mem a.out _ hout_fit _ hdisj_stk
  have hcan_ret : canonical (s14.mem.readSize .q (s14.regs.get .rsp)) = true := by
    rw [hret_addr_eq]; exact hadm.returnCanonical
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step i24 s14 := ⟨_, rfl⟩
  have hs15 : s15 = { s14.setReg .q .rsp (s14.regs.get .rsp + 8) with
      rip := s14.mem.readSize .q (s14.regs.get .rsp) } := by
    rw [hs15_raw]; dsimp only [i24]
    exact step_ret_taken (by simp [Live, hs14_live]) (by simpa [Cpu.readMem] using hcan_ret)
  have hs15_live : s15.ms = none := by rw [hs15]; exact hs14_live
  have hs15_mem : ∀ p, s15.mem.read p =
      (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a))).read p := by
    intro p; rw [hs15]; dsimp only [Cpu.setReg]; rw [hs14_mem, hs13]
  have hs15_rip : s15.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs15]; dsimp only; exact hret_addr_eq
  have hs15_df : s15.flags.df = e.cpu.flags.df := by
    have h11_df : s11.flags.df = s10.flags.df := by rw [hs11]; rfl
    rw [hs15]; dsimp only [Cpu.setReg]
    rw [hs14_df_raw, hs13, hs12_df_raw, h11_df, hs10, hs9_df_raw, hs8_df_raw, hs7, hsf_df]
    exact hadm.direction.symm
  have hs15_rax : s15.regs.get .rax = 0#64 := by
    rw [hs15]; dsimp only [Cpu.setReg]
    rw [regs_set_ne _ _ _ (by decide), hs14_rax_raw]
  have hs15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
    rw [hs15]; simp only [Cpu.setReg, Value.writeView_q, regs_set_same, hs14_rsp]; simp
  have hs15_cs : ∀ g ∈ sysvCalleeSaved, s15.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r9 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    rw [hs15]; dsimp only [Cpu.setReg]
    rw [regs_set_ne _ _ _ hne.1.symm, hs14_reg g hne.2.1, hs13,
      hs12_reg g hne.2.1, hs11, hs10, regs_set_ne _ _ _ hne.2.2.1.symm,
      hs9_reg g hne.2.1 hne.2.2.2.1, hs8_reg g hne.2.2.2.1,
      hs7, regs_set_ne _ _ _ hne.2.2.2.2.symm]
    exact hsf_cs g hg
  let preTrace := (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)
  let loopTrace := (observe s6 (loopInstrs m a 0 (validatorsCount m a))).map fun x => (x.1.rip, x.2)
  let tailInstrs := [i16, i17, i18, i19, i20, i21, i22, i23, i24]
  let tailTrace := (observe sf tailInstrs).map fun x => (x.1.rip, x.2)
  have htail_obs : observe sf tailInstrs =
      [(sf, i16), (s7, i17), (s8, i18), (s9, i19), (s10, i20), (s11, i21), (s12, i22), (s13, i23), (s14, i24)] := by
    simp only [tailInstrs, observe, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw,
      ← hs12_raw, ← hs13_raw, ← hs14_raw]
  have htail_run : Run e.fetch sf tailTrace s15 := by
    dsimp only [tailTrace]
    rw [htail_obs]
    exact .step hsf_live hf59 (hs7_raw ▸ .step hs7_live hf62 (hs8_raw ▸ .step hs8_live hf64
      (hs9_raw ▸ .step hs9_live hf71 (hs10_raw ▸ .step hs10_live hf78
        (hs11_raw ▸ .step hs11_live hf81 (hs12_raw ▸ .step hs12_live hf85
          (hs13_raw ▸ .step hs13_live hf88 (hs14_raw ▸ .step hs14_live hf90 (hs15_raw ▸ .nil _)))))))))
  have hrun_full : Run e.fetch e.cpu (preTrace ++ loopTrace ++ tailTrace) s15 :=
    Run.append (Run.append hpre_run hloop_run) htail_run
  have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++
      [(sf.rip, i16), (s7.rip, i17), (s8.rip, i18), (s9.rip, i19), (s10.rip, i20), (s11.rip, i21),
       (s12.rip, i22), (s13.rip, i23)],
      isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [hpre_obs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall, isReturn, i0, i1, i2, i3, i4, i5]
    · have h := loopInstrs_no_call_ret m a (validatorsCount m a) 0 x.2 (observe_mem_snd hx)
      exact ⟨h.2, h.1⟩
    · exact ⟨by simp [isCall, i16], by simp [isReturn, i16]⟩
    · exact ⟨by simp [isCall, i17], by simp [isReturn, i17]⟩
    · exact ⟨by simp [isCall, i18], by simp [isReturn, i18]⟩
    · exact ⟨by simp [isCall, i19], by simp [isReturn, i19]⟩
    · exact ⟨by simp [isCall, i20], by simp [isReturn, i20]⟩
    · exact ⟨by simp [isCall, i21], by simp [isReturn, i21]⟩
    · exact ⟨by simp [isCall, i22], by simp [isReturn, i22]⟩
    · exact ⟨by simp [isCall, i23], by simp [isReturn, i23]⟩
  have htail_trace_eq : tailTrace =
      [(sf.rip, i16), (s7.rip, i17), (s8.rip, i18), (s9.rip, i19), (s10.rip, i20), (s11.rip, i21),
       (s12.rip, i22), (s13.rip, i23)] ++ [(s14.rip, i24)] := by
    simp [tailTrace, htail_obs]
  have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
    rw [htail_trace_eq, ← List.append_assoc]
    exact closes_append_ret hnc_pre (by simp [isReturn, i24])
  have hobs_full : observe e.cpu (fullInstrs m a) =
      observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] ++
      observe s6 (loopInstrs m a 0 (validatorsCount m a)) ++
      observe sf tailInstrs := by
    simp only [fullInstrs, tailInstrs]
    rw [observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, ← hsf_eq]
  have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
    simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
    rw [observe_map_snd, observe_map_snd, observe_map_snd]
    rfl
  have hacc_tail : accessList (observe sf tailInstrs) =
      [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩,
       ⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    rw [htail_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      accessOf, dataAccesses, operandAccess, i16, i17, i18, i19, i20, i21, i22, i23, i24,
      ha18, ha19, ha22, hs14_rsp]
    rfl
  have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
      fullAccesses m a (e.cpu.regs.get .rsp) := by
    rw [hobs_full, accessList_append, accessList_append, hpre_acc, hsf_acc, hacc_tail]
    rfl
  have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
    intro y hy
    rw [hobs_full, List.mem_append, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · have hy' := observe_mem_snd hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with h | h | h | h | h | h <;>
        simp [h, isCall, i0, i1, i2, i3, i4, i5]
    · exact (loopInstrs_no_call_ret m a (validatorsCount m a) 0 y.snd (observe_mem_snd hy)).2
    · have hy' := observe_mem_snd hy
      simp only [tailInstrs, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with h | h | h | h | h | h | h | h | h <;>
        simp [h, isCall, i16, i17, i18, i19, i20, i21, i22, i23, i24]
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
    · rw [htail_obs] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsf_rsp
      · exact hs7_rsp
      · exact hs8_rsp
      · exact hs9_rsp
      · exact hs10_rsp
      · exact hs11_rsp
      · exact hs12_rsp
      · exact hs13_rsp
      · exact hs14_rsp
  exact eval_pkg e m a hent_orig hadm hbound s15 (preTrace ++ loopTrace ++ tailTrace)
    hrun_full hcloses hmap_full hacc_full hnocall hobs_rsp hs15_live hs15_mem hs15_rip
    hs15_df hs15_rax hs15_rsp hs15_cs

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
  rcases hent with ⟨_, hstate_fit, _, _, hpart_fit, _⟩
  rcases hvm with ⟨v, hv, hvp, hts, hfetch, hload_eq, hentry0, _⟩
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv hvp
  rw [hvb] at hts hfetch hload_eq
  rw [hvp] at hfetch
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rwa [hload_eq] at hl
  have hts91 : e.textSize = 91 := hts.trans (presetBytes_size a.preset)
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  obtain ⟨s1, s2, s3, s4, s5, s6, _, _, _, _, _, _, hpre_run, hpre_obs, hpre_fold, hpre_acc,
    hs6_live, hs6_rip, hs6_mem, hs6_df, hs6_r8, hs6_rcx, hs6_r9, hs6_rax, hs6_rsi, hs6_rdx,
    hs6_rsp, hs6_cs, h1r, h2r, h3r, h4r, h5r⟩ := eval_pre e m a hstate_fit hadm hfetch hload0 hentry0
  have hloop := loop_eval e m a hfetch hload0 hmem0 hpart_fit
    (validatorsCount m a) 0 0 s6 (Nat.zero_add _) (Nat.zero_add _) hs6_live hs6_rip hs6_mem hs6_df
    hs6_r8 hs6_rcx hs6_r9 hs6_rax hs6_rsi hs6_rdx hs6_rsp hs6_cs
  rcases hloop with ⟨sf, hsf_eq, hloop_run, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax,
    hsf_rsi, hsf_rdx, hsf_rsp, hsf_cs, hloop_obs_rsp, hsf_acc⟩
  exact eval_epil e m a hent_orig hadm hbound hfetch hload0 hts91
    s1 s2 s3 s4 s5 s6 sf hpre_obs hpre_fold hpre_run hpre_acc h1r h2r h3r h4r h5r
    hsf_eq hloop_run hsf_live hsf_rip hsf_mem hsf_df hsf_rax hsf_rsi hsf_rdx hsf_rsp hsf_cs
    hloop_obs_rsp hsf_acc

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩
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
  have hslot_eq : stateSlotAt m₁ a.state = stateSlotAt m₂ a.state := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (slot_offset_fits a.preset) j hj))
      (fun h => h)
  have hcur_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    simp [currentEpoch, currentEpochAt, hslot_eq]
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (validators_offset_fits a.preset) j hj))
      (fun h => h)
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (validators_count_offset_fits a.preset) j hj))
      (fun h => h)
  have hva_eq : ∀ i, validatorAddr m₁ a i = validatorAddr m₂ a i := by
    intro i
    simp only [validatorAddr, validatorAddrAt]
    rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
  have hact_eq : ∀ i < validatorsCount m₁ a,
      validatorActivationEpoch m₁ a i = validatorActivationEpoch m₂ a i := by
    intro i hi
    unfold validatorActivationEpoch validatorActivationEpochAt
    have hva : validatorAddrAt a.preset m₂ a.state i = validatorAddrAt a.preset m₁ a.state i := by
      simpa [validatorAddr] using (hva_eq i).symm
    rw [hva]
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_validator_field_add m₁ a hfit_part hi (by decide) j hj))) (fun h => h)
  have hex_eq : ∀ i < validatorsCount m₁ a,
      validatorExitEpoch m₁ a i = validatorExitEpoch m₂ a i := by
    intro i hi
    unfold validatorExitEpoch validatorExitEpochAt
    have hva : validatorAddrAt a.preset m₂ a.state i = validatorAddrAt a.preset m₁ a.state i := by
      simpa [validatorAddr] using (hva_eq i).symm
    rw [hva]
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_validator_field_add m₁ a hfit_part hi (by decide) j hj))) (fun h => h)
  have hla_eq : ∀ rem idx, idx + rem ≤ validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      have hi : idx < validatorsCount m₁ a := by omega
      simp only [loopAccesses, hact_eq idx hi, hcur_eq, hva_eq idx]
      rw [ih (idx + 1) (by omega)]
  have hli_eq : ∀ rem idx, idx + rem ≤ validatorsCount m₁ a →
      loopInstrs m₁ a idx rem = loopInstrs m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      have hi : idx < validatorsCount m₁ a := by omega
      simp only [loopInstrs, hact_eq idx hi, hex_eq idx hi, hcur_eq]
      rw [ih (idx + 1) (by omega)]
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  have hfa_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    simp only [fullAccesses, hvc_eq, hrsp]
    rw [← hvc_eq, hla_eq (validatorsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))]
  have hfi_eq : fullInstrs m₁ a = fullInstrs m₂ a := by
    simp only [fullInstrs, hvc_eq]
    rw [← hvc_eq, hli_eq (validatorsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))]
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
    hfa_eq, hfi_eq]
  refine ⟨List.filter_congr fun p _ => hpred_eq p, List.filter_congr fun p _ => hpred_eq p,
    rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem1 : Mem := mem0.writeSize .q (addr (a.state + validatorsOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let mem : Mem := mem1.writeSize .q (addr (a.config + churnLimitQuotientOffset)) 1#64
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.config)).set .rdx (addr a.out)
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
    have hsz : bytes1.size = 91 := by decide
    change p.toNat - 0x10000 < bytes1.size at hc
    omega
  have hload1 : bytesLoaded bytes1 base mem1 :=
    bytesLoaded_of_writeSize_q hload0 (by unfold Fits a validatorsOffset; decide) hdisj_part_code
  have hdisj_cfg_code : ∀ p, Within (a.config + churnLimitQuotientOffset) 8 p →
      ¬(p - base).toNat < bytes1.size := by
    intro p hp hc
    unfold Within a churnLimitQuotientOffset at hp
    have hp1 : 0x2000a0 ≤ p.toNat := hp.1
    have hp2 : p.toNat < 0x2000a8 := hp.2
    have hle : base.toNat ≤ p.toNat := by change 0x10000 ≤ p.toNat; omega
    rw [BitVec.toNat_sub_of_le hle] at hc
    have hsz : bytes1.size = 91 := by decide
    change p.toNat - 0x10000 < bytes1.size at hc
    omega
  have hload : bytesLoaded bytes1 base mem :=
    bytesLoaded_of_writeSize_q hload1 (by unfold Fits a churnLimitQuotientOffset; decide) hdisj_cfg_code
  have hv : Variant.mk none .minimal (some .phase0) 1 ∈ variants := by simp [variants]
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmk_outside : ∀ p : Val, (∀ k : Fin bytes1.size, base + BitVec.ofNat 64 k.val ≠ p) →
      mem0.read p = 0#8 := by
    intro p hp
    unfold mem0 mkCodeMem Mem.read
    have hnone : ((List.finRange bytes1.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes1[i.val].toNat)).find? (fun x => x.1 == p) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_map, List.mem_finRange] at hx
      rcases hx with ⟨k, _, rfl⟩
      simp [hp k]
    rw [hnone]
    rfl
  have hnw_q : ∀ p, Within (a.state + validatorsCountOffset .minimal) 8 p →
      ¬Within (a.config + churnLimitQuotientOffset) 8 p := by
    intro p h1 h2
    dsimp only [Within, a, validatorsCountOffset, validatorsOffset, churnLimitQuotientOffset] at h1 h2
    omega
  have hnw_part_q : ∀ p, Within (a.state + validatorsOffset .minimal) 8 p →
      ¬Within (a.config + churnLimitQuotientOffset) 8 p := by
    intro p h1 h2
    dsimp only [Within, a, validatorsOffset, churnLimitQuotientOffset] at h1 h2
    omega
  have hpart_off : validatorsPartOffset m a = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt m mem
    have hread : ∀ j < 8, mem.read (addr (a.state + validatorsOffset .minimal) + BitVec.ofNat 64 j) =
        mem1.read (addr (a.state + validatorsOffset .minimal) + BitVec.ofNat 64 j) := by
      intro j hj
      have hw := within_of_add (by unfold Fits a validatorsOffset; decide : Fits (a.state + validatorsOffset .minimal) 8) hj
      have hk : a.state + validatorsOffset .minimal + j < 2 ^ 64 := by
        dsimp only [a, validatorsOffset]; omega
      rw [addr_add_nat _ j hk] at hw ⊢
      exact writeSize_q_unchanged mem1 (a.config + churnLimitQuotientOffset) 1#64
        (by unfold Fits a churnLimitQuotientOffset; decide) _ (hnw_part_q _ hw)
    have hread_m1 : readLE (fun p => mem1.read p) (a.state + validatorsOffset .minimal) 8 =
        beaconStateMinBytes .minimal := by
      unfold mem1
      change readLE (mem0.writeN (addr (a.state + validatorsOffset .minimal))
        (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) 8).read
        (a.state + validatorsOffset .minimal) 8 = beaconStateMinBytes .minimal
      rw [readLE_write8 mem0 _ _ (by unfold Fits a validatorsOffset; decide), BitVec.toNat_ofNat]
      decide
    have hm_eq := readLE_eq_of_agree (fun p => mem.read p) (fun p => mem1.read p)
      (a.state + validatorsOffset .minimal) 8 (fun j hj => by
        have hk : a.state + validatorsOffset .minimal + j < 2 ^ 64 := by
          dsimp only [a, validatorsOffset]; omega
        rw [← addr_add_nat _ j hk]
        exact hread j hj)
    change readLE (fun p => mem.read p) (a.state + validatorsOffset .minimal) 8 = _
    rw [hm_eq, hread_m1]
  have hpart_cnt : validatorsCount m a = 0 := by
    unfold validatorsCount validatorsCountAt m mem
    have hagree0 : ∀ j < 8, mem.read (addr (a.state + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      have hfit_vc : Fits (a.state + validatorsCountOffset .minimal) 8 := by
        unfold Fits a validatorsCountOffset validatorsOffset; decide
      have hw : Within (a.state + validatorsCountOffset .minimal) 8
          (addr (a.state + validatorsCountOffset .minimal + j)) := by
        have hk : a.state + validatorsCountOffset .minimal + j < 2 ^ 64 := by
          unfold Fits at hfit_vc; omega
        have hw0 := within_of_add hfit_vc hj
        rwa [addr_add_nat _ j hk] at hw0
      rw [writeSize_q_unchanged mem1 (a.config + churnLimitQuotientOffset) 1#64
        (by unfold Fits a churnLimitQuotientOffset; decide) _ (hnw_q _ hw)]
      have hnw_po : ¬Within (a.state + validatorsOffset .minimal) 8
          (addr (a.state + validatorsCountOffset .minimal + j)) := by
        intro h1
        dsimp only [Within, a, validatorsCountOffset, validatorsOffset] at h1 hw
        omega
      rw [writeSize_q_unchanged mem0 (a.state + validatorsOffset .minimal)
        (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
        (by unfold Fits a validatorsOffset; decide) _ hnw_po]
      apply hmk_outside
      intro k hk
      have heq := congrArg BitVec.toNat hk
      have hsz : bytes1.size = 91 := by decide
      have hk_lt : k.val < 91 := hsz ▸ k.isLt
      have h1 : (base + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
        change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have h2 : (addr (a.state + validatorsCountOffset .minimal + j)).toNat =
          a.state + validatorsCountOffset .minimal + j := by
        unfold addr
        dsimp only [a, validatorsCountOffset, validatorsOffset]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at heq
      dsimp only [a, validatorsCountOffset, validatorsOffset] at heq
      omega
    have h0 : readLE (fun _ => 0#8) (a.state + validatorsCountOffset .minimal) 8 = 0 := by decide
    have hagree := readLE_eq_of_agree (fun p => mem.read p) (fun _ => 0#8)
      (a.state + validatorsCountOffset .minimal) 8 hagree0
    change readLE (fun p => mem.read p) (a.state + validatorsCountOffset .minimal) 8 = 0
    rw [hagree, h0]
  have hquot_val : churnLimitQuotient m a = 1 := by
    unfold churnLimitQuotient m mem
    change readLE (mem1.writeN (addr (a.config + churnLimitQuotientOffset)) 1#64 8).read
      (a.config + churnLimitQuotientOffset) 8 = 1
    rw [readLE_write8 mem1 _ _ (by unfold Fits a churnLimitQuotientOffset; decide), BitVec.toNat_ofNat]
  have hstk_range : ∀ p, stack e p → 0x20008 ≤ p.toNat ∧ p.toNat < 0x20010 := by
    intro p hp
    have hp' : (p - 0x20008#64).toNat < 8 := by
      simpa [stack, stackLow, e, cpu, regs, rsp] using hp
    have hsum : (0x20008#64 : Val).toNat + (p - 0x20008#64).toNat < 2 ^ 64 := by
      change 0x20008 + (p - 0x20008#64).toNat < 2 ^ 64; omega
    have heq : p = 0x20008#64 + (p - 0x20008#64) := by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hto := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
    change p.toNat = 0x20008 + (p - 0x20008#64).toNat at hto
    omega
  have hcode_range : ∀ p, code e p → 0x10000 ≤ p.toNat ∧ p.toNat < 0x1005b := by
    intro p hc
    have hc' : (p - 0x10000#64).toNat < 91 := by
      have hsz : bytes1.size = 91 := by decide
      simpa [code, e, base, hsz] using hc
    have hsum : (0x10000#64 : Val).toNat + (p - 0x10000#64).toNat < 2 ^ 64 := by
      change 0x10000 + (p - 0x10000#64).toNat < 2 ^ 64; omega
    have heq : p = 0x10000#64 + (p - 0x10000#64) := by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hto := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
    change p.toNat = 0x10000 + (p - 0x10000#64).toNat at hto
    omega
  have hent : spec.entry m a := by
    refine ⟨by unfold a; decide, by unfold Fits a beaconStateMinBytes; decide,
      ?_, ?_, ?_, by unfold a; decide, by unfold Fits a configSize; decide,
      ?_, by unfold a; decide, by unfold Fits a; decide,
      ?_, ?_, ?_⟩
    · rw [hpart_off]; unfold beaconStateMinBytes; decide
    · rw [hpart_off]; exact Nat.le_refl _
    · rw [hpart_off, hpart_cnt]; unfold Fits a beaconStateMinBytes; decide
    · rw [hquot_val]; decide
    · dsimp only [Apart, a, beaconStateMinBytes]; omega
    · rw [hpart_off, hpart_cnt]; dsimp only [Apart, a, beaconStateMinBytes, validatorMemBytes]; omega
    · dsimp only [Apart, a, configSize]; omega
  have hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m :=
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
        have hr : mem.readSize .q rsp = mem0.readSize .q rsp := by
          apply readSize_eq_of_agree
          intro j hj
          have hnw1 : ¬Within (a.config + churnLimitQuotientOffset) 8 (rsp + BitVec.ofNat 64 j) := by
            intro hw; dsimp only [Within, a, churnLimitQuotientOffset] at hw
            have hto : (rsp + BitVec.ofNat 64 j).toNat = 0x20008 + j := by
              change (0x20008#64 + BitVec.ofNat 64 j).toNat = _
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              omega
            omega
          have hnw0 : ¬Within (a.state + validatorsOffset .minimal) 8 (rsp + BitVec.ofNat 64 j) := by
            intro hw; dsimp only [Within, a, validatorsOffset] at hw
            have hto : (rsp + BitVec.ofNat 64 j).toNat = 0x20008 + j := by
              change (0x20008#64 + BitVec.ofNat 64 j).toNat = _
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              omega
            omega
          dsimp only [mem, mem1]
          rw [writeSize_q_unchanged mem1 _ _ (by unfold Fits a churnLimitQuotientOffset; decide) _ hnw1,
            writeSize_q_unchanged mem0 _ _ (by unfold Fits a validatorsOffset; decide) _ hnw0]
        have hr0_bytes : ∀ j < 8, mem0.read (rsp + BitVec.ofNat 64 j) = 0#8 := by
          intro j hj
          apply hmk_outside
          intro k hk
          have heq := congrArg BitVec.toNat hk
          have hsz : bytes1.size = 91 := by decide
          have hk_lt : k.val < 91 := hsz ▸ k.isLt
          have h1 : (base + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
            change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          have h2 : (rsp + BitVec.ofNat 64 j).toNat = 0x20008 + j := by
            change (0x20008#64 + BitVec.ofNat 64 j).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          rw [h1, h2] at heq; omega
        have hr0 : mem0.readSize .q rsp = ({ bytes := [] } : Mem).readSize .q rsp := by
          apply readSize_eq_of_agree
          intro j hj
          exact hr0_bytes j hj
        have hcan0 : canonical (({ bytes := [] } : Mem).readSize .q rsp) = true := by decide
        change canonical (mem.readSize .q rsp) = true
        rw [hr, hr0]; exact hcan0
      stackApart := fun p hp => by
        have hpr := hstk_range p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hc; have := hcode_range p hc; omega
        · dsimp only [spec, GetValidatorChurnLimit.spec, readable]
          rw [hpart_off, hpart_cnt]
          dsimp only [Within, a, beaconStateMinBytes, configSize]
          omega
        · dsimp only [spec, GetValidatorChurnLimit.spec, writable]
          dsimp only [Within, a]
          omega
      dataApart := fun p hw hc => by
        have := hcode_range p hc
        dsimp only [spec, GetValidatorChurnLimit.spec, writable] at hw
        dsimp only [Within, a] at hw
        omega
      codePerm := fun _ hc => ⟨trivial, hc⟩
      stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
      readPerm := fun _ _ => trivial
      writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }
  exact ⟨e, m, a, hent, ⟨⟨⟨_, hv, himg⟩, hadm, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩

end Lantern.X86_64.lantern_get_validator_churn_limit
