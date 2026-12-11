import LanternReference.GetIndexForNewBuilder
import LanternModels.X86_64.lantern_get_index_for_new_builderImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_index_for_new_builder` (`fork` object, 60 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_index_for_new_builder

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_index_for_new_builder
open Lantern.Reference
open Lantern.Reference.GetIndexForNewBuilder
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetIndexForNewBuilder.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  11 + 9 * buildersCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 60 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 beaconStateSlotOffset }), 4⟩
private def i1 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i3 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private def i4 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i6 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def i7 : Instr := ⟨.jcc .ae 0x16#64, 2⟩
private def i8 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rdx, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }) (.reg .r8), 4⟩
private def i9 : Instr := ⟨.jcc .a 0x07#64, 2⟩
private def i10 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rdx, disp := BitVec.ofNat 64 builderBalanceOffset }) (.imm 0#64), 5⟩
private def i11 : Instr := ⟨.jcc .e 0x09#64, 2⟩
private def i12 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm (BitVec.ofNat 64 builderMemBytes)), 4⟩
private def i13 : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def i14 : Instr := ⟨.jmp (.rel 0xffffffffffffffe5#64), 2⟩
private def i15 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i16 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i17 : Instr := ⟨.ret, 1⟩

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
  | 0x2b => some i11
  | 0x2d => some i12
  | 0x31 => some i13
  | 0x34 => some i14
  | 0x36 => some i15
  | 0x39 => some i16
  | 0x3b => some i17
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

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem fits_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + beaconStateSlotOffset) 8 := by
  unfold Fits at hfit ⊢
  have := slot_offset_fits a.preset
  omega

private theorem fits_builders_off (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := builders_offset_fits a.preset
  omega

private theorem fits_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := builders_count_offset_fits a.preset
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

private theorem within_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {idx off : Nat} (hidx : idx < buildersCount m a) (hoff : off + 8 ≤ builderMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a idx + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  have hmul : builderMemBytes * idx + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    have : idx + 1 ≤ buildersCount m a := hidx
    calc builderMemBytes * idx + builderMemBytes
        = builderMemBytes * idx + builderMemBytes * 1 := by rw [Nat.mul_one]
      _ = builderMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
  have h96 : builderMemBytes = 96 := rfl
  have hlt_base : builderAddr m a idx + off + j < 2 ^ 64 := by
    unfold builderAddr; omega
  have hadd : addr (builderAddr m a idx + off) + BitVec.ofNat 64 j =
      addr (builderAddr m a idx + off + j) :=
    addr_add_nat _ j hlt_base
  rw [hadd]
  simp only [Within, BitVec.toNat_ofNat, builderAddr]
  omega

private theorem within_builder_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {idx off : Nat} (hidx : idx < buildersCount m a) (hoff : off + 8 ≤ builderMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a idx + off + j)) := by
  have hw := within_builder_field m a hfit hidx hoff j hj
  unfold Fits at hfit
  have hmul : builderMemBytes * idx + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    have : idx + 1 ≤ buildersCount m a := hidx
    calc builderMemBytes * idx + builderMemBytes
        = builderMemBytes * idx + builderMemBytes * 1 := by rw [Nat.mul_one]
      _ = builderMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ this
  have h96 : builderMemBytes = 96 := rfl
  have hlt_base : builderAddr m a idx + off + j < 2 ^ 64 := by
    unfold builderAddr; omega
  rwa [addr_add_nat _ j hlt_base] at hw

private theorem within_state_field_add (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  have hw := within_state_field a hfit hoff j hj
  have hlt : a.state + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rwa [addr_add_nat _ j hlt] at hw

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hle : ∀ w ≤ 8, ∀ off, (∀ j < w, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hb : byteAt m₁ (b + off) = byteAt m₂ (b + off) := by simp [byteAt, h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
      simp only [readLE, hb, Nat.add_assoc] at hrest ⊢
      rw [hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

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
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q r) (Value.trunc .q v) s.flags)).setReg .q r
        (Flags.addResult .q (s.getReg .q r) (Value.trunc .q v))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, getReg_q, Flags.addResult]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ _ _ hg.symm]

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

private theorem step_cmp_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.mem ea) (.reg r), len⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
          (s.regs.get r) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, hlock, Cpu.readOperand, Cpu.readMem, getReg_q, wellFormed2, Operand.isMem,
    Cpu.setFlags, Cpu.setRip]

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

private theorem cc_e_of_sub_zero_q (a : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a 0#64 f) = decide (a.toNat = 0) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_zero]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; simpa using h

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

/-! ### Trace & DataAccess Invariants -/

private def loopInstrs (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List Instr
  | _, 0 => [i6, i7]
  | idx, rem + 1 =>
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      if builderBalance m a idx = 0 then
        [i6, i7, i8, i9, i10, i11]
      else
        [i6, i7, i8, i9, i10, i11, i12, i13, i14] ++ loopInstrs m a (idx + 1) rem
    else
      [i6, i7, i8, i9, i12, i13, i14] ++ loopInstrs m a (idx + 1) rem

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] ++
    loopInstrs m a 0 (buildersCount m a) ++ [i15, i16, i17]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    let rdWe : DataAccess := ⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      let rdBal : DataAccess := ⟨false, addr (builderAddr m a idx + builderBalanceOffset), 8⟩
      if builderBalance m a idx = 0 then
        [rdWe, rdBal]
      else
        rdWe :: rdBal :: loopAccesses m a (idx + 1) rem
    else
      rdWe :: loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] ++
    loopAccesses m a 0 (buildersCount m a) ++
    [⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩]

private theorem loopInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, (loopInstrs m a idx rem).length ≤ 2 + 9 * rem
  | 0, _ => by simp [loopInstrs]
  | rem + 1, idx => by
    simp only [loopInstrs]
    have ih := loopInstrs_length_le m a rem (idx + 1)
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · by_cases hbal : builderBalance m a idx = 0
      · simp [hwe, hbal]; omega
      · simp [hwe, hbal]; omega
    · simp [hwe]; omega

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  simp only [fullInstrs, stepBound, List.length_append]
  have h := loopInstrs_length_le m a (buildersCount m a) 0
  simp only [List.length_cons, List.length_nil] at *
  omega

private theorem loopInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx x, x ∈ loopInstrs m a idx rem → isReturn x = false ∧ isCall x = false := by
  intro rem
  induction rem with
  | zero =>
    intro idx x hx
    simp only [loopInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [isReturn, isCall, i6, i7]
  | succ rem ih =>
    intro idx x hx
    simp only [loopInstrs] at hx
    split at hx
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isReturn, isCall, i6, i7, i8, i9, i10, i11]
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
        · simp [isReturn, isCall, i6]
        · simp [isReturn, isCall, i7]
        · simp [isReturn, isCall, i8]
        · simp [isReturn, isCall, i9]
        · simp [isReturn, isCall, i10]
        · simp [isReturn, isCall, i11]
        · simp [isReturn, isCall, i12]
        · simp [isReturn, isCall, i13]
        · simp [isReturn, isCall, i14]
        · exact ih (idx + 1) x hrest
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
      · simp [isReturn, isCall, i6]
      · simp [isReturn, isCall, i7]
      · simp [isReturn, isCall, i8]
      · simp [isReturn, isCall, i9]
      · simp [isReturn, isCall, i12]
      · simp [isReturn, isCall, i13]
      · simp [isReturn, isCall, i14]
      · exact ih (idx + 1) x hrest

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false := by
  intro rem
  induction rem with
  | zero => intro idx acc ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc ha
    simp only [loopAccesses] at ha
    split at ha
    · split at ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | hrest
        · rfl
        · rfl
        · exact ih (idx + 1) acc hrest
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · rfl
      · exact ih (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc,
      idx + rem ≤ buildersCount m a →
      Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hsum hfit ha p hp
    simp only [loopAccesses] at ha
    have hidx : idx < buildersCount m a := by omega
    split at ha
    · split at ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (within_builder_field m a hfit hidx (by decide) j hj)
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (within_builder_field m a hfit hidx (by decide) j hj)
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (within_builder_field m a hfit hidx (by decide) j hj)
        · exact ih (idx + 1) acc (by omega) hfit hrest p hp
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (within_builder_field m a hfit hidx (by decide) j hj)
      · exact ih (idx + 1) acc (by omega) hfit hrest p hp

/-! ### Loop Evaluation & Trace Projection -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem : ∀ p, e.cpu.mem.read p = m p)
    (hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (rem idx : Nat) (hsum : idx + rem = buildersCount m a) (s : Cpu)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 27#64) (hsmem : s.mem = e.cpu.mem)
    (hdf : s.flags.df = false)
    (hr8 : s.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a))
    (hrcx : s.regs.get .rcx = BitVec.ofNat 64 (buildersCount m a))
    (hrax : s.regs.get .rax = BitVec.ofNat 64 idx)
    (hrdx : s.regs.get .rdx = addr (builderAddr m a idx))
    (hrsi : s.regs.get .rsi = addr a.out)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) :
    let sf := (loopInstrs m a idx rem).foldl (fun st i => X86.step i st) s
    Run e.fetch s ((observe s (loopInstrs m a idx rem)).map fun x => (x.1.rip, x.2)) sf ∧
    (∀ x ∈ loopInstrs m a idx rem, isReturn x = false ∧ isCall x = false) ∧
    sf.ms = none ∧ sf.rip = e.base + 54#64 ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
    sf.regs.get .rax = BitVec.ofNat 64 (findRem m a idx rem) ∧
    sf.regs.get .rsi = addr a.out ∧ sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
    (∀ z ∈ observe s (loopInstrs m a idx rem), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
    accessList (observe s (loopInstrs m a idx rem)) = loopAccesses m a idx rem := by
  induction rem generalizing idx s with
  | zero =>
    have hidx_eq : idx = buildersCount m a := by omega
    have hcnt_lt : buildersCount m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hsz : (presetBytes a.preset).size = 60 := presetBytes_size a.preset
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    -- i6: cmp %rcx, %rax at 0x1b (27)
    have hf27 : e.fetch s = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 27 i6
        hload hrip rfl (by simp [i6, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i6 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rcx) s.flags,
        rip := s.rip + 3#64 } := by
      rw [hs1_raw]; exact step_cmp_reg_reg .q .rax .rcx (by simp [Live, hlive])
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 30#64 := by
      rw [hs1, hrip, BitVec.add_assoc]; congr 1
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hsmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
      rw [hs1_mem]; exact hload0
    -- i7: jae 0x16 -> 0x36 (54)
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    have hcan54 : canonical (s1.rip + 2#64 + 0x16#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 54 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hcc7 : Cc.eval .ae s1.flags = true := by
      rw [hs1]; dsimp only
      rw [cc_ae_of_sub, uval_q, uval_q, getReg_q, getReg_q, hrax, hrcx, hidx_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt_lt]
      simp
    have hs2 : s2 = { s1 with rip := e.base + 54#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .ae 0x16#64 (by simp [Live, hs1_live]) (fun _ => hcan54), hcc7]
      have h54 : s1.rip + BitVec.ofNat 64 2 + 0x16#64 = e.base + 54#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h54]
    have hs2_eq_sf : (loopInstrs m a idx 0).foldl (fun st i => X86.step i st) s = s2 := by
      simp [loopInstrs, ← hs1_raw, ← hs2_raw]
    have hr1 : Run e.fetch s1 [(s1.rip, i7)] s2 := hs2_raw ▸ .step hs1_live hf30 (.nil _)
    have hrun : Run e.fetch s [(s.rip, i6), (s1.rip, i7)] s2 := .step hlive hf27 (hs1_raw ▸ hr1)
    have hobs : observe s (loopInstrs m a idx 0) = [(s, i6), (s1, i7)] := by
      simp [loopInstrs, observe, ← hs1_raw]
    have hacc : accessList (observe s (loopInstrs m a idx 0)) = [] := by
      rw [hobs]
      simp [accessList, accessOf, dataAccesses, operandAccess, i6, i7]
    have hobs_rsp : ∀ z ∈ observe s (loopInstrs m a idx 0), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz; rw [hobs] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1]; exact hrsp
    refine ⟨?_, loopInstrs_no_call_ret m a 0 idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hobs_rsp, ?_⟩
    · rw [hs2_eq_sf]; simpa [loopInstrs, observe, ← hs1_raw] using hrun
    · rw [hs2_eq_sf, hs2]; exact hs1_live
    · rw [hs2_eq_sf, hs2]
    · rw [hs2_eq_sf, hs2]; exact hs1_mem
    · rw [hs2_eq_sf, hs2, hs1]; exact hdf
    · rw [hs2_eq_sf, hs2, hs1]; simp [findRem, hrax]
    · rw [hs2_eq_sf, hs2, hs1]; exact hrsi
    · rw [hs2_eq_sf, hs2, hs1]; exact hrsp
    · intro g hg; rw [hs2_eq_sf, hs2, hs1]; exact hcs g hg
    · simpa [loopAccesses] using hacc
  | succ rem ih =>
    have hidx_lt : idx < buildersCount m a := by omega
    have hcnt_lt : buildersCount m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hidx_64 : idx < 2 ^ 64 := Nat.lt_trans hidx_lt hcnt_lt
    have hsz : (presetBytes a.preset).size = 60 := presetBytes_size a.preset
    have hload : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hsmem]; exact hload0
    -- i6: cmp %rcx, %rax at 0x1b (27)
    have hf27 : e.fetch s = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 27 i6
        hload hrip rfl (by simp [i6, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i6 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rcx) s.flags,
        rip := s.rip + 3#64 } := by
      rw [hs1_raw]; exact step_cmp_reg_reg .q .rax .rcx (by simp [Live, hlive])
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 30#64 := by rw [hs1, hrip, BitVec.add_assoc]; congr 1
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hsmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    -- i7: jae 0x16 (not taken since idx < count)
    have hf30 : e.fetch s1 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 30 i7
        hs1_load hs1_rip rfl (by simp [i7, hsz])
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
    have hcc7 : Cc.eval .ae s1.flags = false := by
      rw [hs1]; dsimp only
      rw [cc_ae_of_sub, uval_q, uval_q, getReg_q, getReg_q, hrax, hrcx,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_64, Nat.mod_eq_of_lt hcnt_lt]
      exact decide_eq_false (by omega)
    have hs2 : s2 = { s1 with rip := e.base + 32#64 } := by
      rw [hs2_raw]; dsimp only [i7]
      rw [step_jcc .ae 0x16#64 (by simp [Live, hs1_live]) (fun hc => by rw [hcc7] at hc; cases hc), hcc7]
      have h32 : s1.rip + BitVec.ofNat 64 2 = e.base + 32#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ite_false, h32]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = e.base + 32#64 := by rw [hs2]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
    have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
    -- i8: cmp %r8, 0x58(%rdx) at 0x20 (32)
    have hf32 : e.fetch s2 = some i8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 32 i8
        hs2_load hs2_rip rfl (by simp [i8, hsz])
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
    have hwe_addr : (Ea.addr { base := some .rdx, disp := BitVec.ofNat 64 builderWithdrawableEpochOffset }
        s2 (s2.rip + 4#64)) = addr (builderAddr m a idx + builderWithdrawableEpochOffset) := by
      have hs2_rdx : s2.regs.get .rdx = addr (builderAddr m a idx) := by rw [hs2, hs1]; exact hrdx
      simp [Ea.addr, Ea.offset, hs2_rdx, ← BitVec.ofNat_add]
    have hwe_fit : Fits (builderAddr m a idx + builderWithdrawableEpochOffset) 8 := by
      unfold Fits at hfit_part ⊢; unfold builderAddr
      have hmul : builderMemBytes * idx + builderMemBytes ≤ builderMemBytes * buildersCount m a :=
        calc builderMemBytes * idx + builderMemBytes
            = builderMemBytes * idx + builderMemBytes * 1 := by rw [Nat.mul_one]
          _ = builderMemBytes * (idx + 1) := by rw [← Nat.mul_add]
          _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hidx_lt
      have h96 : builderMemBytes = 96 := rfl
      unfold builderWithdrawableEpochOffset; omega
    have hwe_val : s2.mem.readSize .q (addr (builderAddr m a idx + builderWithdrawableEpochOffset)) =
        BitVec.ofNat 64 (builderWithdrawableEpoch m a idx) := by
      rw [hs2_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hwe_fit
    have hs3 : s3 = { s2 with
        flags := Flags.sub .q (BitVec.ofNat 64 (builderWithdrawableEpoch m a idx))
          (BitVec.ofNat 64 (currentEpoch m a)) s2.flags,
        rip := e.base + 36#64 } := by
      have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs2, hs1]; exact hr8
      rw [hs3_raw]; dsimp only [i8]
      rw [step_cmp_mem_reg_q s2 _ .r8 4 hs2_live rfl]
      have h36 : s2.rip + BitVec.ofNat 64 4 = e.base + 36#64 := by
        rw [hs2_rip, BitVec.add_assoc]; congr 1
      rw [hwe_addr, hwe_val, hs2_r8, h36]
    have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
    have hs3_rip : s3.rip = e.base + 36#64 := by rw [hs3]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    -- i9: ja 0x07 -> 0x2d (45)
    have hf36 : e.fetch s3 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 36 i9
        hs3_load hs3_rip rfl (by simp [i9, hsz])
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      have hslot := GetIndexForNewBuilder.u64At_lt m (a.state + beaconStateSlotOffset)
      have hpos : 0 < slotsPerEpoch a.preset := by cases a.preset <;> decide
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot
    have hwe_lt : builderWithdrawableEpoch m a idx < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hcc9 : Cc.eval .a s3.flags =
        decide (currentEpoch m a < builderWithdrawableEpoch m a idx) := by
      rw [hs3]; dsimp only
      rw [cc_a_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hwe_lt]
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · -- Branch: withdrawable_epoch <= current_epoch -> fall through i9 to i10 (0x26 = 38)
      have hcc9_false : Cc.eval .a s3.flags = false := by
        rw [hcc9]; exact decide_eq_false (by omega)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 38#64 } := by
        rw [hs4_raw]; dsimp only [i9]
        rw [step_jcc .a 0x07#64 (by simp [Live, hs3_live]) (fun hc => by rw [hcc9_false] at hc; cases hc), hcc9_false]
        have h38 : s3.rip + BitVec.ofNat 64 2 = e.base + 38#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp only [Bool.false_eq_true, ite_false, h38]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 38#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      -- i10: cmpq $0, 0x48(%rdx) at 0x26 (38)
      have hf38 : e.fetch s4 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 38 i10
          hs4_load hs4_rip rfl (by simp [i10, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
      have hbal_addr : (Ea.addr { base := some .rdx, disp := BitVec.ofNat 64 builderBalanceOffset }
          s4 (s4.rip + 5#64)) = addr (builderAddr m a idx + builderBalanceOffset) := by
        have hs4_rdx : s4.regs.get .rdx = addr (builderAddr m a idx) := by
          rw [hs4, hs3, hs2, hs1]; exact hrdx
        simp [Ea.addr, Ea.offset, hs4_rdx, ← BitVec.ofNat_add]
      have hbal_fit : Fits (builderAddr m a idx + builderBalanceOffset) 8 := by
        unfold Fits at hfit_part ⊢; unfold builderAddr
        have hmul : builderMemBytes * idx + builderMemBytes ≤ builderMemBytes * buildersCount m a :=
          calc builderMemBytes * idx + builderMemBytes
              = builderMemBytes * idx + builderMemBytes * 1 := by rw [Nat.mul_one]
            _ = builderMemBytes * (idx + 1) := by rw [← Nat.mul_add]
            _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hidx_lt
        have h96 : builderMemBytes = 96 := rfl
        unfold builderBalanceOffset; omega
      have hbal_val : s4.mem.readSize .q (addr (builderAddr m a idx + builderBalanceOffset)) =
          BitVec.ofNat 64 (builderBalance m a idx) := by
        rw [hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem hbal_fit
      have hs5 : s5 = { s4 with
          flags := Flags.sub .q (BitVec.ofNat 64 (builderBalance m a idx)) 0#64 s4.flags,
          rip := e.base + 43#64 } := by
        rw [hs5_raw]; dsimp only [i10]
        rw [step_cmp_mem_imm .q { base := some .rdx, disp := BitVec.ofNat 64 builderBalanceOffset }
          0#64 (by simp [Live, hs4_live]) rfl]
        have h43 : s4.rip + BitVec.ofNat 64 5 = e.base + 43#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        rw [hbal_addr, hbal_val, trunc_q, h43]
      have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
      have hs5_rip : s5.rip = e.base + 43#64 := by rw [hs5]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5]; exact hs4_mem
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      -- i11: je 0x09 -> 0x36 (54)
      have hf43 : e.fetch s5 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 43 i11
          hs5_load hs5_rip rfl (by simp [i11, hsz])
      have hbal_lt : builderBalance m a idx < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
      have hcc11 : Cc.eval .e s5.flags = decide (builderBalance m a idx = 0) := by
        rw [hs5]; dsimp only
        rw [cc_e_of_sub_zero_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt]
      by_cases hbal : builderBalance m a idx = 0
      · -- Found reusable builder! Take je at 0x2b to 0x36 (54)
        have hcc11_true : Cc.eval .e s5.flags = true := by rw [hcc11, decide_eq_true hbal]
        have hcan54 : canonical (s5.rip + 2#64 + 0x09#64) = true := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact bytesLoaded_canonical_at hload0 54 (by rw [hsz]; decide)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 54#64 } := by
          rw [hs6_raw]; dsimp only [i11]
          rw [step_jcc .e 0x09#64 (by simp [Live, hs5_live]) (fun _ => hcan54), hcc11_true]
          have h54 : s5.rip + BitVec.ofNat 64 2 + 0x09#64 = e.base + 54#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [ite_true, h54]
        have hli : loopInstrs m a idx (rem + 1) = [i6, i7, i8, i9, i10, i11] := by
          simp [loopInstrs, hwe, hbal]
        have hs6_eq_sf : (loopInstrs m a idx (rem + 1)).foldl (fun st i => X86.step i st) s = s6 := by
          rw [hli]; simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hr5 : Run e.fetch s5 [(s5.rip, i11)] s6 := hs6_raw ▸ .step hs5_live hf43 (.nil _)
        have hr4 : Run e.fetch s4 [(s4.rip, i10), (s5.rip, i11)] s6 := .step hs4_live hf38 (hs5_raw ▸ hr5)
        have hr3 : Run e.fetch s3 [(s3.rip, i9), (s4.rip, i10), (s5.rip, i11)] s6 := .step hs3_live hf36 (hs4_raw ▸ hr4)
        have hr2 : Run e.fetch s2 [(s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11)] s6 := .step hs2_live hf32 (hs3_raw ▸ hr3)
        have hr1 : Run e.fetch s1 [(s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11)] s6 := .step hs1_live hf30 (hs2_raw ▸ hr2)
        have hrun : Run e.fetch s [(s.rip, i6), (s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11)] s6 :=
          .step hlive hf27 (hs1_raw ▸ hr1)
        have hobs : observe s (loopInstrs m a idx (rem + 1)) =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11)] := by
          rw [hli]; simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        have hacc : accessList (observe s (loopInstrs m a idx (rem + 1))) =
            loopAccesses m a idx (rem + 1) := by
          rw [hobs]
          simp only [loopAccesses, hwe, hbal, ↓reduceIte, accessList, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, accessOf, dataAccesses, operandAccess,
            i6, i7, i8, i9, i10, i11, hwe_addr, hbal_addr,
            List.append_nil]
          rfl
        have hobs_rsp : ∀ z ∈ observe s (loopInstrs m a idx (rem + 1)), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          intro z hz; rw [hobs] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1]; exact hrsp
          · rw [hs2, hs1]; exact hrsp
          · rw [hs3, hs2, hs1]; exact hrsp
          · rw [hs4, hs3, hs2, hs1]; exact hrsp
          · rw [hs5, hs4, hs3, hs2, hs1]; exact hrsp
        refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hobs_rsp, hacc⟩
        · simpa [hobs, hs6_eq_sf] using hrun
        · rw [hs6_eq_sf, hs6]; exact hs5_live
        · rw [hs6_eq_sf, hs6]
        · rw [hs6_eq_sf, hs6]; exact hs5_mem
        · rw [hs6_eq_sf, hs6, hs5, hs4, hs3, hs2, hs1]; exact hdf
        · rw [hs6_eq_sf, hs6, hs5, hs4, hs3, hs2, hs1]; simp [findRem, hwe, hbal, hrax]
        · rw [hs6_eq_sf, hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsi
        · rw [hs6_eq_sf, hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsp
        · intro g hg; rw [hs6_eq_sf, hs6, hs5, hs4, hs3, hs2, hs1]; exact hcs g hg
      · -- Balance != 0 -> fall through i11 to i12 (0x2d = 45), then i13 (0x31 = 49), i14 (0x34 = 52)
        have hcc11_false : Cc.eval .e s5.flags = false := by rw [hcc11, decide_eq_false hbal]
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 45#64 } := by
          rw [hs6_raw]; dsimp only [i11]
          rw [step_jcc .e 0x09#64 (by simp [Live, hs5_live]) (fun hc => by rw [hcc11_false] at hc; cases hc), hcc11_false]
          have h45 : s5.rip + BitVec.ofNat 64 2 = e.base + 45#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp only [Bool.false_eq_true, ite_false, h45]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 45#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        -- i12: add $0x60, %rdx at 0x2d (45)
        have hf45 : e.fetch s6 = some i12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 45 i12
            hs6_load hs6_rip rfl (by simp [i12, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i12 s6 := ⟨_, rfl⟩
        have hs7_step := step_add_reg_imm_q s6 .rdx (BitVec.ofNat 64 builderMemBytes) 4 hs6_live
        have hs7_r' : X86.step i12 s6 = s7 := hs7_raw.symm; dsimp only [i12] at hs7_r'; dsimp only at hs7_step; rw [hs7_r'] at hs7_step
        obtain ⟨hs7_live, hs7_mem_eq, hs7_rip_raw, hs7_df_raw, hs7_rdx_raw, hs7_reg⟩ := hs7_step
        have hs7_mem : s7.mem = e.cpu.mem := hs7_mem_eq.trans hs6_mem
        have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
        have hs7_rip : s7.rip = e.base + 49#64 := by
          rw [hs7_rip_raw, hs6_rip, BitVec.add_assoc]; congr 1
        -- i13: inc %rax at 0x31 (49)
        have hf49 : e.fetch s7 = some i13 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 49 i13
            hs7_load hs7_rip rfl (by simp [i13, hsz])
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i13 s7 := ⟨_, rfl⟩
        have hs8_step := step_inc_reg_q s7 .rax 3 hs7_live
        have hs8_r' : X86.step i13 s7 = s8 := hs8_raw.symm; dsimp only [i13] at hs8_r'; dsimp only at hs8_step; rw [hs8_r'] at hs8_step
        obtain ⟨hs8_live, hs8_mem_eq, hs8_rip_raw, hs8_df_raw, hs8_rax_raw, hs8_reg⟩ := hs8_step
        have hs8_mem : s8.mem = e.cpu.mem := hs8_mem_eq.trans hs7_mem
        have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
        have hs8_rip : s8.rip = e.base + 52#64 := by
          rw [hs8_rip_raw, hs7_rip, BitVec.add_assoc]; congr 1
        -- i14: jmp 0xffffffffffffffe5 (-27) -> e.base + 27 at 0x34 (52)
        have hf52 : e.fetch s8 = some i14 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 52 i14
            hs8_load hs8_rip rfl (by simp [i14, hsz])
        have hcan27 : canonical (s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64) = true := by
          have h27 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64 = e.base + 27#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h27]
          exact bytesLoaded_canonical_at hload0 27 (by rw [hsz]; decide)
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i14 s8 := ⟨_, rfl⟩
        have hs9 : s9 = { s8 with rip := e.base + 27#64 } := by
          rw [hs9_raw]; dsimp only [i14]
          rw [step_jmp_rel 0xffffffffffffffe5#64 (by simp [Live, hs8_live]) hcan27]
          have h27 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64 = e.base + 27#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h27]
        have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
        have hs9_rip : s9.rip = e.base + 27#64 := by rw [hs9]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
        have hs9_df : s9.flags.df = false := by
          rw [hs9, hs8_df_raw, hs7_df_raw, hs6, hs5, hs4, hs3, hs2, hs1]; exact hdf
        have hs9_r8 : s9.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs9, hs8_reg .r8 (by decide), hs7_reg .r8 (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hr8
        have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 (buildersCount m a) := by
          rw [hs9, hs8_reg .rcx (by decide), hs7_reg .rcx (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hrcx
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (idx + 1) := by
          rw [hs9, hs8_rax_raw, hs7_reg .rax (by decide), hs6, hs5, hs4, hs3, hs2, hs1, hrax,
            ← BitVec.ofNat_add]
        have hs9_rdx : s9.regs.get .rdx = addr (builderAddr m a (idx + 1)) := by
          have hbm : builderAddr m a idx + builderMemBytes = builderAddr m a (idx + 1) := by
            unfold builderAddr builderMemBytes; omega
          rw [hs9, hs8_reg .rdx (by decide), hs7_rdx_raw, hs6, hs5, hs4, hs3, hs2, hs1, hrdx]
          change addr (builderAddr m a idx) + BitVec.ofNat 64 builderMemBytes = addr (builderAddr m a (idx + 1))
          rw [← BitVec.ofNat_add, hbm]
        have hs9_rsi : s9.regs.get .rsi = addr a.out := by
          rw [hs9, hs8_reg .rsi (by decide), hs7_reg .rsi (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsi
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9, hs8_reg .rsp (by decide), hs7_reg .rsp (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsp
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rdx : g ≠ .rdx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs9, hs8_reg g hne_rax, hs7_reg g hne_rdx, hs6, hs5, hs4, hs3, hs2, hs1]
          exact hcs g hg
        have hih := ih (idx + 1) (by omega) s9 hs9_live hs9_rip hs9_mem hs9_df hs9_r8 hs9_rcx
          hs9_rax hs9_rdx hs9_rsi hs9_rsp hs9_cs
        have hli : loopInstrs m a idx (rem + 1) =
            [i6, i7, i8, i9, i10, i11, i12, i13, i14] ++ loopInstrs m a (idx + 1) rem := by
          simp [loopInstrs, hwe, hbal]
        have hpre_fold : ([i6, i7, i8, i9, i10, i11, i12, i13, i14] : List Instr).foldl
            (fun st i => X86.step i st) s = s9 := by
          rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
            List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
            List.foldl_cons, ← hs7_raw, List.foldl_cons, ← hs8_raw, List.foldl_cons, ← hs9_raw,
            List.foldl_nil]
        have hpre_obs : observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14] =
            [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i10), (s5, i11), (s6, i12), (s7, i13), (s8, i14)] := by
          simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw,
            ← hs7_raw, ← hs8_raw]
        have hr8 : Run e.fetch s8 [(s8.rip, i14)] s9 := hs9_raw ▸ .step hs8_live hf52 (.nil _)
        have hr7 : Run e.fetch s7 [(s7.rip, i13), (s8.rip, i14)] s9 := .step hs7_live hf49 (hs8_raw ▸ hr8)
        have hr6 : Run e.fetch s6 [(s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs6_live hf45 (hs7_raw ▸ hr7)
        have hr5 : Run e.fetch s5 [(s5.rip, i11), (s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs5_live hf43 (hs6_raw ▸ hr6)
        have hr4 : Run e.fetch s4 [(s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs4_live hf38 (hs5_raw ▸ hr5)
        have hr3 : Run e.fetch s3 [(s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs3_live hf36 (hs4_raw ▸ hr4)
        have hr2 : Run e.fetch s2 [(s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs2_live hf32 (hs3_raw ▸ hr3)
        have hr1 : Run e.fetch s1 [(s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i10), (s5.rip, i11), (s6.rip, i12), (s7.rip, i13), (s8.rip, i14)] s9 := .step hs1_live hf30 (hs2_raw ▸ hr2)
        have hpre_run : Run e.fetch s
            ((observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14]).map fun x => (x.1.rip, x.2)) s9 := by
          rw [hpre_obs]
          exact .step hlive hf27 (hs1_raw ▸ hr1)
        have hpre_acc : accessList (observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14]) =
            [⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩,
             ⟨false, addr (builderAddr m a idx + builderBalanceOffset), 8⟩] := by
          rw [hpre_obs]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i6, i7, i8, i9, i10, i11, i12, i13, i14,
            hwe_addr, hbal_addr]
          rfl
        rcases hih with ⟨hrun_tl, _, hl_live, hl_rip, hl_mem, hl_df, hl_rax, hl_rsi, hl_rsp, hl_cs, hl_obs_rsp, hl_acc⟩
        have hobs_rsp : ∀ z ∈ observe s (loopInstrs m a idx (rem + 1)), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          intro z hz
          rw [hli, observe_append, hpre_fold, List.mem_append] at hz
          rcases hz with hz | hz
          · rw [hpre_obs] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1]; exact hrsp
            · rw [hs2, hs1]; exact hrsp
            · rw [hs3, hs2, hs1]; exact hrsp
            · rw [hs4, hs3, hs2, hs1]; exact hrsp
            · rw [hs5, hs4, hs3, hs2, hs1]; exact hrsp
            · rw [hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsp
            · rw [hs7_reg .rsp (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsp
            · rw [hs8_reg .rsp (by decide), hs7_reg .rsp (by decide), hs6, hs5, hs4, hs3, hs2, hs1]; exact hrsp
          · exact hl_obs_rsp z hz
        refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hobs_rsp, ?_⟩
        · rw [hli, List.foldl_append, hpre_fold, observe_append, hpre_fold, List.map_append]
          exact Run.append hpre_run hrun_tl
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_live
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_rip
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_mem
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_df
        · rw [hli, List.foldl_append, hpre_fold, hl_rax]; simp [findRem, hwe, hbal]
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_rsi
        · rw [hli, List.foldl_append, hpre_fold]; exact hl_rsp
        · intro g hg; rw [hli, List.foldl_append, hpre_fold]; exact hl_cs g hg
        · rw [hli, observe_append, hpre_fold]
          simp only [accessList, List.flatMap_append]
          change accessList (observe s [i6, i7, i8, i9, i10, i11, i12, i13, i14]) ++
              accessList (observe s9 (loopInstrs m a (idx + 1) rem)) =
            loopAccesses m a idx (rem + 1)
          rw [hpre_acc, hl_acc]
          simp [loopAccesses, hwe, hbal]
    · -- Branch: withdrawable_epoch > current_epoch -> take ja at 0x24 (36) to 0x2d (45)
      have hcc9_true : Cc.eval .a s3.flags = true := by
        rw [hcc9]; exact decide_eq_true (by omega)
      have hcan45 : canonical (s3.rip + 2#64 + 0x07#64) = true := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 45 (by rw [hsz]; decide)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 45#64 } := by
        rw [hs4_raw]; dsimp only [i9]
        rw [step_jcc .a 0x07#64 (by simp [Live, hs3_live]) (fun _ => hcan45), hcc9_true]
        have h45 : s3.rip + BitVec.ofNat 64 2 + 0x07#64 = e.base + 45#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [ite_true, h45]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 45#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      -- i12: add $0x60, %rdx at 0x2d (45)
      have hf45 : e.fetch s4 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 45 i12
          hs4_load hs4_rip rfl (by simp [i12, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i12 s4 := ⟨_, rfl⟩
      have hs5_step := step_add_reg_imm_q s4 .rdx (BitVec.ofNat 64 builderMemBytes) 4 hs4_live
      have hs5_r' : X86.step i12 s4 = s5 := hs5_raw.symm; dsimp only [i12] at hs5_r'; dsimp only at hs5_step; rw [hs5_r'] at hs5_step
      obtain ⟨hs5_live, hs5_mem_eq, hs5_rip_raw, hs5_df_raw, hs5_rdx_raw, hs5_reg⟩ := hs5_step
      have hs5_mem : s5.mem = e.cpu.mem := hs5_mem_eq.trans hs4_mem
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hs5_rip : s5.rip = e.base + 49#64 := by
        rw [hs5_rip_raw, hs4_rip, BitVec.add_assoc]; congr 1
      -- i13: inc %rax at 0x31 (49)
      have hf49 : e.fetch s5 = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 49 i13
          hs5_load hs5_rip rfl (by simp [i13, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i13 s5 := ⟨_, rfl⟩
      have hs6_step := step_inc_reg_q s5 .rax 3 hs5_live
      have hs6_r' : X86.step i13 s5 = s6 := hs6_raw.symm; dsimp only [i13] at hs6_r'; dsimp only at hs6_step; rw [hs6_r'] at hs6_step
      obtain ⟨hs6_live, hs6_mem_eq, hs6_rip_raw, hs6_df_raw, hs6_rax_raw, hs6_reg⟩ := hs6_step
      have hs6_mem : s6.mem = e.cpu.mem := hs6_mem_eq.trans hs5_mem
      have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
      have hs6_rip : s6.rip = e.base + 52#64 := by
        rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
      -- i14: jmp 0xffffffffffffffe5 (-27) -> e.base + 27 at 0x34 (52)
      have hf52 : e.fetch s6 = some i14 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 52 i14
          hs6_load hs6_rip rfl (by simp [i14, hsz])
      have hcan27 : canonical (s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64) = true := by
        have h27 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64 = e.base + 27#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h27]
        exact bytesLoaded_canonical_at hload0 27 (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i14 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with rip := e.base + 27#64 } := by
        rw [hs7_raw]; dsimp only [i14]
        rw [step_jmp_rel 0xffffffffffffffe5#64 (by simp [Live, hs6_live]) hcan27]
        have h27 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe5#64 = e.base + 27#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h27]
      have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
      have hs7_rip : s7.rip = e.base + 27#64 := by rw [hs7]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hs6_mem
      have hs7_df : s7.flags.df = false := by
        rw [hs7, hs6_df_raw, hs5_df_raw, hs4, hs3, hs2, hs1]; exact hdf
      have hs7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs7, hs6_reg .r8 (by decide), hs5_reg .r8 (by decide), hs4, hs3, hs2, hs1]; exact hr8
      have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs7, hs6_reg .rcx (by decide), hs5_reg .rcx (by decide), hs4, hs3, hs2, hs1]; exact hrcx
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (idx + 1) := by
        rw [hs7, hs6_rax_raw, hs5_reg .rax (by decide), hs4, hs3, hs2, hs1, hrax,
          ← BitVec.ofNat_add]
      have hs7_rdx : s7.regs.get .rdx = addr (builderAddr m a (idx + 1)) := by
        have hbm : builderAddr m a idx + builderMemBytes = builderAddr m a (idx + 1) := by
          unfold builderAddr builderMemBytes; omega
        rw [hs7, hs6_reg .rdx (by decide), hs5_rdx_raw, hs4, hs3, hs2, hs1, hrdx]
        change addr (builderAddr m a idx) + BitVec.ofNat 64 builderMemBytes = addr (builderAddr m a (idx + 1))
        rw [← BitVec.ofNat_add, hbm]
      have hs7_rsi : s7.regs.get .rsi = addr a.out := by
        rw [hs7, hs6_reg .rsi (by decide), hs5_reg .rsi (by decide), hs4, hs3, hs2, hs1]; exact hrsi
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7, hs6_reg .rsp (by decide), hs5_reg .rsp (by decide), hs4, hs3, hs2, hs1]; exact hrsp
      have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rdx : g ≠ .rdx := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs7, hs6_reg g hne_rax, hs5_reg g hne_rdx, hs4, hs3, hs2, hs1]
        exact hcs g hg
      have hih := ih (idx + 1) (by omega) s7 hs7_live hs7_rip hs7_mem hs7_df hs7_r8 hs7_rcx
        hs7_rax hs7_rdx hs7_rsi hs7_rsp hs7_cs
      have hli : loopInstrs m a idx (rem + 1) =
          [i6, i7, i8, i9, i12, i13, i14] ++ loopInstrs m a (idx + 1) rem := by
        simp [loopInstrs, hwe]
      have hpre_fold : ([i6, i7, i8, i9, i12, i13, i14] : List Instr).foldl
          (fun st i => X86.step i st) s = s7 := by
        rw [List.foldl_cons, ← hs1_raw, List.foldl_cons, ← hs2_raw, List.foldl_cons, ← hs3_raw,
          List.foldl_cons, ← hs4_raw, List.foldl_cons, ← hs5_raw, List.foldl_cons, ← hs6_raw,
          List.foldl_cons, ← hs7_raw, List.foldl_nil]
      have hpre_obs : observe s [i6, i7, i8, i9, i12, i13, i14] =
          [(s, i6), (s1, i7), (s2, i8), (s3, i9), (s4, i12), (s5, i13), (s6, i14)] := by
        simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      have hr6 : Run e.fetch s6 [(s6.rip, i14)] s7 := hs7_raw ▸ .step hs6_live hf52 (.nil _)
      have hr5 : Run e.fetch s5 [(s5.rip, i13), (s6.rip, i14)] s7 := .step hs5_live hf49 (hs6_raw ▸ hr6)
      have hr4 : Run e.fetch s4 [(s4.rip, i12), (s5.rip, i13), (s6.rip, i14)] s7 := .step hs4_live hf45 (hs5_raw ▸ hr5)
      have hr3 : Run e.fetch s3 [(s3.rip, i9), (s4.rip, i12), (s5.rip, i13), (s6.rip, i14)] s7 := .step hs3_live hf36 (hs4_raw ▸ hr4)
      have hr2 : Run e.fetch s2 [(s2.rip, i8), (s3.rip, i9), (s4.rip, i12), (s5.rip, i13), (s6.rip, i14)] s7 := .step hs2_live hf32 (hs3_raw ▸ hr3)
      have hr1 : Run e.fetch s1 [(s1.rip, i7), (s2.rip, i8), (s3.rip, i9), (s4.rip, i12), (s5.rip, i13), (s6.rip, i14)] s7 := .step hs1_live hf30 (hs2_raw ▸ hr2)
      have hpre_run : Run e.fetch s
          ((observe s [i6, i7, i8, i9, i12, i13, i14]).map fun x => (x.1.rip, x.2)) s7 := by
        rw [hpre_obs]
        exact .step hlive hf27 (hs1_raw ▸ hr1)
      have hpre_acc : accessList (observe s [i6, i7, i8, i9, i12, i13, i14]) =
          [⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩] := by
        rw [hpre_obs]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
          dataAccesses, operandAccess, i6, i7, i8, i9, i12, i13, i14,
          hwe_addr]
        rfl
      rcases hih with ⟨hrun_tl, _, hl_live, hl_rip, hl_mem, hl_df, hl_rax, hl_rsi, hl_rsp, hl_cs, hl_obs_rsp, hl_acc⟩
      have hobs_rsp : ∀ z ∈ observe s (loopInstrs m a idx (rem + 1)), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro z hz
        rw [hli, observe_append, hpre_fold, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [hpre_obs] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1]; exact hrsp
          · rw [hs2, hs1]; exact hrsp
          · rw [hs3, hs2, hs1]; exact hrsp
          · rw [hs4, hs3, hs2, hs1]; exact hrsp
          · rw [hs5_reg .rsp (by decide), hs4, hs3, hs2, hs1]; exact hrsp
          · rw [hs6_reg .rsp (by decide), hs5_reg .rsp (by decide), hs4, hs3, hs2, hs1]; exact hrsp
        · exact hl_obs_rsp z hz
      refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hobs_rsp, ?_⟩
      · rw [hli, List.foldl_append, hpre_fold, observe_append, hpre_fold, List.map_append]
        exact Run.append hpre_run hrun_tl
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_live
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_rip
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_mem
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_df
      · rw [hli, List.foldl_append, hpre_fold, hl_rax]; simp [findRem, hwe]
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_rsi
      · rw [hli, List.foldl_append, hpre_fold]; exact hl_rsp
      · intro g hg; rw [hli, List.foldl_append, hpre_fold]; exact hl_cs g hg
      · rw [hli, observe_append, hpre_fold]
        simp only [accessList, List.flatMap_append]
        change accessList (observe s [i6, i7, i8, i9, i12, i13, i14]) ++
            accessList (observe s7 (loopInstrs m a (idx + 1) rem)) =
          loopAccesses m a idx (rem + 1)
        rw [hpre_acc, hl_acc]
        simp [loopAccesses, hwe]

/-! ### Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = (((fullAccesses m a (e.cpu.regs.get .rsp)).filter
        (fun x => x.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes = (((fullAccesses m a (e.cpu.regs.get .rsp)).filter
        (fun x => x.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = (fullInstrs m a).length := by
  obtain ⟨v, hv_mem, hv_preset, hts, hfetch, hload, hentry, _⟩ := hvm
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv_mem hv_preset
  rw [hvb] at hts hfetch hload
  rw [hv_preset] at hfetch
  have hsz : (presetBytes a.preset).size = 60 := presetBytes_size a.preset
  have hts60 : e.textSize = 60 := hts.trans hsz
  have hent' := hent
  rcases hent' with ⟨_, hfit_st, _, _, hfit_part, _, hfit_out, hap_st, hap_part⟩
  have hlive0 := hadm.live
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hmem0 := hadm.memory
  have hdf0 := hadm.direction
  have hbound8 : e.bound = 8 := by simpa [spec, GetIndexForNewBuilder.spec] using hbound
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hload]; exact hadm.loaded
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have hi0 : 0 < (argsList a).length := by simp [argsList]
    simpa [sysvArgRegs, argsList] using hadm.argValues 0 hi0
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    have hi1 : 1 < (argsList a).length := by simp [argsList]
    simpa [sysvArgRegs, argsList] using hadm.argValues 1 hi1
  -- i0: mov 0x30(%rdi), %r8 at 0x00 (0)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 (by rw [hrip0]; simp) rfl (by simp [i0, hsz])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .r8 (BitVec.ofNat 64 (stateSlot m a)),
      rip := e.base + 4#64 } := by
    have ha0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 beaconStateSlotOffset }
        e.cpu (e.cpu.rip + 4#64) = addr (a.state + beaconStateSlotOffset) := by
      simp [Ea.addr, Ea.offset, hrdi0, ← BitVec.ofNat_add]
    have hv0 : e.cpu.mem.readSize .q (addr (a.state + beaconStateSlotOffset)) =
        BitVec.ofNat 64 (stateSlot m a) :=
      readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_slot a hfit_st)
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q e.cpu .r8 _ 4 hlive0 rfl, ha0, hv0, hrip0]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: shr $LOG2, %r8 at 0x04 (4)
  have hf4 : e.fetch s1 = some (i1 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 4 (i1 a.preset)
      hs1_load hs1_rip rfl (by simp [i1, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset) s1 := ⟨_, rfl⟩
  have hlog2_nz : (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)).toNat % 64 ≠ 0 := by
    cases a.preset <;> decide
  have hs2_step := step_shr_q_nz s1 .r8 (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)) 4 hs1_live hlog2_nz
  have hs2_r' : X86.step (i1 a.preset) s1 = s2 := hs2_raw.symm; dsimp only [i1] at hs2_r'; dsimp only at hs2_step; rw [hs2_r'] at hs2_step
  obtain ⟨hs2_live, hs2_mem_eq, hs2_rip_raw, hs2_df_raw, hs2_r8_raw, hs2_reg⟩ := hs2_step
  have hs2_mem : s2.mem = e.cpu.mem := hs2_mem_eq.trans hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_rip : s2.rip = e.base + 8#64 := by rw [hs2_rip_raw, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
    have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 (stateSlot m a) := by
      rw [hs1]; dsimp only; exact regs_set_same _ _ _
    have hmod : (BitVec.ofNat 8 (log2SlotsPerEpoch a.preset)).toNat % 64 = log2SlotsPerEpoch a.preset := by
      cases a.preset <;> decide
    have hslot_lt : stateSlot m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    rw [hs2_r8_raw, hs1_r8, hmod, currentEpoch_eq_shift]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
  -- i2: mov buildersCountOffset(%rdi), %rcx at 0x08 (8)
  have hf8 : e.fetch s2 = some (i2 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 8 (i2 a.preset)
      hs2_load hs2_rip rfl (by simp [i2, hsz])
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i2 a.preset) s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (buildersCount m a)),
      rip := e.base + 15#64 } := by
    have hs2_rdi : s2.regs.get .rdi = addr a.state := by
      rw [hs2_reg .rdi (by decide), hs1]; exact (regs_set_ne _ _ _ (by decide) _).trans hrdi0
    have ha2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
        s2 (s2.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
      simp [Ea.addr, Ea.offset, hs2_rdi, ← BitVec.ofNat_add]
    have hv2 : s2.mem.readSize .q (addr (a.state + buildersCountOffset a.preset)) =
        BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs2_mem]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_builders_count a hfit_st)
    rw [hs3_raw]; dsimp only [i2]
    rw [step_mov_reg_mem_q s2 .rcx _ 7 hs2_live rfl, ha2, hv2, hs2_rip, BitVec.add_assoc]; congr 1
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 15#64 := by rw [hs3]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: mov buildersOffset(%rdi), %rdx at 0x0f (15)
  have hf15 : e.fetch s3 = some (i3 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 15 (i3 a.preset)
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i3 a.preset) s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rdx (BitVec.ofNat 64 (buildersPartOffset m a)),
      rip := e.base + 22#64 } := by
    have hs3_rdi : s3.regs.get .rdi = addr a.state := by
      rw [hs3]; dsimp only; rw [regs_set_ne _ _ _ (by decide), hs2_reg .rdi (by decide), hs1]
      exact (regs_set_ne _ _ _ (by decide) _).trans hrdi0
    have ha3 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) }
        s3 (s3.rip + 7#64) = addr (a.state + buildersOffset a.preset) := by
      simp [Ea.addr, Ea.offset, hs3_rdi, ← BitVec.ofNat_add]
    have hv3 : s3.mem.readSize .q (addr (a.state + buildersOffset a.preset)) =
        BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs3_mem]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 (fits_builders_off a hfit_st)
    rw [hs4_raw]; dsimp only [i3]
    rw [step_mov_reg_mem_q s3 .rdx _ 7 hs3_live rfl, ha3, hv3, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
  have hs4_rip : s4.rip = e.base + 22#64 := by rw [hs4]
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
  -- i4: add %rdi, %rdx at 0x16 (22)
  have hf22 : e.fetch s4 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 22 i4
      hs4_load hs4_rip rfl (by simp [i4, hsz])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs5_step := step_add_reg_reg_q s4 .rdx .rdi 3 hs4_live
  have hs5_r' : X86.step i4 s4 = s5 := hs5_raw.symm; dsimp only [i4] at hs5_r'; dsimp only at hs5_step; rw [hs5_r'] at hs5_step
  obtain ⟨hs5_live, hs5_mem_eq, hs5_rip_raw, hs5_df_raw, hs5_rdx_raw, hs5_reg⟩ := hs5_step
  have hs5_mem : s5.mem = e.cpu.mem := hs5_mem_eq.trans hs4_mem
  have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
  have hs5_rip : s5.rip = e.base + 25#64 := by rw [hs5_rip_raw, hs4_rip, BitVec.add_assoc]; congr 1
  -- i5: xor %eax, %eax at 0x19 (25)
  have hf25 : e.fetch s5 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 25 i5
      hs5_load hs5_rip rfl (by simp [i5, hsz])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hs6_step := step_xor_d_self s5 .rax 2 hs5_live
  have hs6_r' : X86.step i5 s5 = s6 := hs6_raw.symm; dsimp only [i5] at hs6_r'; dsimp only at hs6_step; rw [hs6_r'] at hs6_step
  obtain ⟨hs6_live, hs6_mem_eq, hs6_rip_raw, hs6_df_raw, hs6_rax_raw, hs6_reg⟩ := hs6_step
  have hs6_mem : s6.mem = e.cpu.mem := hs6_mem_eq.trans hs5_mem
  have hs6_rip : s6.rip = e.base + 27#64 := by rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
  have hs6_df : s6.flags.df = false := by
    rw [hs6_df_raw, hs5_df_raw, hs4, hs3, hs2_df_raw, hs1]; exact hdf0
  have hs6_r8 : s6.regs.get .r8 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hs6_reg .r8 (by decide), hs5_reg .r8 (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide)]
    exact hs2_r8
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (buildersCount m a) := by
    rw [hs6_reg .rcx (by decide), hs5_reg .rcx (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_same]
  have hs6_rdx : s6.regs.get .rdx = addr (builderAddr m a 0) := by
    have hs4_rdx : s4.regs.get .rdx = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs4, regs_set_same]
    have hs4_rdi : s4.regs.get .rdi = addr a.state := by
      rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide),
        hs2_reg .rdi (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      exact hrdi0
    rw [hs6_reg .rdx (by decide), hs5_rdx_raw, hs4_rdx, hs4_rdi]
    unfold builderAddr addr
    rw [Nat.mul_zero, Nat.add_zero, BitVec.add_comm, ← BitVec.ofNat_add]
  have hs6_rsi : s6.regs.get .rsi = addr a.out := by
    rw [hs6_reg .rsi (by decide), hs5_reg .rsi (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsi (by decide), hs1,
      regs_set_ne _ _ _ (by decide)]
    exact hrsi0
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6_reg .rsp (by decide), hs5_reg .rsp (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1,
      regs_set_ne _ _ _ (by decide)]
  have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : ∀ r ∈ [GPR.rax, .rcx, .rdx, .r8], g ≠ r := by
      intro r hr
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl <;> decide
    rw [hs6_reg g (hne .rax (by simp)), hs5_reg g (hne .rdx (by simp)),
      hs4, regs_set_ne _ _ _ (hne .rdx (by simp)).symm,
      hs3, regs_set_ne _ _ _ (hne .rcx (by simp)).symm,
      hs2_reg g (hne .r8 (by simp)),
      hs1, regs_set_ne _ _ _ (hne .r8 (by simp)).symm]
  -- Loop from 0 to buildersCount m a
  have hloop := loop_eval e m a hfetch hload0 hmem0 hfit_part (buildersCount m a) 0
    (by omega) s6 hs6_live hs6_rip hs6_mem hs6_df hs6_r8 hs6_rcx hs6_rax_raw hs6_rdx
    hs6_rsi hs6_rsp hs6_cs
  obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = (loopInstrs m a 0 (buildersCount m a)).foldl (fun st i => X86.step i st) s6 := ⟨_, rfl⟩
  rw [← hsf_eq] at hloop
  rcases hloop with ⟨hloop_run, hloop_nc, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax,
    hsf_rsi, hsf_rsp, hsf_cs, hloop_obs_rsp, hsf_acc⟩
  have hsf_load : bytesLoaded (presetBytes a.preset) e.base sf.mem := by rw [hsf_mem]; exact hload0
  -- Epilogue: i15: mov %rax, (%rsi) at 0x36 (54)
  have hf54 : e.fetch sf = some i15 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sf 54 i15
      hsf_load hsf_rip rfl (by simp [i15, hsz])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i15 sf := ⟨_, rfl⟩
  have ha15 : Ea.addr { base := some .rsi } sf (sf.rip + 3#64) = addr a.out := by
    simp [Ea.addr, Ea.offset, hsf_rsi]
  have hs7 : s7 = { sf with
      mem := sf.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a)),
      rip := e.base + 57#64 } := by
    rw [hs7_raw]; dsimp only [i15]
    rw [step_mov_mem_reg_q sf _ .rax 3 hsf_live rfl, ha15, hsf_rax, newBuilderIndex_eq_findRem,
      hsf_rip, BitVec.add_assoc]; congr 1
  have hs7_live : s7.ms = none := by rw [hs7]; exact hsf_live
  have hs7_rip : s7.rip = e.base + 57#64 := by rw [hs7]
  have hdisj_out : ∀ p, Within a.out 8 p → ¬(p - e.base).toNat < (presetBytes a.preset).size := by
    intro p hp hc
    apply hadm.dataApart p hp
    change (p - e.base).toNat < e.textSize
    rw [hts60]; simpa [hsz] using hc
  have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by
    rw [hs7, hsf_mem]
    exact bytesLoaded_of_writeSize_q hload0 hfit_out hdisj_out
  -- i16: xor %eax, %eax at 0x39 (57)
  have hf57 : e.fetch s7 = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 57 i16
      hs7_load hs7_rip rfl (by simp [i16, hsz])
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i16 s7 := ⟨_, rfl⟩
  have hs8_step := step_xor_d_self s7 .rax 2 hs7_live
  have hs8_r' : X86.step i16 s7 = s8 := hs8_raw.symm; dsimp only [i16] at hs8_r'; dsimp only at hs8_step; rw [hs8_r'] at hs8_step
  obtain ⟨hs8_live, hs8_mem_eq, hs8_rip_raw, hs8_df_raw, hs8_rax_raw, hs8_reg⟩ := hs8_step
  have hs8_rip : s8.rip = e.base + 59#64 := by rw [hs8_rip_raw, hs7_rip, BitVec.add_assoc]; congr 1
  have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem_eq]; exact hs7_load
  -- i17: ret at 0x3b (59)
  have hf59 : e.fetch s8 = some i17 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 59 i17
      hs8_load hs8_rip rfl (by simp [i17, hsz])
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs8_reg .rsp (by decide), hs7]; exact hsf_rsp
  have hret_can : canonical (s8.mem.readSize .q (s8.regs.get .rsp)) = true := by
    rw [hs8_mem_eq, hs7, hsf_mem, hs8_rsp]
    rw [readSize_q_writeSize_q_rsp e.cpu.mem e m a a.out _ hfit_out hbound8 hadm.stackFits
      hadm.stackApart (fun _ hw => hw)]
    exact hadm.returnCanonical
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i17 s8 := ⟨_, rfl⟩
  have hs9 : s9 = { s8.setReg .q .rsp (s8.regs.get .rsp + 8) with
      rip := s8.mem.readSize .q (s8.regs.get .rsp) } := by
    rw [hs9_raw]; dsimp only [i17]
    exact step_ret_taken (by simp [Live, hs8_live]) (by simpa [Cpu.readMem] using hret_can)
  -- Assemble full run & trace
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
  have hpr3 : Run e.fetch s3 [(s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 := .step hs3_live hf15 (hs4_raw ▸ hpr4)
  have hpr2 : Run e.fetch s2 [(s2.rip, i2 a.preset), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 := .step hs2_live hf8 (hs3_raw ▸ hpr3)
  have hpr1 : Run e.fetch s1 [(s1.rip, i1 a.preset), (s2.rip, i2 a.preset), (s3.rip, i3 a.preset), (s4.rip, i4), (s5.rip, i5)] s6 := .step hs1_live hf4 (hs2_raw ▸ hpr2)
  have hpre_run : Run e.fetch e.cpu
      ((observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)) s6 := by
    rw [hpre_obs]
    exact .step hlive0 hf0 (hs1_raw ▸ hpr1)
  have htail_obs : observe sf [i15, i16, i17] = [(sf, i15), (s7, i16), (s8, i17)] := by
    simp only [observe, ← hs7_raw, ← hs8_raw]
  have htr2 : Run e.fetch s8 [(s8.rip, i17)] s9 := hs9_raw ▸ .step hs8_live hf59 (.nil _)
  have htr1 : Run e.fetch s7 [(s7.rip, i16), (s8.rip, i17)] s9 := .step hs7_live hf57 (hs8_raw ▸ htr2)
  have htail_run : Run e.fetch sf
      ((observe sf [i15, i16, i17]).map fun x => (x.1.rip, x.2)) s9 := by
    rw [htail_obs]
    exact .step hsf_live hf54 (hs7_raw ▸ htr1)
  let preTrace := (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]).map fun x => (x.1.rip, x.2)
  let loopTrace := (observe s6 (loopInstrs m a 0 (buildersCount m a))).map fun x => (x.1.rip, x.2)
  let tailTrace := (observe sf [i15, i16, i17]).map fun x => (x.1.rip, x.2)
  have hrun_full : Run e.fetch e.cpu (preTrace ++ loopTrace ++ tailTrace) s9 :=
    Run.append (Run.append hpre_run hloop_run) htail_run
  have hpre_nc : ∀ x ∈ [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5],
      isReturn x = false ∧ isCall x = false := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isReturn, isCall, i0, i1, i2, i3, i4, i5]
  have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++ [(sf.rip, i15), (s7.rip, i16)],
      isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | (rfl | rfl)
    · have h := hpre_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
    · have h := hloop_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
    · exact ⟨by simp [isCall, i15], by simp [isReturn, i15]⟩
    · exact ⟨by simp [isCall, i16], by simp [isReturn, i16]⟩
  have htail_trace_eq : tailTrace = [(sf.rip, i15), (s7.rip, i16)] ++ [(s8.rip, i17)] := by
    simp [tailTrace, htail_obs]
  have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
    rw [htail_trace_eq, ← List.append_assoc]
    exact closes_append_ret hnc_pre (by simp [isReturn, i17])
  have hobs_full : observe e.cpu (fullInstrs m a) =
      observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5] ++
      observe s6 (loopInstrs m a 0 (buildersCount m a)) ++
      observe sf [i15, i16, i17] := by
    rw [fullInstrs, observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, ← hsf_eq]
  have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
    simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
    rw [observe_map_snd, observe_map_snd, observe_map_snd]
    simp [fullInstrs]
  have hfold_full : (fullInstrs m a).foldl (fun st i => X86.step i st) e.cpu = s9 := by
    have hfold := run_foldl_eq hrun_full
    rwa [hmap_full] at hfold
  have hacc_pre : accessList (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]) =
      [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
       ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
    have ha0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 beaconStateSlotOffset }
        e.cpu (e.cpu.rip + 4#64) = addr (a.state + beaconStateSlotOffset) := by
      simp [Ea.addr, Ea.offset, hrdi0, ← BitVec.ofNat_add]
    have ha2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
        s2 (s2.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
      have hs2_rdi : s2.regs.get .rdi = addr a.state := by
        rw [hs2_reg .rdi (by decide), hs1]; exact (regs_set_ne _ _ _ (by decide) _).trans hrdi0
      simp [Ea.addr, Ea.offset, hs2_rdi, ← BitVec.ofNat_add]
    have ha3 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) }
        s3 (s3.rip + 7#64) = addr (a.state + buildersOffset a.preset) := by
      have hs3_rdi : s3.regs.get .rdi = addr a.state := by
        rw [hs3]; dsimp only; rw [regs_set_ne _ _ _ (by decide), hs2_reg .rdi (by decide), hs1]
        exact (regs_set_ne _ _ _ (by decide) _).trans hrdi0
      simp [Ea.addr, Ea.offset, hs3_rdi, ← BitVec.ofNat_add]
    rw [hpre_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i0, i1, i2, i3, i4, i5, ha0, ha2, ha3,
      List.append_nil]
    rfl
  have hacc_tail : accessList (observe sf [i15, i16, i17]) =
      [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    rw [htail_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i15, i16, i17, ha15, hs8_rsp]
    rfl
  have hacc_full : accessList (observe e.cpu (fullInstrs m a)) = fullAccesses m a (e.cpu.regs.get .rsp) := by
    rw [hobs_full]
    simp only [accessList, List.flatMap_append]
    change accessList (observe e.cpu [i0, i1 a.preset, i2 a.preset, i3 a.preset, i4, i5]) ++
        accessList (observe s6 (loopInstrs m a 0 (buildersCount m a))) ++
        accessList (observe sf [i15, i16, i17]) = fullAccesses m a (e.cpu.regs.get .rsp)
    rw [hacc_pre, hsf_acc, hacc_tail]
    rfl
  have hproj_reads : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).reads =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap_full, hacc_full]
  have hproj_writes : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).writes =
      (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    simp only [project, dataBytes, hmap_full, hacc_full]
  have hproj_calls : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).calls = [] := by
    simp only [project, hmap_full]
    apply calls_eq_nil_of_no_call
    intro y hy
    have hy' := observe_mem_snd hy
    simp only [fullInstrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with ((h | h | h | h | h | h) | hl) | (h | h | h)
    · rw [h]; simp [isCall, i0]
    · rw [h]; simp [isCall, i1]
    · rw [h]; simp [isCall, i2]
    · rw [h]; simp [isCall, i3]
    · rw [h]; simp [isCall, i4]
    · rw [h]; simp [isCall, i5]
    · exact (hloop_nc y.snd hl).2
    · rw [h]; simp [isCall, i15]
    · rw [h]; simp [isCall, i16]
    · rw [h]; simp [isCall, i17]
  have hproj_steps : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).steps = (fullInstrs m a).length := by
    simp [project, ← hmap_full]
  -- Guarantees
  have hs9_mem : ∀ p, s9.mem.read p = (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a))).read p := by
    intro p; rw [hs9]; dsimp only [Cpu.setReg]; rw [hs8_mem_eq, hs7, hsf_mem]
  have hst : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).status = Status.OK := by
    simp only [project, Status.OK, hs9, Cpu.setReg]
    rw [regs_set_ne _ _ _ (by decide), hs8_rax_raw]; rfl
  have hguar_result : spec.result m a (project e s9 (preTrace ++ loopTrace ++ tailTrace)).status
      (project e s9 (preTrace ++ loopTrace ++ tailTrace)).after := by
    refine ⟨hst, newBuilderIndex_lt m a, ?_⟩
    change u64At (fun p => s9.mem.read p) a.out = newBuilderIndex m a
    have heq_mem : (fun p => s9.mem.read p) =
        (fun p => (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a))).read p) :=
      funext hs9_mem
    rw [heq_mem]
    change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a)) 8).read a.out 8 =
      newBuilderIndex m a
    rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (newBuilderIndex m a)) hfit_out,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (newBuilderIndex_lt m a)]
  have hguar_writes : ∀ p ∈ (project e s9 (preTrace ++ loopTrace ++ tailTrace)).writes,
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
    · have hw := loopAccesses_writes_empty m a (buildersCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hfit_out hj)
    · rw [h] at hacc_w; simp at hacc_w
  have hguar_reads : ∀ p ∈ (project e s9 (preTrace ++ loopTrace ++ tailTrace)).reads,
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
      exact Or.inl (Or.inl (within_state_field a hfit_st (slot_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hfit_st (builders_count_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_state_field a hfit_st (builders_offset_fits a.preset) j hj))
    · exact Or.inl (loopAccesses_reads_subset m a (buildersCount m a) 0 acc (by omega) hfit_part hlp p hp_acc)
    · rw [h] at hacc_r; simp at hacc_r
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact absurd (stack_slot_of_add hbound8 hadm.stackFits hj) hnot_st
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      (project e s9 (preTrace ++ loopTrace ++ tailTrace)).after p = m p := by
    intro p hnw _ _
    change s9.mem.read p = m p
    rw [hs9_mem, writeSize_q_unchanged e.cpu.mem a.out _ hfit_out p hnw, hmem0 p]
  have hguar_stack : (project e s9 (preTrace ++ loopTrace ++ tailTrace)).stack ≤ spec.stackBound .x86_64 m a := by
    have hne : observe e.cpu (fullInstrs m a) ≠ [] := by
      rw [hobs_full]; simp [hpre_obs]
    have hconst : ∀ y ∈ observe e.cpu (fullInstrs m a), (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
      intro y hy
      rw [hobs_full, List.mem_append, List.mem_append] at hy
      have hy_rsp : y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        rcases hy with (hy | hy) | hy
        · rw [hpre_obs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rw [hs1, regs_set_ne _ _ _ (by decide)]
          · rw [hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
          · rw [hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
          · rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide),
              hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
          · rw [hs5_reg .rsp (by decide), hs4, regs_set_ne _ _ _ (by decide), hs3,
              regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
        · exact hloop_obs_rsp y hy
        · rw [htail_obs] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact hsf_rsp
          · rw [hs7]; exact hsf_rsp
          · exact hs8_rsp
      rw [hy_rsp]
      have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    have hsu := stackUse_eq_of_const e (observe e.cpu (fullInstrs m a)) 8 hconst hne
    simp only [project, hmap_full, hsu]
    simp [spec, GetIndexForNewBuilder.spec]
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a
      (project e s9 (preTrace ++ loopTrace ++ tailTrace)) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by rw [hproj_calls]; simp
      effects := by simp [project, spec, GetIndexForNewBuilder.spec]
      stack := hguar_stack
      steps := by rw [hproj_steps]; exact fullInstrs_length_le m a }
  have hret : Returned e s9 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs9, hs8_mem_eq, hs7, hsf_mem, hs8_rsp]
      rw [readSize_q_writeSize_q_rsp e.cpu.mem e m a a.out _ hfit_out hbound8 hadm.stackFits
        hadm.stackApart (fun _ hw => hw)]
    · rw [hs9]; change (s8.regs.set .rsp (s8.regs.get .rsp + 8)).get .rsp = _; rw [regs_set_same, hs8_rsp]
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs9]; change (s8.regs.set .rsp _).get g = _; rw [regs_set_ne _ .rsp g hne_rsp.symm, hs8_reg g hne_rax, hs7]
      exact hsf_cs g hg
    · rw [hs9]; dsimp only [Cpu.setReg]; rw [hs8_df_raw, hs7, hsf_df]
  exact ⟨s9, preTrace ++ loopTrace ++ tailTrace, hrun_full, hcloses, hguar, hret,
    hproj_reads, hproj_writes, hproj_calls, hproj_steps⟩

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
  have hslot_eq : stateSlot m₁ a = stateSlot m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (slot_offset_fits a.preset) j hj))
      (fun h => h)
  have hcur_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    unfold currentEpoch; rw [hslot_eq]
  have hbo_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_offset_fits a.preset) j hj))
      (fun h => h)
  have hbc_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (builders_count_offset_fits a.preset) j hj))
      (fun h => h)
  have hwe_eq : ∀ i < buildersCount m₁ a,
      builderWithdrawableEpoch m₁ a i = builderWithdrawableEpoch m₂ a i := by
    intro i hi
    unfold builderWithdrawableEpoch
    rw [show builderAddr m₂ a i = builderAddr m₁ a i from by simp only [builderAddr, hbo_eq]]
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (within_builder_field_add m₁ a hfit_part hi (by decide) j hj))
      (fun h => h)
  have hbal_eq : ∀ i < buildersCount m₁ a,
      builderBalance m₁ a i = builderBalance m₂ a i := by
    intro i hi
    unfold builderBalance
    rw [show builderAddr m₂ a i = builderAddr m₁ a i from by simp only [builderAddr, hbo_eq]]
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (within_builder_field_add m₁ a hfit_part hi (by decide) j hj))
      (fun h => h)
  have hloop_eq : ∀ rem idx, idx + rem ≤ buildersCount m₁ a →
      loopInstrs m₁ a idx rem = loopInstrs m₂ a idx rem ∧
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; constructor <;> rfl
    | succ rem ih =>
      intro idx hsum
      have hidx : idx < buildersCount m₁ a := by omega
      obtain ⟨hih1, hih2⟩ := ih (idx + 1) (by omega)
      have hba : builderAddr m₁ a idx = builderAddr m₂ a idx := by simp only [builderAddr, hbo_eq]
      constructor
      · dsimp only [loopInstrs]
        rw [hwe_eq idx hidx, hcur_eq, hbal_eq idx hidx, hih1]
      · dsimp only [loopAccesses]
        rw [hwe_eq idx hidx, hcur_eq, hbal_eq idx hidx, hba, hih2]
  have h0 := hloop_eq (buildersCount m₁ a) 0 (by omega)
  have hfull_eq : fullInstrs m₁ a = fullInstrs m₂ a := by
    simp only [fullInstrs, hbc_eq]
    rw [← hbc_eq, h0.1]
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  have hacc_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    simp only [fullAccesses, hbc_eq, hrsp]
    rw [← hbc_eq, h0.2]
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
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, hstp1, hstp2, hacc_eq, hfull_eq]
  refine ⟨List.filter_congr fun p _ => hpred_eq p, List.filter_congr fun p _ => hpred_eq p,
    rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes1
  let mem : Mem := mem0.writeSize .q (addr (a.state + buildersOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let regs : Regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.out)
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
    have hsz : bytes1.size = 60 := by decide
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
        have hsz : bytes1.size = 60 := by decide
        have hklt : k.val < 60 := by simpa [hsz] using k.isLt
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
      ?_, ?_, ?_, by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes buildersCountOffset buildersOffset; decide), ?_⟩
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
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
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
          · change ¬(p - 0x10000#64).toNat < 60
            bv_omega
          · dsimp only [spec, GetIndexForNewBuilder.spec, readable]
            rw [hpart_off, hpart_cnt]
            unfold Within a beaconStateMinBytes buildersCountOffset buildersOffset
            bv_omega
          · dsimp only [spec, GetIndexForNewBuilder.spec, writable]
            unfold Within a; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 60
          unfold Within a at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.Proofs.X86_64.lantern_get_index_for_new_builder

namespace Lantern.X86_64.lantern_get_index_for_new_builder

abbrev machine := Lantern.Proofs.X86_64.lantern_get_index_for_new_builder.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_index_for_new_builder.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_get_index_for_new_builder.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_get_index_for_new_builder.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_get_index_for_new_builder.nonVacuity

end Lantern.X86_64.lantern_get_index_for_new_builder
