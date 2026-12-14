import LanternReference.GetBalanceAfterWithdrawals
import LanternModels.X86_64.lantern_get_balance_after_withdrawalsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_balance_after_withdrawals` (`fork` object, 70 bytes,
presets `mainnet` and `minimal`, all 5 forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBalanceAfterWithdrawals.spec
abbrev argsList := Lantern.Reference.GetBalanceAfterWithdrawals.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  14 + 9 * withdrawalsCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 70 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i1 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0x10#64 }), 4⟩
private def i2 : Instr := ⟨.lea .q .r9 { base := some .rdx, disp := 0x18#64 }, 4⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i4 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def i5 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private def i6 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r9, disp := 0x8#64 }), 4⟩
private def i7 : Instr := ⟨.jcc .ne 0x6#64, 2⟩
private def i8 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r9, disp := 0x28#64 }), 4⟩
private def i9 : Instr := ⟨.jcc .b 0x22#64, 2⟩
private def i10 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 0x30#64), 4⟩
private def i11 : Instr := ⟨.un .dec .q (.reg .r8), 3⟩
private def i12 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private def i13 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset p) }), 7⟩
private def i14 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i15 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .r8, index := some .rsi, scale := .s8 }), 4⟩
private def i16 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩
private def i17 : Instr := ⟨.jcc .b 0x6#64, 2⟩
private def i18 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
private def i19 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i20 : Instr := ⟨.ret, 1⟩
private def i21 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i0
  | 0x03 => some i1
  | 0x07 => some i2
  | 0x0b => some i3
  | 0x0d => some i4
  | 0x10 => some i5
  | 0x12 => some i6
  | 0x16 => some i7
  | 0x18 => some i8
  | 0x1c => some i9
  | 0x1e => some i10
  | 0x22 => some i11
  | 0x25 => some i12
  | 0x27 => some (i13 p)
  | 0x2e => some i14
  | 0x31 => some i15
  | 0x35 => some i16
  | 0x38 => some i17
  | 0x3a => some i18
  | 0x3d => some i19
  | 0x3f => some i20
  | 0x40 => some i21
  | 0x45 => some i20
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

private theorem addr_add_nat_mod (x k : Nat) :
    addr x + BitVec.ofNat 64 k = addr (x + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, addr, BitVec.toNat_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod]

private theorem balances_offset_fits (p : Preset) :
    balancesOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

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

private theorem within_val_idx (a : Args) (hfit : Fits a.validator_index 8)
    (j : Nat) (hj : j < 8) :
    Within a.validator_index 8 (addr a.validator_index + BitVec.ofNat 64 j) := by
  have hadd : addr a.validator_index + BitVec.ofNat 64 j = addr (a.validator_index + j) :=
    addr_add_nat _ j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.validator_index + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_val_idx_add (a : Args) (hfit : Fits a.validator_index 8)
    (j : Nat) (hj : j < 8) :
    Within a.validator_index 8 (addr (a.validator_index + j)) := by
  have hlt : a.validator_index + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_withdrawals_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {off : Nat} (hoff : off + 8 ≤ withdrawalsBytes m a.withdrawals)
    (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + off) + BitVec.ofNat 64 j) := by
  have hfit' : Fits (a.withdrawals + off) 8 := by unfold Fits at hfit ⊢; omega
  have hadd : addr (a.withdrawals + off) + BitVec.ofNat 64 j = addr (a.withdrawals + off + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + off + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_withdrawals_field_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {off : Nat} (hoff : off + 8 ≤ withdrawalsBytes m a.withdrawals)
    (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals) (addr (a.withdrawals + off + j)) := by
  have hlt : a.withdrawals + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_balance_at (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    {bidx : Nat} (hbidx : bidx < balancesCount m a)
    (j : Nat) (hj : j < 8) :
    Within (a.state + balancesPartOffset m a) (8 * balancesCount m a)
      (addr (balanceAddr m a bidx) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  have hlt_base : balanceAddr m a bidx + j < 2 ^ 64 := by
    unfold balanceAddr; omega
  have hadd : addr (balanceAddr m a bidx) + BitVec.ofNat 64 j = addr (balanceAddr m a bidx + j) :=
    addr_add_nat _ j (by omega)
  rw [hadd]
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_base]
  unfold balanceAddr
  omega

private theorem within_balance_at_add (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a))
    {bidx : Nat} (hbidx : bidx < balancesCount m a)
    (j : Nat) (hj : j < 8) :
    Within (a.state + balancesPartOffset m a) (8 * balancesCount m a)
      (addr (balanceAddr m a bidx + j)) := by
  unfold Fits at hfit
  have hlt_base : balanceAddr m a bidx + j < 2 ^ 64 := by
    unfold balanceAddr; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_base]
  unfold balanceAddr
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
      bv_omega
    rw [h8]
    bv_omega
  rw [heq]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem} {a : Nat}
    {v : Val} (hload : bytesLoaded bytes base mem) (hfit : Fits a 8)
    (hdisj : ∀ p, Within a 8 p → (p - base).toNat < bytes.size → False) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    have hsub : (base + BitVec.ofNat 64 k.val - base).toNat = k.val := by
      have hk64 : k.val < 2 ^ 64 := by have := hload.1; have := k.isLt; omega
      have hsub1 : base + BitVec.ofNat 64 k.val - base = BitVec.ofNat 64 k.val := by bv_omega
      rw [hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rw [hsub]; exact k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

private theorem readLE_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) →
      readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    have hr : readLE m₁ (a + 1) w = readLE m₂ (a + 1) w :=
      readLE_eq_of_agree m₁ m₂ (a + 1) w (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega))
    simp only [readLE, byteAt, h0, hr]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_eq_of_agree m₁ m₂ a 8 h

/-! ### Instruction Step Lemmas -/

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
    X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView .d (s.regs.get r) (Value.trunc .d v)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  exact step_mov_reg_imm .d r v (s := s) (len := len) (by simp [Live, hlive])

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

private theorem cc_b_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

private theorem accessList_append (l₁ l₂ : List (Cpu × Instr)) :
    accessList (l₁ ++ l₂) = accessList l₁ ++ accessList l₂ := by
  simp [accessList, List.flatMap_append]

/-! ### Trace & DataAccess Invariants -/

private def loopPreInstrs (m : Lantern.Reference.Memory) (a : Args) (acc : Nat) :
    Nat → Nat → List Instr
  | 0, _ => [i4, i5]
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [i4, i5, i6, i7, i8, i9, i10, i11, i12] ++
          loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)
      else
        [i4, i5, i6, i7, i8, i9, i21]
    else
      [i4, i5, i6, i7, i10, i11, i12] ++ loopPreInstrs m a acc rem (idx + 1)

private def tailPreInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  match expectedWithdrawn m a with
  | .error _ => []
  | .ok w =>
    if w ≤ targetBalance m a then
      [i13 a.preset, i14, i15, i16, i17, i18, i19]
    else
      [i13 a.preset, i14, i15, i16, i17, i21]

private def preRetInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0 ++ tailPreInstrs m a

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  preRetInstrs m a ++ [i20]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (acc : Nat) :
    Nat → Nat → List DataAccess
  | 0, _ => []
  | rem + 1, idx =>
    if withdrawalValidatorIndex m a idx = targetValidatorIndex m a then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        ⟨false, addr (withdrawalAddr a idx + 8), 8⟩ ::
        ⟨false, addr (withdrawalAddr a idx + 40), 8⟩ ::
        loopAccesses m a (acc + withdrawalAmount m a idx) rem (idx + 1)
      else
        [⟨false, addr (withdrawalAddr a idx + 8), 8⟩,
         ⟨false, addr (withdrawalAddr a idx + 40), 8⟩]
    else
      ⟨false, addr (withdrawalAddr a idx + 8), 8⟩ ::
      loopAccesses m a acc rem (idx + 1)

private def tailAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  match expectedWithdrawn m a with
  | .error _ => [⟨false, rsp0, 8⟩]
  | .ok w =>
    if w ≤ targetBalance m a then
      [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
       ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨false, rsp0, 8⟩]
    else
      [⟨false, addr (a.state + balancesOffset a.preset), 8⟩,
       ⟨false, addr (balanceAddr m a (targetValidatorIndex m a)), 8⟩,
       ⟨false, rsp0, 8⟩]

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr a.validator_index, 8⟩,
   ⟨false, addr (a.withdrawals + 16), 8⟩] ++
    loopAccesses m a 0 (withdrawalsCount m a) 0 ++
    tailAccesses m a rsp0

private theorem loopPreInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc rem idx, (loopPreInstrs m a acc rem idx).length ≤ 2 + 9 * rem
  | _, 0, _ => by simp [loopPreInstrs]
  | acc, rem + 1, idx => by
    unfold loopPreInstrs
    by_cases h1 : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [h1, ↓reduceIte]
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        have ih := loopPreInstrs_length_le m a (acc + withdrawalAmount m a idx) rem (idx + 1)
        omega
      · simp only [h2, ↓reduceIte, List.length_cons, List.length_nil]
        omega
    · simp only [h1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      have ih := loopPreInstrs_length_le m a acc rem (idx + 1)
      omega

private theorem tailPreInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (tailPreInstrs m a).length ≤ 7 := by
  unfold tailPreInstrs
  cases expectedWithdrawn m a with
  | error _ => simp
  | ok w =>
    by_cases hle : w ≤ targetBalance m a <;> simp [hle]

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  simp only [fullInstrs, preRetInstrs, stepBound, List.length_append, List.length_cons, List.length_nil]
  have h1 := loopPreInstrs_length_le m a 0 (withdrawalsCount m a) 0
  have h2 := tailPreInstrs_length_le m a
  omega

private theorem loopPreInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc rem idx x, x ∈ loopPreInstrs m a acc rem idx → isReturn x = false ∧ isCall x = false
  | _, 0, _, x, hx => by
    simp only [loopPreInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | acc, rem + 1, idx, x, hx => by
    unfold loopPreInstrs at hx
    by_cases h1 : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [h1, ↓reduceIte] at hx
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact loopPreInstrs_no_call_ret m a (acc + withdrawalAmount m a idx) rem (idx + 1) x hrest
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [h1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact loopPreInstrs_no_call_ret m a acc rem (idx + 1) x hrest

private theorem preRetInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ x ∈ preRetInstrs m a, isReturn x = false ∧ isCall x = false := by
  intro x hx
  simp only [preRetInstrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | hl) | ht
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact loopPreInstrs_no_call_ret m a 0 (withdrawalsCount m a) 0 x hl
  · unfold tailPreInstrs at ht
    cases h : expectedWithdrawn m a with
    | error _ => simp [h] at ht
    | ok w =>
      rw [h] at ht
      by_cases hle : w ≤ targetBalance m a
      · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc rem idx da, da ∈ loopAccesses m a acc rem idx → da.write = false
  | _, 0, _, da, hda => by simp [loopAccesses] at hda
  | acc, rem + 1, idx, da, hda => by
    unfold loopAccesses at hda
    by_cases h1 : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [h1, ↓reduceIte] at hda
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte, List.mem_cons] at hda
        rcases hda with rfl | rfl | hrest
        · rfl
        · rfl
        · exact loopAccesses_writes_empty m a (acc + withdrawalAmount m a idx) rem (idx + 1) da hrest
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl | rfl <;> rfl
    · simp only [h1, ↓reduceIte, List.mem_cons] at hda
      rcases hda with rfl | hrest
      · rfl
      · exact loopAccesses_writes_empty m a acc rem (idx + 1) da hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ acc rem idx da,
      idx + rem ≤ withdrawalsCount m a →
      Fits a.withdrawals (withdrawalsBytes m a.withdrawals) →
      da ∈ loopAccesses m a acc rem idx →
      ∀ p ∈ da.addresses, spec.readable m a p := by
  intro acc rem
  induction rem generalizing acc with
  | zero => intro idx da _ _ hda; simp [loopAccesses] at hda
  | succ rem ih =>
    intro idx da hle hfit_w hda p hp
    have hidx_lt : idx < listCount m a.withdrawals := by dsimp only [withdrawalsCount] at hle; omega
    have hoff_vi : 24 + idx * withdrawalStride + 8 + 8 ≤ withdrawalsBytes m a.withdrawals := by
      unfold withdrawalsBytes withdrawalStride at hfit_w ⊢
      have hm := Nat.mul_le_mul_right 48 (by omega : idx + 1 ≤ listCount m a.withdrawals)
      omega
    have hoff_amt : 24 + idx * withdrawalStride + 40 + 8 ≤ withdrawalsBytes m a.withdrawals := by
      unfold withdrawalsBytes withdrawalStride at hfit_w ⊢
      have hm := Nat.mul_le_mul_right 48 (by omega : idx + 1 ≤ listCount m a.withdrawals)
      omega
    unfold loopAccesses at hda
    by_cases h1 : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · simp only [h1, ↓reduceIte] at hda
      by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
      · simp only [h2, ↓reduceIte, List.mem_cons] at hda
        rcases hda with rfl | rfl | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (by
            have hw := within_withdrawals_field m a hfit_w hoff_vi j hj
            simpa [withdrawalAddr, Nat.add_assoc] using hw)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (by
            have hw := within_withdrawals_field m a hfit_w hoff_amt j hj
            simpa [withdrawalAddr, Nat.add_assoc] using hw)))
        · exact ih (acc + withdrawalAmount m a idx) (idx + 1) da (by omega) hfit_w hrest p hp
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (by
            have hw := within_withdrawals_field m a hfit_w hoff_vi j hj
            simpa [withdrawalAddr, Nat.add_assoc] using hw)))
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inr (Or.inr (by
            have hw := within_withdrawals_field m a hfit_w hoff_amt j hj
            simpa [withdrawalAddr, Nat.add_assoc] using hw)))
    · simp only [h1, ↓reduceIte, List.mem_cons] at hda
      rcases hda with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (Or.inr (by
          have hw := within_withdrawals_field m a hfit_w hoff_vi j hj
          simpa [withdrawalAddr, Nat.add_assoc] using hw)))
      · exact ih acc (idx + 1) da (by omega) hfit_w hrest p hp

private theorem ea_addr_base_idx_s8 (s : Cpu) (b idx : GPR) (rip : Val) :
    Ea.addr { base := some b, index := some idx, scale := .s8 } s rip =
      s.regs.get b + s.regs.get idx * 8#64 := by
  simp [Ea.addr, Ea.offset, Scale.toVal]

/-! ### Loop, Pre, Tail, and Ret Evaluation -/

private theorem loop_pre_cmp (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (rem idx acc : Nat) (s : Cpu)
    (hidx_lt : idx + (rem + 1) = withdrawalsCount m a)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + 13#64)
    (hmem : s.mem = e.cpu.mem)
    (hdf : s.flags.df = false)
    (hrdi : s.regs.get .rdi = addr a.state)
    (hrsi : s.regs.get .rsi = addr (targetValidatorIndex m a))
    (hrcx : s.regs.get .rcx = addr a.out)
    (hr8 : s.regs.get .r8 = BitVec.ofNat 64 (rem + 1))
    (hr9 : s.regs.get .r9 = addr (withdrawalAddr a idx))
    (hrax : s.regs.get .rax = BitVec.ofNat 64 acc)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g, g ∈ sysvCalleeSaved → s.regs.get g = e.cpu.regs.get g) :
    ∃ s1 s2 s3,
      s1 = X86.step i4 s ∧ s2 = X86.step i5 s1 ∧ s3 = X86.step i6 s2 ∧
      e.fetch s = some i4 ∧ e.fetch s1 = some i5 ∧ e.fetch s2 = some i6 ∧
      s1.ms = none ∧ s2.ms = none ∧
      s3.ms = none ∧ s3.rip = e.base + 22#64 ∧ s3.mem = e.cpu.mem ∧ s3.flags.df = false ∧
      s3.flags = Flags.sub .q (addr (targetValidatorIndex m a))
        (addr (withdrawalValidatorIndex m a idx)) s2.flags ∧
      s3.regs.get .rdi = addr a.state ∧
      s3.regs.get .rsi = addr (targetValidatorIndex m a) ∧
      s3.regs.get .rcx = addr a.out ∧
      s3.regs.get .r8 = BitVec.ofNat 64 (rem + 1) ∧
      s3.regs.get .r9 = addr (withdrawalAddr a idx) ∧
      s3.regs.get .rax = BitVec.ofNat 64 acc ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g, g ∈ sysvCalleeSaved → s3.regs.get g = e.cpu.regs.get g) ∧
      s1.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      Ea.addr { base := some .r9, disp := 0x8#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
        addr (withdrawalAddr a idx + 8) := by
  have hsz := presetBytes_size a.preset
  have hrem_lt : rem + 1 < 2 ^ 64 := by
    have hcnt_lt := GetBalanceAfterWithdrawals.u64At_lt m (a.withdrawals + 16)
    change withdrawalsCount m a < 2 ^ 64 at hcnt_lt
    omega
  have hidx_cnt : idx < listCount m a.withdrawals := by dsimp only [withdrawalsCount] at hidx_lt; omega
  have hmul_le : (idx + 1) * 48 ≤ listCount m a.withdrawals * 48 :=
    Nat.mul_le_mul_right 48 (by omega)
  have hwa_fit : withdrawalAddr a idx + 48 ≤ 2 ^ 64 := by
    unfold Fits withdrawalsBytes withdrawalStride at hfit_w
    unfold withdrawalAddr withdrawalStride
    have hsucc : idx * 48 + 48 = (idx + 1) * 48 := by omega
    omega
  have hf13 : e.fetch s = some i4 := by
    rw [hfetch]
    have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 13 i4 hm hrip
      rfl (by simp [i4, hsz])
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i4 s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      flags := Flags.logic .q (Value.trunc .q (s.getReg .q .r8 &&& s.getReg .q .r8))
        (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
      rip := e.base + 16#64 } := by
    rw [hs1_raw]; dsimp only [i4]
    rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]
    have h16 : s.rip + BitVec.ofNat 64 3 = e.base + 16#64 := by
      rw [hrip, BitVec.add_assoc]; congr 1
    rw [h16]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
  have hs1_rip : s1.rip = e.base + 16#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hf16 : e.fetch s1 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 16 i5
      hs1_load hs1_rip rfl (by simp [i5, hsz])
  have hcc5 : Cc.eval .e s1.flags = false := by
    rw [hs1]; dsimp only
    rw [getReg_q, hr8, cc_e_test_self_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
    simp
  have hcan39 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
    rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 39 (by rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i5 s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with rip := e.base + 18#64 } := by
    rw [hs2_raw]; dsimp only [i5]
    rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan39), hcc5]
    have h18 : s1.rip + BitVec.ofNat 64 2 = e.base + 18#64 := by
      rw [hs1_rip, BitVec.add_assoc]; congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, h18]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 18#64 := by rw [hs2]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hf18 : e.fetch s2 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 18 i6
      hs2_load hs2_rip rfl (by simp [i6, hsz])
  have hea6 : Ea.addr { base := some .r9, disp := 0x8#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
      addr (withdrawalAddr a idx + 8) := by
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte]
    have hr9_s2 : s2.regs.get .r9 = addr (withdrawalAddr a idx) := by
      rw [hs2, hs1]; exact hr9
    rw [hr9_s2, show (addr (withdrawalAddr a idx) + 0 : Val) = addr (withdrawalAddr a idx) from by simp]
    exact addr_add_nat_mod (withdrawalAddr a idx) 8
  have hread_vi : s2.mem.readSize .q (addr (withdrawalAddr a idx + 8)) =
      addr (withdrawalValidatorIndex m a idx) := by
    have hfit_vi : Fits (withdrawalAddr a idx + 8) 8 := by unfold Fits; omega
    rw [hs2_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_vi
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i6 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      flags := Flags.sub .q (addr (targetValidatorIndex m a))
        (addr (withdrawalValidatorIndex m a idx)) s2.flags,
      rip := e.base + 22#64 } := by
    rw [hs3_raw]; dsimp only [i6]
    rw [step_cmp_reg_mem_q s2 .rsi { base := some .r9, disp := 0x8#64 } 4 hs2_live rfl]
    have h22 : s2.rip + BitVec.ofNat 64 4 = e.base + 22#64 := by
      rw [hs2_rip, BitVec.add_assoc]; congr 1
    have hrsi_s2 : s2.getReg .q .rsi = addr (targetValidatorIndex m a) := by
      rw [getReg_q, hs2, hs1]; exact hrsi
    rw [hea6, hread_vi, hrsi_s2, h22]
  refine ⟨s1, s2, s3, hs1_raw, hs2_raw, hs3_raw, hf13, hf16, hf18, hs1_live, hs2_live,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hea6⟩
  · rw [hs3]; exact hs2_live
  · rw [hs3]
  · rw [hs3]; exact hs2_mem
  · rw [hs3, hs2, hs1]; exact hdf
  · rw [hs3]
  · rw [hs3, hs2, hs1]; exact hrdi
  · rw [hs3, hs2, hs1]; exact hrsi
  · rw [hs3, hs2, hs1]; exact hrcx
  · rw [hs3, hs2, hs1]; exact hr8
  · rw [hs3, hs2, hs1]; exact hr9
  · rw [hs3, hs2, hs1]; exact hrax
  · rw [hs3, hs2, hs1]; exact hrsp
  · intro g hg; rw [hs3, hs2, hs1]; exact hcs g hg
  · rw [hs1]; exact hrsp
  · rw [hs2, hs1]; exact hrsp

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    ∀ rem idx acc (s : Cpu),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      s.ms = none →
      s.rip = e.base + 13#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .rdi = addr a.state →
      s.regs.get .rsi = addr (targetValidatorIndex m a) →
      s.regs.get .rcx = addr a.out →
      s.regs.get .r8 = BitVec.ofNat 64 rem →
      s.regs.get .r9 = addr (withdrawalAddr a idx) →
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
           s_end.rip = e.base + 39#64 ∧
           s_end.regs.get .rdi = addr a.state ∧
           s_end.regs.get .rsi = addr (targetValidatorIndex m a) ∧
           s_end.regs.get .rcx = addr a.out ∧
           s_end.regs.get .rax = BitVec.ofNat 64 w
         | .error _ =>
           s_end.rip = e.base + 69#64 ∧
           s_end.regs.get .rax = 4#64) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hlive hrip hmem hdf hrdi hrsi hrcx hr8 hr9 hrax hrsp hcs
    have hsz := presetBytes_size a.preset
    have hf13 : e.fetch s = some i4 := by
      rw [hfetch]
      have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 13 i4 hm hrip
        rfl (by simp [i4, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i4 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        flags := Flags.logic .q (Value.trunc .q (s.getReg .q .r8 &&& s.getReg .q .r8))
          (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := e.base + 16#64 } := by
      rw [hs1_raw]; dsimp only [i4]
      rw [step_test_reg_reg .q .r8 .r8 (by simp [Live, hlive])]
      have h16 : s.rip + BitVec.ofNat 64 3 = e.base + 16#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [h16]
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = e.base + 16#64 := by rw [hs1]
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
    have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
    have hf16 : e.fetch s1 = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 16 i5
        hs1_load hs1_rip rfl (by simp [i5, hsz])
    have hcc5 : Cc.eval .e s1.flags = true := by
      rw [hs1]; dsimp only
      rw [getReg_q, hr8, cc_e_test_self_q]
      decide
    have hcan39 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 39 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i5 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 39#64 } := by
      rw [hs2_raw]; dsimp only [i5]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan39), hcc5]
      have h39 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + 39#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h39]
    have hobs : observe s [i4, i5] = [(s, i4), (s1, i5)] := by simp [observe, ← hs1_raw]
    have hfold : ([i4, i5] : List Instr).foldl (fun st i => X86.step i st) s = s2 := by
      simp [← hs1_raw, ← hs2_raw]
    refine ⟨s2, by simp only [loopPreInstrs]; exact hfold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopPreInstrs, hobs, List.map_cons, List.map_nil]
      exact .step hlive hf13 (hs1_raw ▸ .step hs1_live hf16 (hs2_raw ▸ .nil _))
    · rw [hs2]; exact hs1_live
    · rw [hs2]; exact hs1_mem
    · rw [hs2, hs1]; exact hdf
    · rw [hs2, hs1]; exact hrsp
    · intro g hg; rw [hs2, hs1]; exact hcs g hg
    · intro z hz
      simp only [loopPreInstrs, hobs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1]; exact hrsp
    · simp only [loopPreInstrs]
      rw [hobs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil,
        accessOf, dataAccesses, operandAccess, i4, i5, loopAccesses]
      rfl
    · simp only [withdrawnSumLoop]
      refine ⟨by rw [hs2], ?_, ?_, ?_, ?_⟩
      · rw [hs2, hs1]; exact hrdi
      · rw [hs2, hs1]; exact hrsi
      · rw [hs2, hs1]; exact hrcx
      · rw [hs2, hs1]; exact hrax
  | succ rem ih =>
    intro idx acc s hidx_lt hacc hlive hrip hmem hdf hrdi hrsi hrcx hr8 hr9 hrax hrsp hcs
    have hsz := presetBytes_size a.preset
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hcnt_lt := GetBalanceAfterWithdrawals.u64At_lt m (a.withdrawals + 16)
      change withdrawalsCount m a < 2 ^ 64 at hcnt_lt
      omega
    have hidx_cnt : idx < listCount m a.withdrawals := by dsimp only [withdrawalsCount] at hidx_lt; omega
    have hmul_le : (idx + 1) * 48 ≤ listCount m a.withdrawals * 48 :=
      Nat.mul_le_mul_right 48 (by omega)
    have hwa_fit : withdrawalAddr a idx + 48 ≤ 2 ^ 64 := by
      unfold Fits withdrawalsBytes withdrawalStride at hfit_w
      unfold withdrawalAddr withdrawalStride
      have hsucc : idx * 48 + 48 = (idx + 1) * 48 := by omega
      omega
    obtain ⟨s1, s2, s3, hs1_raw, hs2_raw, hs3_raw, hf13, hf16, hf18, hs1_live, hs2_live,
      hs3_live, hs3_rip, hs3_mem, hs3_df, hs3_flags,
      hs3_rdi, hs3_rsi, hs3_rcx, hs3_r8, hs3_r9, hs3_rax, hs3_rsp, hs3_cs,
      hs1_rsp, hs2_rsp, hea6⟩ :=
      loop_pre_cmp e m a hfetch hload0 hmem0 hfit_w rem idx acc s
        hidx_lt hlive hrip hmem hdf hrdi hrsi hrcx hr8 hr9 hrax hrsp hcs
    have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
    have hf22 : e.fetch s3 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 22 i7
        hs3_load hs3_rip rfl (by simp [i7, hsz])
    have hcan30 : canonical (s3.rip + 2#64 + 0x6#64) = true := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 30 (by rw [hsz]; decide)
    have hvi_lt : withdrawalValidatorIndex m a idx < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
    have hti_lt : targetValidatorIndex m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
    by_cases heq_vi : withdrawalValidatorIndex m a idx = targetValidatorIndex m a
    · have hcc7 : Cc.eval .ne s3.flags = false := by
        rw [hs3_flags, cc_ne_of_sub_q, heq_vi]
        simp
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i7 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 24#64 } := by
        rw [hs4_raw]; dsimp only [i7]
        rw [step_jcc .ne 0x6#64 (by simp [Live, hs3_live]) (fun _ => hcan30), hcc7]
        have h24 : s3.rip + BitVec.ofNat 64 2 = e.base + 24#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp only [Bool.false_eq_true, ↓reduceIte, h24]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 24#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      have hf24 : e.fetch s4 = some i8 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 24 i8
          hs4_load hs4_rip rfl (by simp [i8, hsz])
      have hea8 : Ea.addr { base := some .r9, disp := 0x28#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
          addr (withdrawalAddr a idx + 40) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte]
        have hr9_s4 : s4.regs.get .r9 = addr (withdrawalAddr a idx) := by
          rw [hs4]; exact hs3_r9
        rw [hr9_s4, show (addr (withdrawalAddr a idx) + 0 : Val) = addr (withdrawalAddr a idx) from by simp]
        exact addr_add_nat_mod (withdrawalAddr a idx) 40
      have hread_amt : s4.mem.readSize .q (addr (withdrawalAddr a idx + 40)) =
          addr (withdrawalAmount m a idx) := by
        have hfit_amt : Fits (withdrawalAddr a idx + 40) 8 := by unfold Fits; omega
        rw [hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_amt
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i8 s4 := ⟨_, rfl⟩
      have hstep8 : let s' := X86.step i8 s4; s'.ms = none ∧ s'.mem = s4.mem ∧ s'.rip = s4.rip + BitVec.ofNat 64 4 ∧ s'.flags.df = s4.flags.df ∧ s'.flags = Flags.add .q (s4.getReg .q .rax) (s4.mem.readSize .q (Ea.addr { base := some .r9, disp := 0x28#64 } s4 (s4.rip + BitVec.ofNat 64 4))) s4.flags ∧ s'.regs.get .rax = s4.regs.get .rax + s4.mem.readSize .q (Ea.addr { base := some .r9, disp := 0x28#64 } s4 (s4.rip + BitVec.ofNat 64 4)) ∧ (∀ g, g ≠ .rax → s'.regs.get g = s4.regs.get g) := step_add_reg_mem_q s4 .rax { base := some .r9, disp := 0x28#64 } 4 hs4_live rfl
      rw [← hs5_raw] at hstep8
      rcases hstep8 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, hs5_flags_eq, hs5_rax_eq, hs5_oth_eq⟩
      have hs5_rip : s5.rip = e.base + 28#64 := by
        rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_eq, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hrax_s4 : s4.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs4]; exact hs3_rax
      have hs5_flags : s5.flags = Flags.add .q (BitVec.ofNat 64 acc)
          (addr (withdrawalAmount m a idx)) s4.flags := by
        rw [hs5_flags_eq, getReg_q, hrax_s4, hea8, hread_amt]
      have hf28 : e.fetch s5 = some i9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 28 i9
          hs5_load hs5_rip rfl (by simp [i9, hsz])
      have hcan64 : canonical (s5.rip + 2#64 + 0x22#64) = true := by
        rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 64 (by rw [hsz]; decide)
      have hamt_lt : withdrawalAmount m a idx < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
      have hcc9_val : Cc.eval .b s5.flags = decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        rw [hs5_flags, cc_b_of_add_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt]
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hcc9 : Cc.eval .b s5.flags = false := by
          rw [hcc9_val]; exact decide_eq_false (by omega)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i9 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 30#64 } := by
          rw [hs6_raw]; dsimp only [i9]
          rw [step_jcc .b 0x22#64 (by simp [Live, hs5_live]) (fun _ => hcan64), hcc9]
          have h30 : s5.rip + BitVec.ofNat 64 2 = e.base + 30#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp only [Bool.false_eq_true, ↓reduceIte, h30]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 30#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hf30 : e.fetch s6 = some i10 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 30 i10
            hs6_load hs6_rip rfl (by simp [i10, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i10 s6 := ⟨_, rfl⟩
        have hstep10 : let s' := X86.step i10 s6; s'.ms = none ∧ s'.mem = s6.mem ∧ s'.rip = s6.rip + BitVec.ofNat 64 4 ∧ s'.flags.df = s6.flags.df ∧ s'.regs.get .r9 = s6.regs.get .r9 + 0x30#64 ∧ (∀ g, g ≠ .r9 → s'.regs.get g = s6.regs.get g) := step_add_reg_imm_q s6 .r9 0x30#64 4 hs6_live
        rw [← hs7_raw] at hstep10
        rcases hstep10 with ⟨hs7_live, hs7_mem_eq, hs7_rip_eq, hs7_df_eq, hs7_r9_eq, hs7_oth_eq⟩
        have hs7_rip : s7.rip = e.base + 34#64 := by
          rw [hs7_rip_eq, hs6_rip, BitVec.add_assoc]; congr 1
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem_eq, hs6_mem]
        have hs7_load : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload0
        have hf34 : e.fetch s7 = some i11 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 34 i11
            hs7_load hs7_rip rfl (by simp [i11, hsz])
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i11 s7 := ⟨_, rfl⟩
        have hstep11 : let s' := X86.step i11 s7; s'.ms = none ∧ s'.mem = s7.mem ∧ s'.rip = s7.rip + BitVec.ofNat 64 3 ∧ s'.flags.df = s7.flags.df ∧ s'.regs.get .r8 = s7.regs.get .r8 - 1#64 ∧ (∀ g, g ≠ .r8 → s'.regs.get g = s7.regs.get g) := step_dec_reg_q s7 .r8 3 hs7_live
        rw [← hs8_raw] at hstep11
        rcases hstep11 with ⟨hs8_live, hs8_mem_eq, hs8_rip_eq, hs8_df_eq, hs8_r8_eq, hs8_oth_eq⟩
        have hs8_rip : s8.rip = e.base + 37#64 := by
          rw [hs8_rip_eq, hs7_rip, BitVec.add_assoc]; congr 1
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem_eq, hs7_mem]
        have hs8_load : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload0
        have hf37 : e.fetch s8 = some i12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 37 i12
            hs8_load hs8_rip rfl (by simp [i12, hsz])
        have hcan13 : canonical (s8.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
          have h13_rip : s8.rip + 2#64 + 0xffffffffffffffe6#64 = e.base + 13#64 := by
            rw [hs8_rip]; bv_omega
          rw [h13_rip]
          exact bytesLoaded_canonical_at hload0 13 (by rw [hsz]; decide)
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i12 s8 := ⟨_, rfl⟩
        have hs9 : s9 = { s8 with rip := e.base + 13#64 } := by
          rw [hs9_raw]; dsimp only [i12]
          rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs8_live]) hcan13]
          have h13_rip : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 13#64 := by
            rw [hs8_rip]; bv_omega
          rw [h13_rip]
        have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
        have hs9_rip : s9.rip = e.base + 13#64 := by rw [hs9]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
        have hs9_df : s9.flags.df = false := by
          rw [hs9, hs8_df_eq, hs7_df_eq, hs6, hs5_df_eq, hs4]; exact hs3_df
        have hs9_rdi : s9.regs.get .rdi = addr a.state := by
          rw [hs9, hs8_oth_eq .rdi (by decide), hs7_oth_eq .rdi (by decide), hs6,
            hs5_oth_eq .rdi (by decide), hs4]; exact hs3_rdi
        have hs9_rsi : s9.regs.get .rsi = addr (targetValidatorIndex m a) := by
          rw [hs9, hs8_oth_eq .rsi (by decide), hs7_oth_eq .rsi (by decide), hs6,
            hs5_oth_eq .rsi (by decide), hs4]; exact hs3_rsi
        have hs9_rcx : s9.regs.get .rcx = addr a.out := by
          rw [hs9, hs8_oth_eq .rcx (by decide), hs7_oth_eq .rcx (by decide), hs6,
            hs5_oth_eq .rcx (by decide), hs4]; exact hs3_rcx
        have hs9_r8 : s9.regs.get .r8 = BitVec.ofNat 64 rem := by
          rw [hs9, hs8_r8_eq, hs7_oth_eq .r8 (by decide), hs6,
            hs5_oth_eq .r8 (by decide), hs4, hs3_r8]
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofNat 64 (rem + 1) - 1#64).toNat = rem := by
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
            change (2 ^ 64 - 1 + (rem + 1)) % 2 ^ 64 = rem
            have : 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hs9_r9 : s9.regs.get .r9 = addr (withdrawalAddr a (idx + 1)) := by
          rw [hs9, hs8_oth_eq .r9 (by decide), hs7_r9_eq, hs6,
            hs5_oth_eq .r9 (by decide), hs4, hs3_r9]
          have hadd : addr (withdrawalAddr a idx) + 0x30#64 = addr (withdrawalAddr a idx + 48) :=
            addr_add_nat_mod (withdrawalAddr a idx) 48
          have heq_addr : withdrawalAddr a idx + 48 = withdrawalAddr a (idx + 1) := by
            unfold withdrawalAddr withdrawalStride; omega
          rw [hadd, heq_addr]
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs9, hs8_oth_eq .rax (by decide), hs7_oth_eq .rax (by decide), hs6,
            hs5_rax_eq, hrax_s4, hea8, hread_amt]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt,
            Nat.mod_eq_of_lt hov, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hov]
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9, hs8_oth_eq .rsp (by decide), hs7_oth_eq .rsp (by decide), hs6,
            hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
        have hs9_cs : ∀ g, g ∈ sysvCalleeSaved → s9.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hgne : g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
          rw [hs9, hs8_oth_eq g hgne.1, hs7_oth_eq g hgne.2.1, hs6,
            hs5_oth_eq g hgne.2.2, hs4]
          exact hs3_cs g hg
        obtain ⟨s_end, hfold_rec, hrun_rec, hlive_end, hmem_end, hdf_end, hrsp_end, hcs_end,
          hz_end, hacc_end, hres_end⟩ :=
          ih (idx + 1) (acc + withdrawalAmount m a idx) s9 (by omega) hov
            hs9_live hs9_rip hs9_mem hs9_df hs9_rdi hs9_rsi hs9_rcx hs9_r8 hs9_r9 hs9_rax hs9_rsp hs9_cs
        let pre := [i4, i5, i6, i7, i8, i9, i10, i11, i12]
        have hfold_pre : pre.foldl (fun st i => X86.step i st) s = s9 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
        have hobs_pre : observe s pre =
            [(s, i4), (s1, i5), (s2, i6), (s3, i7), (s4, i8), (s5, i9), (s6, i10), (s7, i11), (s8, i12)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hobs_full : observe s (pre ++ loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)) =
            observe s pre ++ observe s9 (loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1)) := by
          rw [observe_append, hfold_pre]
        have hrun_full : Run e.fetch s
            ((observe s (pre ++ loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1))).map
              fun x => (x.1.rip, x.2)) s_end := by
          rw [hobs_full, List.map_append, hobs_pre]
          simp only [List.map_cons, List.map_nil]
          exact Run.append
            (.step hlive hf13 (hs1_raw ▸ .step hs1_live hf16 (hs2_raw ▸ .step hs2_live hf18 (hs3_raw ▸
              .step hs3_live hf22 (hs4_raw ▸ .step hs4_live hf24 (hs5_raw ▸ .step hs5_live hf28 (hs6_raw ▸
              .step hs6_live hf30 (hs7_raw ▸ .step hs7_live hf34 (hs8_raw ▸ .step hs8_live hf37 (hs9_raw ▸
              .nil _))))))))))
            hrun_rec
        have hli_eq : loopPreInstrs m a acc (rem + 1) idx =
            pre ++ loopPreInstrs m a (acc + withdrawalAmount m a idx) rem (idx + 1) := by
          simp [loopPreInstrs, heq_vi, hov, pre]
        refine ⟨s_end, ?_, ?_, hlive_end, hmem_end, hdf_end, hrsp_end, hcs_end, ?_, ?_, ?_⟩
        · rw [hli_eq, List.foldl_append, hfold_pre, hfold_rec]
        · rw [hli_eq]; exact hrun_full
        · intro z hz
          rw [hli_eq, hobs_full, hobs_pre] at hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hzr
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
          · rw [hs4]; exact hs3_rsp
          · rw [hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
          · rw [hs6, hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
          · rw [hs7_oth_eq .rsp (by decide), hs6, hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
          · rw [hs8_oth_eq .rsp (by decide), hs7_oth_eq .rsp (by decide), hs6,
              hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
          · exact hz_end z hzr
        · rw [hli_eq, hobs_full, accessList_append, hobs_pre, hacc_end]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil,
            accessOf, dataAccesses, operandAccess, i4, i5, i6, i7, i8, i9, i10, i11, i12,
            loopAccesses, heq_vi, hov, ↓reduceIte]
          simp only [List.nil_append, List.cons_append, hea6, hea8]
          rfl
        · simpa only [withdrawnSumLoop, heq_vi, hov, ↓reduceIte] using hres_end
      · have hcc9 : Cc.eval .b s5.flags = true := by
          rw [hcc9_val]; exact decide_eq_true (by omega)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i9 s5 := ⟨_, rfl⟩
        have hs6 : s6 = { s5 with rip := e.base + 64#64 } := by
          rw [hs6_raw]; dsimp only [i9]
          rw [step_jcc .b 0x22#64 (by simp [Live, hs5_live]) (fun _ => hcan64), hcc9]
          have h64 : s5.rip + BitVec.ofNat 64 2 + 0x22#64 = e.base + 64#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [ite_true, h64]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 64#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
        have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
        have hf64 : e.fetch s6 = some i21 := by
          rw [hfetch]
          exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 64 i21
            hs6_load hs6_rip rfl (by simp [i21, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i21 s6 := ⟨_, rfl⟩
        have hs7 : s7 = { s6 with
            regs := s6.regs.set .rax 4#64,
            rip := e.base + 69#64 } := by
          rw [hs7_raw]; dsimp only [i21]
          rw [step_mov_reg_imm_d s6 .rax 4#64 5 hs6_live]
          have hwv : Value.writeView .d (s6.regs.get .rax) (Value.trunc .d 4#64) = 4#64 := rfl
          have h69 : s6.rip + BitVec.ofNat 64 5 = e.base + 69#64 := by
            rw [hs6_rip, BitVec.add_assoc]; congr 1
          rw [hwv, h69]
        have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
        have hs7_rip : s7.rip = e.base + 69#64 := by rw [hs7]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hs6_mem
        let seq := [i4, i5, i6, i7, i8, i9, i21]
        have hli_eq : loopPreInstrs m a acc (rem + 1) idx = seq := by
          simp [loopPreInstrs, heq_vi, hov, seq]
        have hobs_seq : observe s seq =
            [(s, i4), (s1, i5), (s2, i6), (s3, i7), (s4, i8), (s5, i9), (s6, i21)] := by
          simp [seq, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hfold_seq : seq.foldl (fun st i => X86.step i st) s = s7 := by
          simp [seq, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
        refine ⟨s7, ?_, ?_, hs7_live, hs7_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hli_eq]; exact hfold_seq
        · rw [hli_eq, hobs_seq]
          simp only [List.map_cons, List.map_nil]
          exact .step hlive hf13 (hs1_raw ▸ .step hs1_live hf16 (hs2_raw ▸ .step hs2_live hf18 (hs3_raw ▸
            .step hs3_live hf22 (hs4_raw ▸ .step hs4_live hf24 (hs5_raw ▸ .step hs5_live hf28 (hs6_raw ▸
            .step hs6_live hf64 (hs7_raw ▸ .nil _)))))))
        · rw [hs7, hs6, hs5_df_eq, hs4]; exact hs3_df
        · rw [hs7, regs_set_ne _ _ _ (by decide), hs6, hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
        · intro g hg
          have hgne : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs7, regs_set_ne _ _ _ hgne.symm, hs6, hs5_oth_eq g hgne, hs4]
          exact hs3_cs g hg
        · intro z hz
          rw [hli_eq, hobs_seq] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
          · rw [hs4]; exact hs3_rsp
          · rw [hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
          · rw [hs6, hs5_oth_eq .rsp (by decide), hs4]; exact hs3_rsp
        · rw [hli_eq, hobs_seq]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil,
            accessOf, dataAccesses, operandAccess, i4, i5, i6, i7, i8, i9, i21,
            loopAccesses, heq_vi, hov, ↓reduceIte]
          simp only [List.nil_append, List.cons_append, hea6, hea8]
          rfl
        · simp only [withdrawnSumLoop, heq_vi, hov, ↓reduceIte]
          refine ⟨hs7_rip, ?_⟩
          rw [hs7, regs_set_same]
    · have hcc7 : Cc.eval .ne s3.flags = true := by
        rw [hs3_flags, cc_ne_of_sub_q]
        apply decide_eq_true
        intro h
        apply heq_vi
        have h' := congrArg BitVec.toNat h
        rw [addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hti_lt, Nat.mod_eq_of_lt hvi_lt] at h'
        exact h'.symm
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i7 s3 := ⟨_, rfl⟩
      have hs4 : s4 = { s3 with rip := e.base + 30#64 } := by
        rw [hs4_raw]; dsimp only [i7]
        rw [step_jcc .ne 0x6#64 (by simp [Live, hs3_live]) (fun _ => hcan30), hcc7]
        have h30 : s3.rip + BitVec.ofNat 64 2 + 0x6#64 = e.base + 30#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [ite_true, h30]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 30#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4]; exact hs3_mem
      have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
      have hf30 : e.fetch s4 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 30 i10
          hs4_load hs4_rip rfl (by simp [i10, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
      have hstep10 : let s' := X86.step i10 s4; s'.ms = none ∧ s'.mem = s4.mem ∧ s'.rip = s4.rip + BitVec.ofNat 64 4 ∧ s'.flags.df = s4.flags.df ∧ s'.regs.get .r9 = s4.regs.get .r9 + 0x30#64 ∧ (∀ g, g ≠ .r9 → s'.regs.get g = s4.regs.get g) := step_add_reg_imm_q s4 .r9 0x30#64 4 hs4_live
      rw [← hs5_raw] at hstep10
      rcases hstep10 with ⟨hs5_live, hs5_mem_eq, hs5_rip_eq, hs5_df_eq, hs5_r9_eq, hs5_oth_eq⟩
      have hs5_rip : s5.rip = e.base + 34#64 := by
        rw [hs5_rip_eq, hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem_eq, hs4_mem]
      have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
      have hf34 : e.fetch s5 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 34 i11
          hs5_load hs5_rip rfl (by simp [i11, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i11 s5 := ⟨_, rfl⟩
      have hstep11 : let s' := X86.step i11 s5; s'.ms = none ∧ s'.mem = s5.mem ∧ s'.rip = s5.rip + BitVec.ofNat 64 3 ∧ s'.flags.df = s5.flags.df ∧ s'.regs.get .r8 = s5.regs.get .r8 - 1#64 ∧ (∀ g, g ≠ .r8 → s'.regs.get g = s5.regs.get g) := step_dec_reg_q s5 .r8 3 hs5_live
      rw [← hs6_raw] at hstep11
      rcases hstep11 with ⟨hs6_live, hs6_mem_eq, hs6_rip_eq, hs6_df_eq, hs6_r8_eq, hs6_oth_eq⟩
      have hs6_rip : s6.rip = e.base + 37#64 := by
        rw [hs6_rip_eq, hs5_rip, BitVec.add_assoc]; congr 1
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem_eq, hs5_mem]
      have hs6_load : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload0
      have hf37 : e.fetch s6 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 37 i12
          hs6_load hs6_rip rfl (by simp [i12, hsz])
      have hcan13 : canonical (s6.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
        have h13_rip : s6.rip + 2#64 + 0xffffffffffffffe6#64 = e.base + 13#64 := by
          rw [hs6_rip]; bv_omega
        rw [h13_rip]
        exact bytesLoaded_canonical_at hload0 13 (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i12 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with rip := e.base + 13#64 } := by
        rw [hs7_raw]; dsimp only [i12]
        rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs6_live]) hcan13]
        have h13_rip : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = e.base + 13#64 := by
          rw [hs6_rip]; bv_omega
        rw [h13_rip]
      have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
      have hs7_rip : s7.rip = e.base + 13#64 := by rw [hs7]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hs6_mem
      have hs4_reg : ∀ g, s4.regs.get g = s3.regs.get g := by
        intro g; rw [hs4]
      have hs7_df : s7.flags.df = false := by
        rw [hs7, hs6_df_eq, hs5_df_eq, hs4]; exact hs3_df
      have hs7_rdi : s7.regs.get .rdi = addr a.state := by
        rw [hs7, hs6_oth_eq .rdi (by decide), hs5_oth_eq .rdi (by decide), hs4_reg]; exact hs3_rdi
      have hs7_rsi : s7.regs.get .rsi = addr (targetValidatorIndex m a) := by
        rw [hs7, hs6_oth_eq .rsi (by decide), hs5_oth_eq .rsi (by decide), hs4_reg]; exact hs3_rsi
      have hs7_rcx : s7.regs.get .rcx = addr a.out := by
        rw [hs7, hs6_oth_eq .rcx (by decide), hs5_oth_eq .rcx (by decide), hs4_reg]; exact hs3_rcx
      have hs7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 rem := by
        rw [hs7, hs6_r8_eq, hs5_oth_eq .r8 (by decide), hs4_reg, hs3_r8]
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 64 (rem + 1) - 1#64).toNat = rem := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
          change (2 ^ 64 - 1 + (rem + 1)) % 2 ^ 64 = rem
          have : 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hs7_r9 : s7.regs.get .r9 = addr (withdrawalAddr a (idx + 1)) := by
        rw [hs7, hs6_oth_eq .r9 (by decide), hs5_r9_eq, hs4_reg, hs3_r9]
        have hadd : addr (withdrawalAddr a idx) + 0x30#64 = addr (withdrawalAddr a idx + 48) :=
          addr_add_nat_mod (withdrawalAddr a idx) 48
        have heq_addr : withdrawalAddr a idx + 48 = withdrawalAddr a (idx + 1) := by
          unfold withdrawalAddr withdrawalStride; omega
        rw [hadd, heq_addr]
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs7, hs6_oth_eq .rax (by decide), hs5_oth_eq .rax (by decide), hs4_reg]; exact hs3_rax
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7, hs6_oth_eq .rsp (by decide), hs5_oth_eq .rsp (by decide), hs4_reg]; exact hs3_rsp
      have hs7_cs : ∀ g, g ∈ sysvCalleeSaved → s7.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hgne : g ≠ .r8 ∧ g ≠ .r9 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
        rw [hs7, hs6_oth_eq g hgne.1, hs5_oth_eq g hgne.2, hs4_reg]
        exact hs3_cs g hg
      obtain ⟨s_end, hfold_rec, hrun_rec, hlive_end, hmem_end, hdf_end, hrsp_end, hcs_end,
        hz_end, hacc_end, hres_end⟩ :=
        ih (idx + 1) acc s7 (by omega) hacc
          hs7_live hs7_rip hs7_mem hs7_df hs7_rdi hs7_rsi hs7_rcx hs7_r8 hs7_r9 hs7_rax hs7_rsp hs7_cs
      let pre := [i4, i5, i6, i7, i10, i11, i12]
      have hfold_pre : pre.foldl (fun st i => X86.step i st) s = s7 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hobs_pre : observe s pre =
          [(s, i4), (s1, i5), (s2, i6), (s3, i7), (s4, i10), (s5, i11), (s6, i12)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      have hobs_full : observe s (pre ++ loopPreInstrs m a acc rem (idx + 1)) =
          observe s pre ++ observe s7 (loopPreInstrs m a acc rem (idx + 1)) := by
        rw [observe_append, hfold_pre]
      have hrun_full : Run e.fetch s
          ((observe s (pre ++ loopPreInstrs m a acc rem (idx + 1))).map fun x => (x.1.rip, x.2)) s_end := by
        rw [hobs_full, List.map_append, hobs_pre]
        simp only [List.map_cons, List.map_nil]
        exact Run.append
          (.step hlive hf13 (hs1_raw ▸ .step hs1_live hf16 (hs2_raw ▸ .step hs2_live hf18 (hs3_raw ▸
            .step hs3_live hf22 (hs4_raw ▸ .step hs4_live hf30 (hs5_raw ▸ .step hs5_live hf34 (hs6_raw ▸
            .step hs6_live hf37 (hs7_raw ▸ .nil _))))))))
          hrun_rec
      have hli_eq : loopPreInstrs m a acc (rem + 1) idx =
          pre ++ loopPreInstrs m a acc rem (idx + 1) := by
        simp [loopPreInstrs, heq_vi, pre]
      refine ⟨s_end, ?_, ?_, hlive_end, hmem_end, hdf_end, hrsp_end, hcs_end, ?_, ?_, ?_⟩
      · rw [hli_eq, List.foldl_append, hfold_pre, hfold_rec]
      · rw [hli_eq]; exact hrun_full
      · intro z hz
        rw [hli_eq, hobs_full, hobs_pre] at hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hzr
        · exact hrsp
        · exact hs1_rsp
        · exact hs2_rsp
        · exact hs3_rsp
        · rw [hs4_reg]; exact hs3_rsp
        · rw [hs5_oth_eq .rsp (by decide), hs4_reg]; exact hs3_rsp
        · rw [hs6_oth_eq .rsp (by decide), hs5_oth_eq .rsp (by decide), hs4_reg]; exact hs3_rsp
        · exact hz_end z hzr
      · rw [hli_eq, hobs_full, accessList_append, hobs_pre, hacc_end]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil,
          accessOf, dataAccesses, operandAccess, i4, i5, i6, i7, i10, i11, i12,
          loopAccesses, heq_vi, ↓reduceIte]
        simp only [List.nil_append, List.cons_append, hea6]
        rfl
      · simpa only [withdrawnSumLoop, heq_vi, ↓reduceIte] using hres_end

private theorem eval_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hEO : e.entryOffset = 0) :
    ∃ s4,
      ([i0, i1, i2, i3] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s4 ∧
      Run e.fetch e.cpu ((observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)) s4 ∧
      s4.ms = none ∧
      s4.rip = e.base + 13#64 ∧
      s4.mem = e.cpu.mem ∧
      s4.flags.df = false ∧
      s4.regs.get .rdi = addr a.state ∧
      s4.regs.get .rsi = addr (targetValidatorIndex m a) ∧
      s4.regs.get .rcx = addr a.out ∧
      s4.regs.get .r8 = BitVec.ofNat 64 (withdrawalsCount m a) ∧
      s4.regs.get .r9 = addr (withdrawalAddr a 0) ∧
      s4.regs.get .rax = 0#64 ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g, g ∈ sysvCalleeSaved → s4.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe e.cpu [i0, i1, i2, i3], z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe e.cpu [i0, i1, i2, i3]) =
        [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩] := by
  have hsz := presetBytes_size a.preset
  have hlive0 := hadm.live
  have hmem0 := hadm.memory
  have hdf0 := hadm.direction
  have hrip0_0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEO]
  have hrip0 : e.cpu.rip = e.base := by rw [hrip0_0]; simp
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := hadm.argValues 0 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.validator_index := hadm.argValues 1 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.withdrawals := hadm.argValues 2 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have hrcx0 : e.cpu.regs.get .rcx = addr a.out := hadm.argValues 3 (by simp [argsList, GetBalanceAfterWithdrawals.argsList])
  have hfit_vi : Fits a.validator_index 8 := hent.2.2.2.2.2.2.1
  have hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals) := hent.2.2.2.2.2.2.2.2.2.1
  -- i0: mov (%rsi), %rsi at 0x00 (0)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0_0 rfl (by simp [i0, hsz])
  have hea0 : Ea.addr { base := some .rsi } e.cpu (e.cpu.rip + BitVec.ofNat 64 3) = addr a.validator_index := by
    simp [Ea.addr, Ea.offset, hrsi0]
  have hread0 : e.cpu.mem.readSize .q (addr a.validator_index) = addr (targetValidatorIndex m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_vi
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rsi (addr (targetValidatorIndex m a)),
      rip := e.base + 3#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem_q e.cpu .rsi { base := some .rsi } 3 hlive0 rfl, hea0, hread0, hrip0]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: mov 0x10(%rdx), %r8 at 0x03 (3)
  have hf3 : e.fetch s1 = some i1 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 3 i1
      hs1_load hs1_rip rfl (by simp [i1, hsz])
  have hea1 : Ea.addr { base := some .rdx, disp := 0x10#64 } s1 (s1.rip + BitVec.ofNat 64 4) =
      addr (a.withdrawals + 16) := by
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte]
    have hrdx_s1 : s1.regs.get .rdx = addr a.withdrawals := by
      rw [hs1, regs_set_ne _ _ _ (by decide)]; exact hrdx0
    rw [hrdx_s1, show (addr a.withdrawals + 0 : Val) = addr a.withdrawals from by simp]
    exact addr_add_nat_mod a.withdrawals 16
  have hread1 : s1.mem.readSize .q (addr (a.withdrawals + 16)) =
      BitVec.ofNat 64 (withdrawalsCount m a) := by
    have hmul0 : 0 ≤ listCount m a.withdrawals * withdrawalStride := Nat.zero_le _
    have hfit16 : Fits (a.withdrawals + 16) 8 := by
      unfold Fits withdrawalsBytes at hfit_w; unfold Fits; omega
    rw [hs1_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit16
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .r8 (BitVec.ofNat 64 (withdrawalsCount m a)),
      rip := e.base + 7#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_mov_reg_mem_q s1 .r8 { base := some .rdx, disp := 0x10#64 } 4 hs1_live rfl,
      hea1, hread1, hs1_rip, BitVec.add_assoc]
    rfl
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 7#64 := by rw [hs2]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; exact hs1_mem
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  -- i2: lea 0x18(%rdx), %r9 at 0x07 (7)
  have hf7 : e.fetch s2 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 7 i2
      hs2_load hs2_rip rfl (by simp [i2, hsz])
  have hea2 : Ea.offset { base := some .rdx, disp := 0x18#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
      addr (withdrawalAddr a 0) := by
    have hrdx_s2 : s2.regs.get .rdx = addr a.withdrawals := by
      rw [hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrdx0
    simp only [Ea.offset, hrdx_s2, Bool.false_eq_true, ↓reduceIte]
    have hadd0 : addr a.withdrawals + 0 + 24#64 = addr a.withdrawals + 24#64 := by simp
    have h24 : addr a.withdrawals + 24#64 = addr (a.withdrawals + 24) :=
      addr_add_nat_mod a.withdrawals 24
    have heq0 : a.withdrawals + 24 = withdrawalAddr a 0 := by unfold withdrawalAddr; omega
    rw [hadd0, h24, heq0]
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .r9 (addr (withdrawalAddr a 0)),
      rip := e.base + 11#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    rw [step_lea_q s2 .r9 { base := some .rdx, disp := 0x18#64 } 4 hs2_live rfl,
      hea2, hs2_rip, BitVec.add_assoc]
    rfl
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 11#64 := by rw [hs3]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: xor %eax, %eax at 0x0b (11)
  have hf11 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 11 i3
      hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hstep3 : let s' := X86.step i3 s3; s'.ms = none ∧ s'.mem = s3.mem ∧ s'.rip = s3.rip + BitVec.ofNat 64 2 ∧ s'.flags.df = s3.flags.df ∧ s'.regs.get .rax = 0#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s3.regs.get g) := step_xor_d_self s3 .rax 2 hs3_live
  rw [← hs4_raw] at hstep3
  rcases hstep3 with ⟨hs4_live, hs4_mem_eq, hs4_rip_eq, hs4_df_eq, hs4_rax_eq, hs4_oth_eq⟩
  have hs4_rip : s4.rip = e.base + 13#64 := by
    rw [hs4_rip_eq, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem_eq, hs3_mem]
  have hs4_df : s4.flags.df = false := by rw [hs4_df_eq, hs3, hs2, hs1]; exact hdf0
  have hs4_rdi : s4.regs.get .rdi = addr a.state := by
    rw [hs4_oth_eq .rdi (by decide), hs3, regs_set_ne _ _ _ (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrdi0
  have hs4_rsi : s4.regs.get .rsi = addr (targetValidatorIndex m a) := by
    rw [hs4_oth_eq .rsi (by decide), hs3, regs_set_ne _ _ _ (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_same]
  have hs4_rcx : s4.regs.get .rcx = addr a.out := by
    rw [hs4_oth_eq .rcx (by decide), hs3, regs_set_ne _ _ _ (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrcx0
  have hs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 (withdrawalsCount m a) := by
    rw [hs4_oth_eq .r8 (by decide), hs3, regs_set_ne _ _ _ (by decide),
      hs2, regs_set_same]
  have hs4_r9 : s4.regs.get .r9 = addr (withdrawalAddr a 0) := by
    rw [hs4_oth_eq .r9 (by decide), hs3, regs_set_same]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
      hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
  have hs4_cs : ∀ g, g ∈ sysvCalleeSaved → s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hgne : g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .r8 ∧ g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide⟩
    rw [hs4_oth_eq g hgne.1, hs3, regs_set_ne _ _ _ hgne.2.1.symm,
      hs2, regs_set_ne _ _ _ hgne.2.2.1.symm, hs1, regs_set_ne _ _ _ hgne.2.2.2.symm]
  have hobs : observe e.cpu [i0, i1, i2, i3] =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] := by
    simp [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
  refine ⟨s4, by simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw], ?_,
    hs4_live, hs4_rip, hs4_mem, hs4_df, hs4_rdi, hs4_rsi, hs4_rcx, hs4_r8, hs4_r9,
    hs4_rax_eq, hs4_rsp, hs4_cs, ?_, ?_⟩
  · rw [hobs]
    simp only [List.map_cons, List.map_nil]
    exact .step hlive0 hf0 (hs1_raw ▸ .step hs1_live hf3 (hs2_raw ▸ .step hs2_live hf7 (hs3_raw ▸
      .step hs3_live hf11 (hs4_raw ▸ .nil _))))
  · intro z hz
    rw [hobs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rfl
    · rw [hs1, regs_set_ne _ _ _ (by decide)]
    · rw [hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    · rw [hs3, regs_set_ne _ _ _ (by decide), hs2, regs_set_ne _ _ _ (by decide),
        hs1, regs_set_ne _ _ _ (by decide)]
  · rw [hobs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil,
      accessOf, dataAccesses, operandAccess, i0, i1, i2, i3]
    simp only [List.nil_append, List.cons_append, hea0, hea1]
    rfl

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hts70 : e.textSize = 70)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    {w : Nat} (hw : expectedWithdrawn m a = .ok w)
    (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + 39#64)
    (hmem : s.mem = e.cpu.mem)
    (hdf : s.flags.df = false)
    (hrdi : s.regs.get .rdi = addr a.state)
    (hrsi : s.regs.get .rsi = addr (targetValidatorIndex m a))
    (hrcx : s.regs.get .rcx = addr a.out)
    (hrax : s.regs.get .rax = BitVec.ofNat 64 w)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g, g ∈ sysvCalleeSaved → s.regs.get g = e.cpu.regs.get g) :
    ∃ s_end,
      (tailPreInstrs m a).foldl (fun st i => X86.step i st) s = s_end ∧
      Run e.fetch s ((observe s (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)) s_end ∧
      s_end.ms = none ∧
      s_end.flags.df = false ∧
      s_end.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g, g ∈ sysvCalleeSaved → s_end.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s (tailPreInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      accessList (observe s (tailPreInstrs m a)) ++ [⟨false, e.cpu.regs.get .rsp, 8⟩] =
        tailAccesses m a (e.cpu.regs.get .rsp) ∧
      (if w ≤ targetBalance m a then
        s_end.rip = e.base + 63#64 ∧
        s_end.regs.get .rax = 0#64 ∧
        s_end.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))
       else
        s_end.rip = e.base + 69#64 ∧
        s_end.regs.get .rax = 4#64 ∧
        s_end.mem = e.cpu.mem) := by
  have hsz := presetBytes_size a.preset
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a) := hent.2.2.2.2.1
  have hidx_lt : targetValidatorIndex m a < balancesCount m a := hent.2.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.2.2.2.1
  have hw_lt : w < 2 ^ 64 := withdrawnSumLoop_lt (by decide) hw
  have hbal_lt : targetBalance m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
  -- i13: mov balancesOffset(%rdi), %r8 at 0x27 (39)
  have hf39 : e.fetch s = some (i13 a.preset) := by
    rw [hfetch]
    have hm : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload0
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 39 (i13 a.preset) hm hrip
      rfl (by simp [i13, hsz])
  have hea13 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) } s
      (s.rip + BitVec.ofNat 64 7) = addr (a.state + balancesOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hrdi, Bool.false_eq_true, ↓reduceIte]
    rw [show (addr a.state + 0 : Val) = addr a.state from by simp]
    exact addr_add_nat_mod a.state (balancesOffset a.preset)
  have hread13 : s.mem.readSize .q (addr (a.state + balancesOffset a.preset)) =
      BitVec.ofNat 64 (balancesPartOffset m a) := by
    have hoff := balances_offset_fits a.preset
    have hfit_bo : Fits (a.state + balancesOffset a.preset) 8 := by unfold Fits at hfit_st ⊢; omega
    rw [hmem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_bo
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i13 a.preset) s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      regs := s.regs.set .r8 (BitVec.ofNat 64 (balancesPartOffset m a)),
      rip := e.base + 46#64 } := by
    rw [hs1_raw]; dsimp only [i13]
    rw [step_mov_reg_mem_q s .r8 { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) }
      7 hlive rfl, hea13, hread13, hrip, BitVec.add_assoc]
    rfl
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
  have hs1_rip : s1.rip = e.base + 46#64 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]; exact hmem
  have hs1_load : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i14: add %rdi, %r8 at 0x2e (46)
  have hf46 : e.fetch s1 = some i14 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 46 i14
      hs1_load hs1_rip rfl (by simp [i14, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i14 s1 := ⟨_, rfl⟩
  have hstep14 : let s' := X86.step i14 s1; s'.ms = none ∧ s'.mem = s1.mem ∧ s'.rip = s1.rip + BitVec.ofNat 64 3 ∧ s'.flags.df = s1.flags.df ∧ s'.regs.get .r8 = s1.regs.get .r8 + s1.regs.get .rdi ∧ (∀ g, g ≠ .r8 → s'.regs.get g = s1.regs.get g) := step_add_reg_reg_q s1 .r8 .rdi 3 hs1_live
  rw [← hs2_raw] at hstep14
  rcases hstep14 with ⟨hs2_live, hs2_mem_eq, hs2_rip_eq, hs2_df_eq, hs2_r8_eq, hs2_oth_eq⟩
  have hs2_rip : s2.rip = e.base + 49#64 := by
    rw [hs2_rip_eq, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem_eq, hs1_mem]
  have hs2_load : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload0
  have hs2_r8 : s2.regs.get .r8 = addr (a.state + balancesPartOffset m a) := by
    have hr8_s1 : s1.regs.get .r8 = BitVec.ofNat 64 (balancesPartOffset m a) := by
      rw [hs1, regs_set_same]
    have hrdi_s1 : s1.regs.get .rdi = addr a.state := by
      rw [hs1, regs_set_ne _ _ _ (by decide)]; exact hrdi
    rw [hs2_r8_eq, hr8_s1, hrdi_s1]
    have hbp_lt : balancesPartOffset m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
    have hst_lt : a.state < 2 ^ 64 := by unfold Fits at hfit_st; cases hpr : a.preset <;> simp [beaconStateMinBytes, hpr] at hfit_st <;> omega
    have hsum_lt : balancesPartOffset m a + a.state < 2 ^ 64 := by
      unfold Fits at hfit_part; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbp_lt, Nat.mod_eq_of_lt hst_lt,
      Nat.mod_eq_of_lt hsum_lt, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_part; omega)]
    omega
  -- i15: mov (%r8, %rsi, 8), %r8 at 0x31 (49)
  have hf49 : e.fetch s2 = some i15 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 49 i15
      hs2_load hs2_rip rfl (by simp [i15, hsz])
  have hea15 : Ea.addr { base := some .r8, index := some .rsi, scale := .s8 } s2
      (s2.rip + BitVec.ofNat 64 4) = addr (balanceAddr m a (targetValidatorIndex m a)) := by
    rw [ea_addr_base_idx_s8, hs2_r8]
    have hrsi_s2 : s2.regs.get .rsi = addr (targetValidatorIndex m a) := by
      rw [hs2_oth_eq .rsi (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsi
    rw [hrsi_s2]
    have hti_lt : targetValidatorIndex m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
    have hmul_b : 8 * targetValidatorIndex m a + 8 ≤ 8 * balancesCount m a :=
      Nat.mul_le_mul_left 8 (by omega : targetValidatorIndex m a + 1 ≤ balancesCount m a)
    have hbal_fit : a.state + balancesPartOffset m a + 8 * targetValidatorIndex m a < 2 ^ 64 := by
      unfold Fits at hfit_part; omega
    have h8_lt : targetValidatorIndex m a * 8 < 2 ^ 64 := by
      unfold Fits at hfit_part; omega
    have hsp_lt : a.state + balancesPartOffset m a < 2 ^ 64 := by
      unfold Fits at hfit_part; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsp_lt,
      Nat.mod_eq_of_lt hti_lt,
      show (8#64 : Val).toNat = 8 from rfl,
      Nat.mod_eq_of_lt h8_lt, Nat.mod_eq_of_lt (by omega)]
    unfold balanceAddr
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_fit]
    omega
  have hread15 : s2.mem.readSize .q (addr (balanceAddr m a (targetValidatorIndex m a))) =
      BitVec.ofNat 64 (targetBalance m a) := by
    have hmul_b : 8 * targetValidatorIndex m a + 8 ≤ 8 * balancesCount m a :=
      Nat.mul_le_mul_left 8 (by omega : targetValidatorIndex m a + 1 ≤ balancesCount m a)
    have hfit_bal : Fits (balanceAddr m a (targetValidatorIndex m a)) 8 := by
      unfold Fits at hfit_part; unfold Fits balanceAddr; omega
    rw [hs2_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_bal
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i15 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .r8 (BitVec.ofNat 64 (targetBalance m a)),
      rip := e.base + 53#64 } := by
    rw [hs3_raw]; dsimp only [i15]
    rw [step_mov_reg_mem_q s2 .r8 { base := some .r8, index := some .rsi, scale := .s8 }
      4 hs2_live rfl, hea15, hread15, hs2_rip, BitVec.add_assoc]
    rfl
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 53#64 := by rw [hs3]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; exact hs2_mem
  have hs3_load : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i16: sub %rax, %r8 at 0x35 (53)
  have hf53 : e.fetch s3 = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 53 i16
      hs3_load hs3_rip rfl (by simp [i16, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i16 s3 := ⟨_, rfl⟩
  have hstep16 : let s' := X86.step i16 s3; s'.ms = none ∧ s'.mem = s3.mem ∧ s'.rip = s3.rip + BitVec.ofNat 64 3 ∧ s'.flags.df = s3.flags.df ∧ s'.flags = Flags.sub .q (s3.getReg .q .r8) (s3.getReg .q .rax) s3.flags ∧ s'.regs.get .r8 = s3.regs.get .r8 - s3.regs.get .rax ∧ (∀ g, g ≠ .r8 → s'.regs.get g = s3.regs.get g) := step_sub_reg_reg_q s3 .r8 .rax 3 hs3_live
  rw [← hs4_raw] at hstep16
  rcases hstep16 with ⟨hs4_live, hs4_mem_eq, hs4_rip_eq, hs4_df_eq, hs4_flags_eq, hs4_r8_eq, hs4_oth_eq⟩
  have hs4_rip : s4.rip = e.base + 56#64 := by
    rw [hs4_rip_eq, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem_eq, hs3_mem]
  have hs4_load : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload0
  have hr8_s3 : s3.regs.get .r8 = BitVec.ofNat 64 (targetBalance m a) := by
    rw [hs3, regs_set_same]
  have hrax_s3 : s3.regs.get .rax = BitVec.ofNat 64 w := by
    rw [hs3, regs_set_ne _ _ _ (by decide), hs2_oth_eq .rax (by decide),
      hs1, regs_set_ne _ _ _ (by decide)]; exact hrax
  have hs4_flags : s4.flags = Flags.sub .q (BitVec.ofNat 64 (targetBalance m a))
      (BitVec.ofNat 64 w) s3.flags := by
    rw [hs4_flags_eq, getReg_q, getReg_q, hr8_s3, hrax_s3]
  -- i17: jb 0x6 -> 0x40 (64) at 0x38 (56)
  have hf56 : e.fetch s4 = some i17 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 56 i17
      hs4_load hs4_rip rfl (by simp [i17, hsz])
  have hcan64 : canonical (s4.rip + 2#64 + 0x6#64) = true := by
    rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 64 (by rw [hsz]; decide)
  have hcc17_val : Cc.eval .b s4.flags = decide (targetBalance m a < w) := by
    rw [hs4_flags, cc_b_of_sub_q, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt]
  by_cases hle : w ≤ targetBalance m a
  · -- Success path: i17 not taken -> i18, i19
    have hcc17 : Cc.eval .b s4.flags = false := by
      rw [hcc17_val]; exact decide_eq_false (by omega)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4 with rip := e.base + 58#64 } := by
      rw [hs5_raw]; dsimp only [i17]
      rw [step_jcc .b 0x6#64 (by simp [Live, hs4_live]) (fun _ => hcan64), hcc17]
      have h58 : s4.rip + BitVec.ofNat 64 2 = e.base + 58#64 := by
        rw [hs4_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ↓reduceIte, h58]
    have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
    have hs5_rip : s5.rip = e.base + 58#64 := by rw [hs5]
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5]; exact hs4_mem
    have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
    -- i18: mov %r8, (%rcx) at 0x3a (58)
    have hf58 : e.fetch s5 = some i18 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 58 i18
        hs5_load hs5_rip rfl (by simp [i18, hsz])
    have hea18 : Ea.addr { base := some .rcx } s5 (s5.rip + BitVec.ofNat 64 3) = addr a.out := by
      have hrcx_s5 : s5.regs.get .rcx = addr a.out := by
        rw [hs5, hs4_oth_eq .rcx (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rcx (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrcx
      simp [Ea.addr, Ea.offset, hrcx_s5]
    have hr8_s5 : s5.regs.get .r8 = BitVec.ofNat 64 (targetBalance m a - w) := by
      rw [hs5, hs4_r8_eq, hr8_s3, hrax_s3]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt, BitVec.toNat_ofNat]
      have h1 : 2 ^ 64 - w + targetBalance m a = 2 ^ 64 + (targetBalance m a - w) := by omega
      have hdiff_lt : targetBalance m a - w < 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hdiff_lt]
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    have hs6 : s6 = { s5 with
        mem := e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)),
        rip := e.base + 61#64 } := by
      rw [hs6_raw]; dsimp only [i18]
      rw [step_mov_mem_reg_q s5 { base := some .rcx } .r8 3 hs5_live rfl,
        hea18, hr8_s5, hs5_mem, hs5_rip, BitVec.add_assoc]
      rfl
    have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
    have hs6_rip : s6.rip = e.base + 61#64 := by rw [hs6]
    have hs6_mem : s6.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) := by
      rw [hs6]
    have hload6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by
      rw [hs6_mem]
      refine bytesLoaded_of_writeSize_q hload0 hfit_out (fun p hp hcode => ?_)
      have hcode' : code e p := by simpa [code, hts70, hsz] using hcode
      exact hadm.dataApart p hp hcode'
    -- i19: xor %eax, %eax at 0x3d (61)
    have hf61 : e.fetch s6 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 61 i19
        hload6 hs6_rip rfl (by simp [i19, hsz])
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i19 s6 := ⟨_, rfl⟩
    have hstep19 := step_xor_d_self s6 .rax 2 hs6_live
    have hs7_raw' : s7 = X86.step { op := .bin .xor .d (.reg .rax) (.reg .rax), len := 2 } s6 := hs7_raw
    rw [← hs7_raw'] at hstep19
    rcases hstep19 with ⟨hs7_live, hs7_mem_eq, hs7_rip_eq, hs7_df_eq, hs7_rax_eq, hs7_oth_eq⟩
    have hs7_rip : s7.rip = e.base + 63#64 := by
      rw [hs7_rip_eq, hs6_rip, BitVec.add_assoc]; congr 1
    have hs7_mem : s7.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) := by
      rw [hs7_mem_eq, hs6_mem]
    have hs7_df : s7.flags.df = false := by
      rw [hs7_df_eq, hs6, hs5, hs4_df_eq, hs3, hs2_df_eq, hs1]; exact hdf
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_oth_eq .rsp (by decide), hs6, hs5, hs4_oth_eq .rsp (by decide),
        hs3, regs_set_ne _ _ _ (by decide), hs2_oth_eq .rsp (by decide),
        hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
    have hs7_cs : ∀ g, g ∈ sysvCalleeSaved → s7.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hgne : g ≠ .rax ∧ g ≠ .r8 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      rw [hs7_oth_eq g hgne.1, hs6, hs5, hs4_oth_eq g hgne.2,
        hs3, regs_set_ne _ _ _ hgne.2.symm, hs2_oth_eq g hgne.2,
        hs1, regs_set_ne _ _ _ hgne.2.symm]
      exact hcs g hg
    let seq := [i13 a.preset, i14, i15, i16, i17, i18, i19]
    have ht_eq : tailPreInstrs m a = seq := by
      simp [tailPreInstrs, hw, hle, seq]
    have hobs_seq : observe s seq =
        [(s, i13 a.preset), (s1, i14), (s2, i15), (s3, i16), (s4, i17), (s5, i18), (s6, i19)] := by
      simp [seq, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
    have hfold_seq : seq.foldl (fun st i => X86.step i st) s = s7 := by
      simp [seq, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
    refine ⟨s7, ?_, ?_, hs7_live, hs7_df, hs7_rsp, hs7_cs, ?_, ?_, ?_⟩
    · rw [ht_eq]; exact hfold_seq
    · rw [ht_eq, hobs_seq]
      simp only [List.map_cons, List.map_nil]
      exact .step hlive hf39 (hs1_raw ▸ .step hs1_live hf46 (hs2_raw ▸ .step hs2_live hf49 (hs3_raw ▸
        .step hs3_live hf53 (hs4_raw ▸ .step hs4_live hf56 (hs5_raw ▸ .step hs5_live hf58 (hs6_raw ▸
        .step hs6_live hf61 (hs7_raw ▸ .nil _)))))))
    · intro z hz
      rw [ht_eq, hobs_seq] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrsp
      · rw [hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs3, regs_set_ne _ _ _ (by decide), hs2_oth_eq .rsp (by decide),
          hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs5, hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs6, hs5, hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
    · rw [ht_eq, hobs_seq]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil,
        accessOf, dataAccesses, operandAccess, i13, i14, i15, i16, i17, i18, i19,
        tailAccesses, hw, hle, ↓reduceIte]
      simp only [List.nil_append, List.cons_append, hea13, hea15, hea18]
      rfl
    · simp only [hle, ↓reduceIte]
      exact ⟨hs7_rip, hs7_rax_eq, hs7_mem⟩
  · -- Underflow path: i17 taken -> 0x40 (64): i21
    have hcc17 : Cc.eval .b s4.flags = true := by
      rw [hcc17_val]; exact decide_eq_true (by omega)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4 with rip := e.base + 64#64 } := by
      rw [hs5_raw]; dsimp only [i17]
      rw [step_jcc .b 0x6#64 (by simp [Live, hs4_live]) (fun _ => hcan64), hcc17]
      have h64 : s4.rip + BitVec.ofNat 64 2 + 0x6#64 = e.base + 64#64 := by
        rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h64]
    have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
    have hs5_rip : s5.rip = e.base + 64#64 := by rw [hs5]
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5]; exact hs4_mem
    have hs5_load : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload0
    -- i21: movl $4, %eax at 0x40 (64)
    have hf64 : e.fetch s5 = some i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 64 i21
        hs5_load hs5_rip rfl (by simp [i21, hsz])
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
    have hs6 : s6 = { s5 with
        regs := s5.regs.set .rax 4#64,
        rip := e.base + 69#64 } := by
      rw [hs6_raw]; dsimp only [i21]
      rw [step_mov_reg_imm_d s5 .rax 4#64 5 hs5_live]
      have hwv : Value.writeView .d (s5.regs.get .rax) (Value.trunc .d 4#64) = 4#64 := rfl
      have h69 : s5.rip + BitVec.ofNat 64 5 = e.base + 69#64 := by
        rw [hs5_rip, BitVec.add_assoc]; congr 1
      rw [hwv, h69]
    have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
    have hs6_rip : s6.rip = e.base + 69#64 := by rw [hs6]
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6]; exact hs5_mem
    have hs6_df : s6.flags.df = false := by
      rw [hs6, hs5, hs4_df_eq, hs3, hs2_df_eq, hs1]; exact hdf
    have hs6_rax : s6.regs.get .rax = 4#64 := by rw [hs6, regs_set_same]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs6, regs_set_ne _ _ _ (by decide), hs5, hs4_oth_eq .rsp (by decide),
        hs3, regs_set_ne _ _ _ (by decide), hs2_oth_eq .rsp (by decide),
        hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
    have hs6_cs : ∀ g, g ∈ sysvCalleeSaved → s6.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hgne : g ≠ .rax ∧ g ≠ .r8 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      rw [hs6, regs_set_ne _ _ _ hgne.1.symm, hs5, hs4_oth_eq g hgne.2,
        hs3, regs_set_ne _ _ _ hgne.2.symm, hs2_oth_eq g hgne.2,
        hs1, regs_set_ne _ _ _ hgne.2.symm]
      exact hcs g hg
    let seq := [i13 a.preset, i14, i15, i16, i17, i21]
    have ht_eq : tailPreInstrs m a = seq := by
      simp [tailPreInstrs, hw, hle, seq]
    have hobs_seq : observe s seq =
        [(s, i13 a.preset), (s1, i14), (s2, i15), (s3, i16), (s4, i17), (s5, i21)] := by
      simp [seq, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    have hfold_seq : seq.foldl (fun st i => X86.step i st) s = s6 := by
      simp [seq, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
    refine ⟨s6, ?_, ?_, hs6_live, hs6_df, hs6_rsp, hs6_cs, ?_, ?_, ?_⟩
    · rw [ht_eq]; exact hfold_seq
    · rw [ht_eq, hobs_seq]
      simp only [List.map_cons, List.map_nil]
      exact .step hlive hf39 (hs1_raw ▸ .step hs1_live hf46 (hs2_raw ▸ .step hs2_live hf49 (hs3_raw ▸
        .step hs3_live hf53 (hs4_raw ▸ .step hs4_live hf56 (hs5_raw ▸ .step hs5_live hf64 (hs6_raw ▸ .nil _))))))
    · intro z hz
      rw [ht_eq, hobs_seq] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrsp
      · rw [hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs3, regs_set_ne _ _ _ (by decide), hs2_oth_eq .rsp (by decide),
          hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
      · rw [hs5, hs4_oth_eq .rsp (by decide), hs3, regs_set_ne _ _ _ (by decide),
          hs2_oth_eq .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrsp
    · rw [ht_eq, hobs_seq]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil,
        accessOf, dataAccesses, operandAccess, i13, i14, i15, i16, i17, i21,
        tailAccesses, hw, hle, ↓reduceIte]
      simp only [List.nil_append, List.cons_append, hea13, hea15]
      rfl
    · simp only [hle, ↓reduceIte]
      exact ⟨hs6_rip, hs6_rax, hs6_mem⟩

private theorem eval_ret (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (_hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (s : Cpu) (off : Nat) (hoff : off = 63 ∨ off = 69)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hload : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hret_slot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) :
    let f := X86.step i20 s
    e.fetch s = some i20 ∧
    f.ms = none ∧
    f.mem = s.mem ∧
    f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
    f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
    f.regs.get .rax = s.regs.get .rax ∧
    f.flags.df = s.flags.df ∧
    (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
    accessOf i20 s = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
  have hsz := presetBytes_size a.preset
  have hinstr : instrAt a.preset off = some i20 := by
    rcases hoff with rfl | rfl <;> rfl
  have hfit : off + i20.len ≤ (presetBytes a.preset).size := by
    rcases hoff with rfl | rfl <;> simp [i20, hsz]
  have hf : e.fetch s = some i20 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s off i20 hload hrip hinstr hfit
  have hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [hrsp, hret_slot]; exact hadm.returnCanonical
  have hcan' : canonical (s.readMem .q (s.regs.get .rsp)) = true := hcan
  have hstep := step_ret_taken (s := s) (len := 1) (by simp [Live, hlive]) hcan'
  have hstep' : X86.step i20 s =
      { s with
        regs := s.regs.set .rsp (s.regs.get .rsp + 8#64),
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simpa [i20, Cpu.readMem, Cpu.setRip, Cpu.setReg] using hstep
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep']; exact hlive
  · rw [hstep']
  · rw [hstep']; dsimp only; rw [hrsp, hret_slot]
  · rw [hstep']; dsimp only; rw [regs_set_same, hrsp]
  · rw [hstep']; dsimp only; rw [regs_set_ne _ _ _ (by decide)]
  · rw [hstep']
  · intro g hg
    have hgne : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hstep']; dsimp only; rw [regs_set_ne _ _ _ hgne.symm]
  · simp [accessOf, dataAccesses, i20, hrsp]

private def finalStateCond (m : Lantern.Reference.Memory) (a : Args) (e_cpu f : Cpu) : Prop :=
  (∀ e_err, expectedWithdrawn m a = .error e_err →
    f.regs.get .rax = 4#64 ∧ f.mem = e_cpu.mem) ∧
  (∀ w, expectedWithdrawn m a = .ok w →
    if w ≤ targetBalance m a then
      f.regs.get .rax = 0#64 ∧
      f.mem = e_cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))
    else
      f.regs.get .rax = 4#64 ∧ f.mem = e_cpu.mem)

private theorem eval_pkg_result (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hidx_lt : targetValidatorIndex m a < balancesCount m a)
    (hout_fit : Fits a.out 8)
    (f : Cpu) (trace : List (Val × Instr))
    (hf_res : finalStateCond m a e.cpu f) :
    spec.result m a (project e f trace).status (project e f trace).after := by
  refine spec_result_of_cases hidx_lt ?_ ?_ ?_
  · intro herr
    have h := hf_res.1 .overflow herr
    simp only [project, h.1]; rfl
  · intro w hw hle
    have h := hf_res.2 w hw
    simp only [hle, ↓reduceIte] at h
    refine ⟨by simp only [project, h.1]; rfl, ?_, ?_⟩
    · have hbal_lt : targetBalance m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
      omega
    · change u64At (fun p => f.mem.read p) a.out = targetBalance m a - w
      rw [h.2]
      change readLE (e.cpu.mem.writeN (addr a.out)
        (BitVec.ofNat 64 (targetBalance m a - w)) 8).read a.out 8 = targetBalance m a - w
      have hbal_lt : targetBalance m a < 2 ^ 64 := GetBalanceAfterWithdrawals.u64At_lt m _
      rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (targetBalance m a - w)) hout_fit,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro w hw hgt
    have h := hf_res.2 w hw
    have hnle : ¬(w ≤ targetBalance m a) := by omega
    simp only [hnle, ↓reduceIte] at h
    simp only [project, h.1]; rfl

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
  have hvi_fit := hent.2.2.2.2.2.2.1
  have hidx_lt := hent.2.2.2.2.2.2.2.1
  have hw_fit := hent.2.2.2.2.2.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.2.2.2.2.1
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
    eval_pkg_result e m a hidx_lt hout_fit f trace hf_res
  have hguar_writes : ∀ p ∈ (project e f trace).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_writes] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, _⟩
    rcases hacc_mem with ⟨hacc_in, hacc_w⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with ((h | h) | hlp) | ht
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · have hw_f := loopAccesses_writes_empty m a 0 (withdrawalsCount m a) 0 acc hlp
      rw [hw_f] at hacc_w; simp at hacc_w
    · unfold tailAccesses at ht
      cases h : expectedWithdrawn m a with
      | error _ =>
        rw [h] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rw [ht] at hacc_w; simp at hacc_w
      | ok w =>
        rw [h] at ht
        by_cases hle : w ≤ targetBalance m a
        · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1 | h1
          · rw [h1] at hacc_w; simp at hacc_w
          · rw [h1] at hacc_w; simp at hacc_w
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_of_add hout_fit hj)
          · rw [h1] at hacc_w; simp at hacc_w
        · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1
          · rw [h1] at hacc_w; simp at hacc_w
          · rw [h1] at hacc_w; simp at hacc_w
          · rw [h1] at hacc_w; simp at hacc_w
  have hguar_reads : ∀ p ∈ (project e f trace).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hproj_reads] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hp_acc⟩, hnot_st, _⟩
    rcases hacc_mem with ⟨hacc_in, hacc_r⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with ((h | h) | hlp) | ht
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (Or.inr (Or.inl (within_val_idx a hvi_fit j hj))))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      have hoff : 16 + 8 ≤ withdrawalsBytes m a.withdrawals := by
        unfold withdrawalsBytes; omega
      exact Or.inl (Or.inr (Or.inr (Or.inr (within_withdrawals_field m a hw_fit hoff j hj))))
    · exact Or.inl (loopAccesses_reads_subset m a 0 (withdrawalsCount m a) 0 acc (by omega)
        hw_fit hlp p hp_acc)
    · unfold tailAccesses at ht
      cases h : expectedWithdrawn m a with
      | error _ =>
        rw [h] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rw [ht] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
      | ok w =>
        rw [h] at ht
        by_cases hle : w ≤ targetBalance m a
        · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1 | h1
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hstate_fit (balances_offset_fits a.preset) j hj))
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inr (Or.inl (within_balance_at m a hpart_fit hidx_lt j hj)))
          · rw [h1] at hacc_r; simp at hacc_r
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
        · simp only [hle, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with h1 | h1 | h1
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inl (within_state_field a hstate_fit (balances_offset_fits a.preset) j hj))
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (Or.inr (Or.inl (within_balance_at m a hpart_fit hidx_lt j hj)))
          · rw [h1] at hp_acc
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact absurd (stack_slot_of_add hbound hadm.stackFits hj) hnot_st
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      (project e f trace).after p = m p := by
    intro p hnw _ _
    change f.mem.read p = m p
    cases hw : expectedWithdrawn m a with
    | error e_err =>
      have h := hf_res.1 e_err hw
      rw [h.2, hmem0 p]
    | ok w =>
      have h := hf_res.2 w hw
      by_cases hle : w ≤ targetBalance m a
      · simp only [hle, ↓reduceIte] at h
        rw [h.2, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0 p]
      · simp only [hle, ↓reduceIte] at h
        rw [h.2, hmem0 p]
  have hguar_stack : (project e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hconst : ∀ y ∈ observe e.cpu (fullInstrs m a),
        (e.cpu.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
      intro y hy
      rw [hobs_rsp y hy]
      have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    have hne_nil : observe e.cpu (fullInstrs m a) ≠ [] := by
      simp [fullInstrs, preRetInstrs, observe]
    have hsu := stackUse_eq_of_const e (observe e.cpu (fullInstrs m a)) 8 hconst hne_nil
    simp only [project, hmap, hsu]
    change 8 ≤ 8
    exact Nat.le_refl 8
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun _ p hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := by rw [hproj_calls]; simp
      stack := hguar_stack
      steps := by rw [hproj_steps]; exact fullInstrs_length_le m a
      effects := rfl }
  have hret : Returned e f := ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩
  exact ⟨f, trace, hrun, hcl, hguar, hret, hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩

private theorem eval_fn_ok_le (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hts70 : e.textSize = 70)
    (hout_fit : Fits a.out 8)
    (s4 : Cpu)
    (hpre_fold : ([i0, i1, i2, i3] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s4)
    (hpre_run : Run e.fetch e.cpu ((observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)) s4)
    (hpre_obs_rsp : ∀ z ∈ observe e.cpu [i0, i1, i2, i3], z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hpre_acc : accessList (observe e.cpu [i0, i1, i2, i3]) =
      [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩])
    (sl : Cpu)
    (hloop_fold : (loopPreInstrs m a 0 (withdrawalsCount m a) 0).foldl (fun st i => X86.step i st) s4 = sl)
    (hloop_run : Run e.fetch s4
      ((observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)) sl)
    (hloop_obs_rsp : ∀ z ∈ observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0),
      z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hloop_acc : accessList (observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)) =
      loopAccesses m a 0 (withdrawalsCount m a) 0)
    (w : Nat) (hw : expectedWithdrawn m a = .ok w)
    (st : Cpu)
    (htail_fold : (tailPreInstrs m a).foldl (fun st i => X86.step i st) sl = st)
    (htail_run : Run e.fetch sl ((observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)) st)
    (hst_live : st.ms = none) (hst_df : st.flags.df = false)
    (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp)
    (hst_cs : ∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g)
    (htail_obs_rsp : ∀ z ∈ observe sl (tailPreInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (htail_acc : accessList (observe sl (tailPreInstrs m a)) ++
      [⟨false, e.cpu.regs.get .rsp, 8⟩] = tailAccesses m a (e.cpu.regs.get .rsp))
    (hle : w ≤ targetBalance m a)
    (hst_res : (if w ≤ targetBalance m a then
      st.rip = e.base + 63#64 ∧ st.regs.get .rax = 0#64 ∧
        st.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))
      else st.rip = e.base + 69#64 ∧ st.regs.get .rax = 4#64 ∧ st.mem = e.cpu.mem)) :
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
  simp only [hle, ↓reduceIte] at hst_res
  rcases hst_res with ⟨hst_rip, hst_rax, hst_mem⟩
  have hst_load : bytesLoaded (presetBytes a.preset) e.base st.mem := by
    rw [hst_mem]
    have hsz := presetBytes_size a.preset
    refine bytesLoaded_of_writeSize_q hload0 hout_fit (fun p hp hcode => ?_)
    have hcode' : code e p := by simpa [code, hts70, hsz] using hcode
    exact hadm.dataApart p hp hcode'
  have hret_slot : st.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hst_mem]
    apply readSize_eq_of_agree
    intro j hj
    have hst_p := stack_slot_of_add hbound hadm.stackFits hj
    have hnw : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      (hadm.stackApart _ hst_p).2.2
    exact writeSize_q_unchanged e.cpu.mem a.out _ hout_fit _ hnw
  have hret_step := eval_ret e m a hadm hbound hfetch st 63 (Or.inl rfl) hst_live hst_rip
    hst_load hst_rsp hret_slot
  rcases hret_step with ⟨hf_ret, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs, hf_acc⟩
  obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i20 st := ⟨_, rfl⟩
  rw [← hf_raw] at hf_live hf_mem hf_rip hf_rsp hf_rax hf_df hf_cs
  let preTrace := (observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)
  let loopTrace := (observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)
  let tailTrace := (observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)
  let trace := preTrace ++ loopTrace ++ tailTrace ++ [(st.rip, i20)]
  have hrun_full : Run e.fetch e.cpu trace f :=
    Run.append (Run.append (Run.append hpre_run hloop_run) htail_run) (.step hst_live hf_ret (hf_raw ▸ .nil f))
  have hmap_pre : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = preRetInstrs m a := by
    simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
    rw [observe_map_snd, observe_map_snd, observe_map_snd]
    rfl
  have hmap_full : trace.map Prod.snd = fullInstrs m a := by
    simp only [trace, List.map_append, hmap_pre, fullInstrs]
    simp
  have hnc : ∀ p ∈ preTrace ++ loopTrace ++ tailTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    have hp2 : p.2 ∈ preRetInstrs m a := by
      rw [← hmap_pre]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := preRetInstrs_no_call_ret m a p.2 hp2
    exact ⟨h.2, h.1⟩
  have hcl : closes 0 trace = true := closes_append_ret hnc rfl
  have hobs_full : observe e.cpu (fullInstrs m a) =
      observe e.cpu [i0, i1, i2, i3] ++
      observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++
      observe sl (tailPreInstrs m a) ++
      [(st, i20)] := by
    have hfi : fullInstrs m a =
        (([i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++ tailPreInstrs m a) ++ [i20] := rfl
    simp only [hfi, observe_append, List.foldl_append, hpre_fold, hloop_fold, htail_fold]
    rfl
  have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
      fullAccesses m a (e.cpu.regs.get .rsp) := by
    rw [hobs_full, accessList_append, accessList_append, accessList_append,
      hpre_acc, hloop_acc]
    have hacc_ret : accessList [(st, i20)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simpa [accessList] using hf_acc
    rw [hacc_ret, List.append_assoc, List.append_assoc, htail_acc]
    unfold fullAccesses
    simp only [List.append_assoc]
  have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
    intro y hy
    rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hy
    rcases hy with ((hy | hy) | hy) | hy
    · exact (preRetInstrs_no_call_ret m a y.snd (by
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (observe_mem_snd hy)))))).2
    · exact (loopPreInstrs_no_call_ret m a 0 (withdrawalsCount m a) 0 y.snd (observe_mem_snd hy)).2
    · exact (preRetInstrs_no_call_ret m a y.snd (by
        exact List.mem_append.mpr (Or.inr (observe_mem_snd hy)))).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hy]; rfl
  have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    intro z hz
    rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hpre_obs_rsp z hz
    · exact hloop_obs_rsp z hz
    · exact htail_obs_rsp z hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hz]; exact hst_rsp
  have hf_cs' : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hf_cs g hg]; exact hst_cs g hg
  have hf_res : finalStateCond m a e.cpu f := by
    have hf_rax' : f.regs.get .rax = 0#64 := by rw [hf_rax, hst_rax]
    have hf_mem' : f.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w)) := by
      rw [hf_mem, hst_mem]
    refine ⟨fun _ hw' => (by rw [hw] at hw'; cases hw'), fun w' hw' => ?_⟩
    rw [hw] at hw'; cases hw'
    simp only [hle, ↓reduceIte]
    exact ⟨hf_rax', hf_mem'⟩
  exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
    hf_rip hf_rsp (by rw [hf_df, hst_df]) hf_cs' hf_res


private theorem eval_fn_ok_gt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (s4 : Cpu)
    (hpre_fold : ([i0, i1, i2, i3] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s4)
    (hpre_run : Run e.fetch e.cpu ((observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)) s4)
    (hpre_obs_rsp : ∀ z ∈ observe e.cpu [i0, i1, i2, i3], z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hpre_acc : accessList (observe e.cpu [i0, i1, i2, i3]) =
      [⟨false, addr a.validator_index, 8⟩, ⟨false, addr (a.withdrawals + 16), 8⟩])
    (sl : Cpu)
    (hloop_fold : (loopPreInstrs m a 0 (withdrawalsCount m a) 0).foldl (fun st i => X86.step i st) s4 = sl)
    (hloop_run : Run e.fetch s4
      ((observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)) sl)
    (hloop_obs_rsp : ∀ z ∈ observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0),
      z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hloop_acc : accessList (observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)) =
      loopAccesses m a 0 (withdrawalsCount m a) 0)
    (w : Nat) (hw : expectedWithdrawn m a = .ok w)
    (st : Cpu)
    (htail_fold : (tailPreInstrs m a).foldl (fun st i => X86.step i st) sl = st)
    (htail_run : Run e.fetch sl ((observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)) st)
    (hst_live : st.ms = none) (hst_df : st.flags.df = false)
    (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp)
    (hst_cs : ∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g)
    (htail_obs_rsp : ∀ z ∈ observe sl (tailPreInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (htail_acc : accessList (observe sl (tailPreInstrs m a)) ++
      [⟨false, e.cpu.regs.get .rsp, 8⟩] = tailAccesses m a (e.cpu.regs.get .rsp))
    (hle : ¬(w ≤ targetBalance m a))
    (hst_res : (if w ≤ targetBalance m a then
      st.rip = e.base + 63#64 ∧ st.regs.get .rax = 0#64 ∧
        st.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (targetBalance m a - w))
      else st.rip = e.base + 69#64 ∧ st.regs.get .rax = 4#64 ∧ st.mem = e.cpu.mem)) :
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
  simp only [hle, ↓reduceIte] at hst_res
  rcases hst_res with ⟨hst_rip, hst_rax, hst_mem⟩
  have hst_load : bytesLoaded (presetBytes a.preset) e.base st.mem := by rw [hst_mem]; exact hload0
  have hret_slot : st.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hst_mem]
  have hret_step := eval_ret e m a hadm hbound hfetch st 69 (Or.inr rfl) hst_live hst_rip
    hst_load hst_rsp hret_slot
  rcases hret_step with ⟨hf_ret, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs, hf_acc⟩
  obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i20 st := ⟨_, rfl⟩
  rw [← hf_raw] at hf_live hf_mem hf_rip hf_rsp hf_rax hf_df hf_cs
  let preTrace := (observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)
  let loopTrace := (observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)
  let tailTrace := (observe sl (tailPreInstrs m a)).map fun x => (x.1.rip, x.2)
  let trace := preTrace ++ loopTrace ++ tailTrace ++ [(st.rip, i20)]
  have hrun_full : Run e.fetch e.cpu trace f :=
    Run.append (Run.append (Run.append hpre_run hloop_run) htail_run) (.step hst_live hf_ret (hf_raw ▸ .nil f))
  have hmap_pre : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = preRetInstrs m a := by
    simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
    rw [observe_map_snd, observe_map_snd, observe_map_snd]
    rfl
  have hmap_full : trace.map Prod.snd = fullInstrs m a := by
    simp only [trace, List.map_append, hmap_pre, fullInstrs]
    simp
  have hnc : ∀ p ∈ preTrace ++ loopTrace ++ tailTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    have hp2 : p.2 ∈ preRetInstrs m a := by
      rw [← hmap_pre]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := preRetInstrs_no_call_ret m a p.2 hp2
    exact ⟨h.2, h.1⟩
  have hcl : closes 0 trace = true := closes_append_ret hnc rfl
  have hobs_full : observe e.cpu (fullInstrs m a) =
      observe e.cpu [i0, i1, i2, i3] ++
      observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++
      observe sl (tailPreInstrs m a) ++
      [(st, i20)] := by
    have hfi : fullInstrs m a =
        (([i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++ tailPreInstrs m a) ++ [i20] := rfl
    simp only [hfi, observe_append, List.foldl_append, hpre_fold, hloop_fold, htail_fold]
    rfl
  have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
      fullAccesses m a (e.cpu.regs.get .rsp) := by
    rw [hobs_full, accessList_append, accessList_append, accessList_append,
      hpre_acc, hloop_acc]
    have hacc_ret : accessList [(st, i20)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simpa [accessList] using hf_acc
    rw [hacc_ret, List.append_assoc, List.append_assoc, htail_acc]
    unfold fullAccesses
    simp only [List.append_assoc]
  have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
    intro y hy
    rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hy
    rcases hy with ((hy | hy) | hy) | hy
    · exact (preRetInstrs_no_call_ret m a y.snd (by
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (observe_mem_snd hy)))))).2
    · exact (loopPreInstrs_no_call_ret m a 0 (withdrawalsCount m a) 0 y.snd (observe_mem_snd hy)).2
    · exact (preRetInstrs_no_call_ret m a y.snd (by
        exact List.mem_append.mpr (Or.inr (observe_mem_snd hy)))).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hy]; rfl
  have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    intro z hz
    rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hpre_obs_rsp z hz
    · exact hloop_obs_rsp z hz
    · exact htail_obs_rsp z hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hz]; exact hst_rsp
  have hf_cs' : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hf_cs g hg]; exact hst_cs g hg
  have hf_res : finalStateCond m a e.cpu f := by
    have hf_rax' : f.regs.get .rax = 4#64 := by rw [hf_rax, hst_rax]
    have hf_mem' : f.mem = e.cpu.mem := by rw [hf_mem, hst_mem]
    refine ⟨fun _ hw' => (by rw [hw] at hw'; cases hw'), fun w' hw' => ?_⟩
    rw [hw] at hw'; cases hw'
    simp only [hle, ↓reduceIte]
    exact ⟨hf_rax', hf_mem'⟩
  exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
    hf_rip hf_rsp (by rw [hf_df, hst_df]) hf_cs' hf_res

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
  rcases hvm with ⟨v, hv, hp_v, hts_v, hfetch_v, hload_v, hEO_v, _⟩
  have hvb : variantBytes v = presetBytes a.preset := variantBytes_eq hv hp_v
  have hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base := by
    rw [hfetch_v, hvb, hp_v]
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hvb, ← hload_v]; exact hadm.loaded
  have hts70 : e.textSize = 70 := by rw [hts_v, hvb, presetBytes_size]
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hfit_w : Fits a.withdrawals (withdrawalsBytes m a.withdrawals) := hent.2.2.2.2.2.2.2.2.2.1
  have hout_fit : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s4, hpre_fold, hpre_run, hs4_live, hs4_rip, hs4_mem, hs4_df, hs4_rdi, hs4_rsi, hs4_rcx,
    hs4_r8, hs4_r9, hs4_rax, hs4_rsp, hs4_cs, hpre_obs_rsp, hpre_acc⟩ :=
    eval_pre e m a hent hadm hfetch hload0 hEO_v
  obtain ⟨sl, hloop_fold, hloop_run, hsl_live, hsl_mem, hsl_df, hsl_rsp, hsl_cs,
    hloop_obs_rsp, hloop_acc, hsl_res⟩ :=
    loop_eval e m a hfetch hload0 hmem0 hfit_w (withdrawalsCount m a) 0 0 s4
      (Nat.zero_add _) (by decide) hs4_live hs4_rip hs4_mem hs4_df hs4_rdi hs4_rsi hs4_rcx
      hs4_r8 hs4_r9 hs4_rax hs4_rsp hs4_cs
  cases hw : expectedWithdrawn m a with
  | error e_err =>
    have hw_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .error e_err := hw
    rw [hw_loop] at hsl_res
    rcases hsl_res with ⟨hsl_rip, hsl_rax⟩
    have hsl_load : bytesLoaded (presetBytes a.preset) e.base sl.mem := by rw [hsl_mem]; exact hload0
    have hret_slot : sl.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hsl_mem]
    have hret_step := eval_ret e m a hadm hbound hfetch sl 69 (Or.inr rfl) hsl_live hsl_rip
      hsl_load hsl_rsp hret_slot
    rcases hret_step with ⟨hf_ret, hf_live, hf_mem, hf_rip, hf_rsp, hf_rax, hf_df, hf_cs, hf_acc⟩
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i20 sl := ⟨_, rfl⟩
    rw [← hf_raw] at hf_live hf_mem hf_rip hf_rsp hf_rax hf_df hf_cs
    let preTrace := (observe e.cpu [i0, i1, i2, i3]).map fun x => (x.1.rip, x.2)
    let loopTrace := (observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0)).map fun x => (x.1.rip, x.2)
    let trace := preTrace ++ loopTrace ++ [(sl.rip, i20)]
    have hrun_pre_loop : Run e.fetch e.cpu (preTrace ++ loopTrace) sl :=
      Run.append hpre_run hloop_run
    have hrun_full : Run e.fetch e.cpu trace f :=
      Run.append hrun_pre_loop (.step hsl_live hf_ret (hf_raw ▸ .nil f))
    have hmap_pre_loop : (preTrace ++ loopTrace).map Prod.snd =
        [i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0 := by
      simp only [preTrace, loopTrace, List.map_append, List.map_map, Function.comp_def]
      rw [observe_map_snd, observe_map_snd]
    have hmap_full : trace.map Prod.snd = fullInstrs m a := by
      simp only [trace, List.map_append, hmap_pre_loop, fullInstrs, preRetInstrs, tailPreInstrs, hw]
      simp
    have hnc : ∀ p ∈ preTrace ++ loopTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      have hp2 : p.2 ∈ [i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0 := by
        rw [← hmap_pre_loop]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp3 : p.2 ∈ preRetInstrs m a := by
        simp only [preRetInstrs, tailPreInstrs, hw, List.append_nil]; exact hp2
      have h := preRetInstrs_no_call_ret m a p.2 hp3
      exact ⟨h.2, h.1⟩
    have hcl : closes 0 trace = true := closes_append_ret hnc rfl
    have hobs_full : observe e.cpu (fullInstrs m a) =
        observe e.cpu [i0, i1, i2, i3] ++
        observe s4 (loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++
        [(sl, i20)] := by
      have hfi : fullInstrs m a =
          ([i0, i1, i2, i3] ++ loopPreInstrs m a 0 (withdrawalsCount m a) 0) ++ [i20] := by
        simp [fullInstrs, preRetInstrs, tailPreInstrs, hw]
      rw [hfi, observe_append, observe_append, hpre_fold, List.foldl_append, hpre_fold, hloop_fold]
      rfl
    have hacc_full : accessList (observe e.cpu (fullInstrs m a)) =
        fullAccesses m a (e.cpu.regs.get .rsp) := by
      rw [hobs_full, accessList_append, accessList_append, hpre_acc, hloop_acc]
      have hacc_ret : accessList [(sl, i20)] = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simpa [accessList] using hf_acc
      rw [hacc_ret]
      simp [fullAccesses, tailAccesses, hw]
    have hnocall : ∀ y ∈ observe e.cpu (fullInstrs m a), isCall y.snd = false := by
      intro y hy
      rw [hobs_full, List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact (preRetInstrs_no_call_ret m a y.snd (by
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (observe_mem_snd hy)))))).2
      · exact (loopPreInstrs_no_call_ret m a 0 (withdrawalsCount m a) 0 y.snd (observe_mem_snd hy)).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy]; rfl
    have hobs_rsp : ∀ z ∈ observe e.cpu (fullInstrs m a), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz
      rw [hobs_full, List.mem_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · exact hpre_obs_rsp z hz
      · exact hloop_obs_rsp z hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hz]; exact hsl_rsp
    have hf_cs' : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g := by
      intro g hg; rw [hf_cs g hg]; exact hsl_cs g hg
    have hf_res : finalStateCond m a e.cpu f := by
      have hf_rax' : f.regs.get .rax = 4#64 := by rw [hf_rax, hsl_rax]
      have hf_mem' : f.mem = e.cpu.mem := by rw [hf_mem, hsl_mem]
      refine ⟨fun _ _ => ⟨hf_rax', hf_mem'⟩, fun _ hw' => by rw [hw] at hw'; cases hw'⟩
    exact eval_pkg e m a hent hadm hbound f trace hrun_full hcl hmap_full hacc_full hnocall hobs_rsp
      hf_rip hf_rsp (by rw [hf_df, hsl_df]) hf_cs' hf_res
  | ok w =>
    have hw_loop : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 = .ok w := hw
    rw [hw_loop] at hsl_res
    rcases hsl_res with ⟨hsl_rip, hsl_rdi, hsl_rsi, hsl_rcx, hsl_rax⟩
    obtain ⟨st, htail_fold, htail_run, hst_live, hst_df, hst_rsp, hst_cs, htail_obs_rsp,
      htail_acc, hst_res⟩ :=
      eval_tail e m a hent hfetch hload0 hmem0 hts70 hadm hw sl hsl_live hsl_rip hsl_mem hsl_df
        hsl_rdi hsl_rsi hsl_rcx hsl_rax hsl_rsp hsl_cs
    by_cases hle : w ≤ targetBalance m a
    · exact eval_fn_ok_le e m a hent hadm hbound hfetch hload0 hts70 hout_fit s4
        hpre_fold hpre_run hpre_obs_rsp hpre_acc sl hloop_fold hloop_run hloop_obs_rsp hloop_acc
        w hw st htail_fold htail_run hst_live hst_df hst_rsp hst_cs htail_obs_rsp htail_acc
        hle hst_res
    · exact eval_fn_ok_gt e m a hent hadm hbound hfetch hload0 s4
        hpre_fold hpre_run hpre_obs_rsp hpre_acc sl hloop_fold hloop_run hloop_obs_rsp hloop_acc
        w hw st htail_fold htail_run hst_live hst_df hst_rsp hst_cs htail_obs_rsp htail_acc
        hle hst_res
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
  rcases hent1 with ⟨_, hfit_st, _, _, hfit_part, _, hfit_vi, hidx_lt, _, hfit_w, _⟩
  have hti_eq : targetValidatorIndex m₁ a = targetValidatorIndex m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inr (Or.inl (within_val_idx_add a hfit_vi j hj)))) (fun h => h)
  have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hoff : 16 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by
      unfold withdrawalsBytes; omega
    exact hnonsec _ (Or.inr (Or.inr (Or.inr (within_withdrawals_field_add m₁ a hfit_w hoff j hj))))
      (fun h => h)
  have hvi_eq : ∀ k < withdrawalsCount m₁ a,
      withdrawalValidatorIndex m₁ a k = withdrawalValidatorIndex m₂ a k := by
    intro k hk
    apply u64At_eq_of_agree
    intro j hj
    have hk_lt : k < listCount m₁ a.withdrawals := by dsimp only [withdrawalsCount] at hk; omega
    have hoff : 24 + k * withdrawalStride + 8 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by
      unfold withdrawalsBytes withdrawalStride
      have hm := Nat.mul_le_mul_right 48 (by omega : k + 1 ≤ listCount m₁ a.withdrawals)
      omega
    have hw := within_withdrawals_field_add m₁ a hfit_w hoff j hj
    exact hnonsec _ (Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw))))
      (fun h => h)
  have hamt_eq : ∀ k < withdrawalsCount m₁ a,
      withdrawalAmount m₁ a k = withdrawalAmount m₂ a k := by
    intro k hk
    apply u64At_eq_of_agree
    intro j hj
    have hk_lt : k < listCount m₁ a.withdrawals := by dsimp only [withdrawalsCount] at hk; omega
    have hoff : 24 + k * withdrawalStride + 40 + 8 ≤ withdrawalsBytes m₁ a.withdrawals := by
      unfold withdrawalsBytes withdrawalStride
      have hm := Nat.mul_le_mul_right 48 (by omega : k + 1 ≤ listCount m₁ a.withdrawals)
      omega
    have hw := within_withdrawals_field_add m₁ a hfit_w hoff j hj
    exact hnonsec _ (Or.inr (Or.inr (Or.inr (by simpa [withdrawalAddr, Nat.add_assoc] using hw))))
      (fun h => h)
  have hbp_eq : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hfit_st (balances_offset_fits a.preset) j hj))
      (fun h => h)
  have hba_eq : balanceAddr m₁ a (targetValidatorIndex m₁ a) =
      balanceAddr m₂ a (targetValidatorIndex m₂ a) := by
    unfold balanceAddr; rw [hbp_eq, hti_eq]
  have htb_eq : targetBalance m₁ a = targetBalance m₂ a := by
    unfold targetBalance
    rw [← hba_eq]
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_balance_at_add m₁ a hfit_part hidx_lt j hj)))
      (fun h => h)
  have hloop_eq : ∀ rem idx acc, idx + rem = withdrawalsCount m₁ a →
      withdrawnSumLoop m₁ a acc rem idx = withdrawnSumLoop m₂ a acc rem idx ∧
      loopPreInstrs m₁ a acc rem idx = loopPreInstrs m₂ a acc rem idx ∧
      loopAccesses m₁ a acc rem idx = loopAccesses m₂ a acc rem idx := by
    intro rem
    induction rem with
    | zero =>
      intro idx acc _
      exact ⟨rfl, rfl, rfl⟩
    | succ rem ih =>
      intro idx acc hsum
      have hidx_k : idx < withdrawalsCount m₁ a := by omega
      have hvi := hvi_eq idx hidx_k
      have hamt := hamt_eq idx hidx_k
      unfold withdrawnSumLoop loopPreInstrs loopAccesses
      rw [hvi, hti_eq, hamt]
      by_cases h1 : withdrawalValidatorIndex m₂ a idx = targetValidatorIndex m₂ a
      · simp only [h1, ↓reduceIte]
        by_cases h2 : acc + withdrawalAmount m₂ a idx < 2 ^ 64
        · simp only [h2, ↓reduceIte]
          have hih1 := ih (idx + 1) (acc + withdrawalAmount m₂ a idx) (by omega)
          exact ⟨hih1.1, by rw [hih1.2.1], by rw [hih1.2.2]⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨by simp, by simp, by simp⟩
      · simp only [h1, ↓reduceIte]
        have hih2 := ih (idx + 1) acc (by omega)
        exact ⟨hih2.1, by rw [hih2.2.1], by rw [hih2.2.2]⟩
  have hloop0 := hloop_eq (withdrawalsCount m₁ a) 0 0 (Nat.zero_add _)
  have hexp_eq : expectedWithdrawn m₁ a = expectedWithdrawn m₂ a := by
    unfold expectedWithdrawn; rw [← hwc_eq]; exact hloop0.1
  have hloop_instrs_eq : loopPreInstrs m₁ a 0 (withdrawalsCount m₁ a) 0 =
      loopPreInstrs m₂ a 0 (withdrawalsCount m₂ a) 0 := by
    rw [← hwc_eq]; exact hloop0.2.1
  have hloop_acc_eq : loopAccesses m₁ a 0 (withdrawalsCount m₁ a) 0 =
      loopAccesses m₂ a 0 (withdrawalsCount m₂ a) 0 := by
    rw [← hwc_eq]; exact hloop0.2.2
  have htail_instrs_eq : tailPreInstrs m₁ a = tailPreInstrs m₂ a := by
    unfold tailPreInstrs; rw [hexp_eq, htb_eq]
  have hfull_instrs_eq : fullInstrs m₁ a = fullInstrs m₂ a := by
    unfold fullInstrs preRetInstrs; rw [hloop_instrs_eq, htail_instrs_eq]
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have htail_acc_eq : tailAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      tailAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    unfold tailAccesses; rw [hexp_eq, htb_eq, hba_eq, hrsp_eq]
  have hfull_acc_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) =
      fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    unfold fullAccesses; rw [hloop_acc_eq, htail_acc_eq]
  have hstack_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p; simp [stack, stackLow, hpub.2.2.2.1, hrsp_eq]
  have hcode_eq : ∀ p, code e₁ p ↔ code e₂ p := by
    intro p; simp [code, hpub.1, hpub.2.1]
  have hfilt_eq : ∀ p,
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hstack_eq p)
    have h2 : decide (code e₁ p) = decide (code e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hcode_eq p)
    rw [h1, h2]
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2,
    hfull_acc_eq, hfull_instrs_eq]
  refine ⟨List.filter_congr (fun p _ => hfilt_eq p),
    List.filter_congr (fun p _ => hfilt_eq p), rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x210000, 0x220000⟩
  let mem0 : Mem := mkCodeMem base bytes1
  let mem1 : Mem := mem0.writeSize .q (addr (a.state + balancesOffset .minimal))
    (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
  let mem : Mem := mem1.writeSize .q (addr (a.state + balancesOffset .minimal + 8)) 1#64
  let regs0 : Regs := default
  let regs1 := regs0.set .rsp rsp
  let regs2 := regs1.set .rdi (addr a.state)
  let regs3 := regs2.set .rsi (addr a.validator_index)
  let regs4 := regs3.set .rdx (addr a.withdrawals)
  let regs := regs4.set .rcx (addr a.out)
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let m : Lantern.Reference.Memory := fun p => mem.read p
  let auth : Authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  let v : Variant := ⟨none, .minimal, some .gloas, 1⟩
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
  have hv : v ∈ variants := by decide
  have himg : HasImage e v := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hload0 : bytesLoaded bytes1 base mem0 := mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hload1 : bytesLoaded bytes1 base mem1 := by
    refine bytesLoaded_of_writeSize_q hload0 (by unfold Fits a balancesOffset; decide) (fun p hp hcode => ?_)
    dsimp only [Within, a, balancesOffset] at hp
    have hlt : (p - base).toNat < 70 := by simpa [show bytes1.size = 70 by decide] using hcode
    have hp_lt : p.toNat < 0x10000 + 70 := by
      have hsub : (p - base).toNat < 70 := hlt
      dsimp only [base] at hsub
      bv_omega
    omega
  have hload : bytesLoaded bytes1 base mem := by
    refine bytesLoaded_of_writeSize_q hload1 (by unfold Fits a balancesOffset; decide) (fun p hp hcode => ?_)
    dsimp only [Within, a, balancesOffset] at hp
    have hlt : (p - base).toNat < 70 := by simpa [show bytes1.size = 70 by decide] using hcode
    have hp_lt : p.toNat < 0x10000 + 70 := by
      have hsub : (p - base).toNat < 70 := hlt
      dsimp only [base] at hsub
      bv_omega
    omega
  have hmk_outside : ∀ p, (∀ k : Fin bytes1.size, p ≠ base + BitVec.ofNat 64 k.val) → mem0.read p = 0#8 := by
    intro p hp
    dsimp only [mem0, mkCodeMem, Mem.read]
    have hnone : ((List.finRange bytes1.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes1[i.val].toNat)).find? (fun x => x.1 == p) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_map, List.mem_finRange] at hx
      rcases hx with ⟨k, _, rfl⟩
      simp only [beq_iff_eq]
      exact Ne.symm (hp k)
    rw [hnone]; rfl
  have hpart_off : balancesPartOffset m a = beaconStateMinBytes .minimal := by
    unfold balancesPartOffset
    change readLE (fun p => mem.read p) (a.state + balancesOffset .minimal) 8 = beaconStateMinBytes .minimal
    have hagree : ∀ j < 8, mem.read (addr (a.state + balancesOffset .minimal + j)) =
        mem1.read (addr (a.state + balancesOffset .minimal + j)) := by
      intro j hj
      apply writeSize_q_unchanged mem1 _ _ (by unfold Fits a balancesOffset; decide)
      dsimp only [Within, a, balancesOffset]
      have hlt : 0x100000 + 0x1138 + j < 2 ^ 64 := by omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    have h1 : readLE (fun p => mem.read p) (a.state + balancesOffset .minimal) 8 =
        readLE (fun p => mem1.read p) (a.state + balancesOffset .minimal) 8 :=
      readLE_eq_of_agree (fun p => mem.read p) (fun p => mem1.read p)
        (a.state + balancesOffset .minimal) 8 hagree
    rw [h1]
    change readLE (mem0.writeN (addr (a.state + balancesOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) 8).read (a.state + balancesOffset .minimal) 8 =
      beaconStateMinBytes .minimal
    rw [readLE_write8 mem0 _ _ (by unfold Fits a balancesOffset; decide), BitVec.toNat_ofNat]
    decide
  have hpart_cnt : balancesCount m a = 1 := by
    unfold balancesCount
    change readLE (mem1.writeN (addr (a.state + balancesOffset .minimal + 8)) 1#64 8).read
      (a.state + balancesOffset .minimal + 8) 8 = 1
    rw [readLE_write8 mem1 _ _ (by unfold Fits a balancesOffset; decide)]
    decide
  have h_zero_region : ∀ baseAddr, 0x10000 + 70 ≤ baseAddr → baseAddr + 8 ≤ 2 ^ 64 →
      (∀ j < 8, ¬Within (a.state + balancesOffset .minimal) 8 (addr (baseAddr + j))) →
      (∀ j < 8, ¬Within (a.state + balancesOffset .minimal + 8) 8 (addr (baseAddr + j))) →
      u64At m baseAddr = 0 := by
    intro baseAddr hlo hhi hnw1 hnw2
    change readLE m baseAddr 8 = 0
    have hz : ∀ w ≤ 8, ∀ off, (∀ j < w, m (addr (baseAddr + off + j)) = 0#8) →
        readLE m (baseAddr + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro hw off hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt m (baseAddr + off)).toNat = 0 := by simp [byteAt, hb0]
        have hrest := ih (by omega) (off + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
        have hrest' : readLE m (baseAddr + off + 1) w = 0 := by simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    refine hz 8 (Nat.le_refl 8) 0 (fun j hj => ?_)
    have hj8 : j < 8 := by omega
    have hlt_b : baseAddr + j < 2 ^ 64 := by omega
    simp only [Nat.add_zero]
    dsimp only [m, mem, mem1]
    rw [writeSize_q_unchanged _ _ _ (by unfold Fits a balancesOffset; decide) _ (hnw2 j hj8),
      writeSize_q_unchanged _ _ _ (by unfold Fits a balancesOffset; decide) _ (hnw1 j hj8)]
    apply hmk_outside
    intro k heq
    have h1 := congrArg BitVec.toNat heq
    have hklt : k.val < 70 := by simpa [show bytes1.size = 70 by decide] using k.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base, addr] at h1
    omega
  have hvi0 : targetValidatorIndex m a = 0 := by
    refine h_zero_region a.validator_index (by dsimp [a]; omega) (by dsimp [a]; omega) ?_ ?_ <;>
    · intro j hj; unfold Within addr a balancesOffset
      dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hwc0 : withdrawalsCount m a = 0 := by
    refine h_zero_region (a.withdrawals + 16) (by dsimp [a]; omega) (by dsimp [a]; omega) ?_ ?_ <;>
    · intro j hj; unfold Within addr a balancesOffset
      dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨e, m, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide,
      ?_, ?_, ?_, by decide, by unfold Fits a; decide, ?_, by decide, ?_,
      by decide, by unfold Fits a; decide,
      by unfold Apart a beaconStateMinBytes; decide, ?_,
      by unfold Apart a; decide, ?_⟩
    · rw [hpart_off]; decide
    · rw [hpart_off]; decide
    · rw [hpart_off, hpart_cnt]; unfold Fits a beaconStateMinBytes; decide
    · rw [hvi0, hpart_cnt]; omega
    · have hwc0' : listCount m a.withdrawals = 0 := hwc0
      unfold withdrawalsBytes; rw [hwc0']; unfold Fits a; decide
    · rw [hpart_off, hpart_cnt]; unfold Apart a beaconStateMinBytes; decide
    · have hwc0' : listCount m a.withdrawals = 0 := hwc0
      unfold withdrawalsBytes; rw [hwc0']; unfold Apart a; decide
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, GetBalanceAfterWithdrawals.argsList, a, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi4 : i < 4 := by simpa [argsList, GetBalanceAfterWithdrawals.argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, cpu, regs, regs4, regs3, regs2, regs1, argsList,
              GetBalanceAfterWithdrawals.argsList, a, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hmem_rsp : mem.readSize .q rsp = mem0.readSize .q rsp := by
            apply readSize_eq_of_agree
            intro j hj
            dsimp only [mem, mem1]
            have hnw2 : ¬Within (a.state + balancesOffset .minimal + 8) 8 (rsp + BitVec.ofNat 64 j) := by
              unfold Within a balancesOffset rsp; bv_omega
            have hnw1 : ¬Within (a.state + balancesOffset .minimal) 8 (rsp + BitVec.ofNat 64 j) := by
              unfold Within a balancesOffset rsp; bv_omega
            rw [writeSize_q_unchanged _ _ _ (by unfold Fits a balancesOffset; decide) _ hnw2,
              writeSize_q_unchanged _ _ _ (by unfold Fits a balancesOffset; decide) _ hnw1]
          have hr0 : mem0.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hmem_rsp, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, regs4, regs3, regs2, regs1, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 70
            bv_omega
          · dsimp only [spec, GetBalanceAfterWithdrawals.spec, readable]
            have hwc0' : listCount m a.withdrawals = 0 := hwc0
            unfold withdrawalsBytes
            rw [hpart_off, hpart_cnt, hwc0']
            unfold Within a beaconStateMinBytes
            bv_omega
          · dsimp only [spec, GetBalanceAfterWithdrawals.spec, writable]
            unfold Within a; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 70
          unfold Within a at hp
          bv_omega
        codePerm := fun _ _ => ⟨trivial, trivial⟩
        stackPerm := fun _ _ => ⟨trivial, trivial⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ _ => ⟨trivial, trivial⟩ }

end Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals

namespace Lantern.X86_64.lantern_get_balance_after_withdrawals

abbrev machine := Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals.stepBound
abbrev equal := Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals.equal
abbrev publicTrace := Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals.publicTrace
abbrev nonVacuity := Lantern.Proofs.X86_64.lantern_get_balance_after_withdrawals.nonVacuity

end Lantern.X86_64.lantern_get_balance_after_withdrawals
