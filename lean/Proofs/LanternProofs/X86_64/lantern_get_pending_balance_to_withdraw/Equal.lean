import LanternReference.GetPendingBalanceToWithdraw
import LanternModels.X86_64.lantern_get_pending_balance_to_withdrawImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_pending_balance_to_withdraw` (`fork` object, 59 bytes,
presets `mainnet`/`minimal`, forks `electra..gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_get_pending_balance_to_withdraw

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_pending_balance_to_withdraw
open Lantern.Reference
open Lantern.Reference.GetPendingBalanceToWithdraw
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetPendingBalanceToWithdraw.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetPendingBalanceToWithdraw.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 + 9 * partCount m a

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes1
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes3
  | ⟨none, .minimal, _, _⟩ => bytes2
  | _ => bytes0

def forkPresetBytes (p : Preset) (fk : Fork) : ByteArray :=
  match p, fk with
  | .mainnet, .gloas => bytes1
  | .mainnet, _ => bytes0
  | .minimal, .gloas => bytes3
  | .minimal, _ => bytes2

private theorem forkPresetBytes_size (p : Preset) (fk : Fork) :
    (forkPresetBytes p fk).size = 59 := by
  cases p <;> cases fk <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset} {fk : Fork}
    (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantBytes v = forkPresetBytes p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> · subst hp; cases hfk; rfl

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i1 (p : Preset) (fk : Fork) : Instr :=
  ⟨.mov .q (.reg .rcx)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset p fk) }), 7⟩
private def i2 (p : Preset) (fk : Fork) : Instr :=
  ⟨.mov .q (.reg .r8)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (pendingPartialWithdrawalsOffset p fk) }), 7⟩
private def i3 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i4 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i5 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i6 : Instr := ⟨.jcc .e 0x14#64, 2⟩
private def i7 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8 }), 3⟩
private def i8 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private def i9 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 8#64 }), 4⟩
private def i10 : Instr := ⟨.jcc .b 0x0f#64, 2⟩
private def i11 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 withdrawalMemBytes)), 4⟩
private def i12 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i13 : Instr := ⟨.jmp (.rel 0xffffffffffffffe7#64), 2⟩
private def i14 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i15 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i16 : Instr := ⟨.ret, 1⟩
private def i17 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i18 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (fk : Fork) : Nat → Option Instr
  | 0x00 => some i0
  | 0x03 => some (i1 p fk)
  | 0x0a => some (i2 p fk)
  | 0x11 => some i3
  | 0x14 => some i4
  | 0x16 => some i5
  | 0x19 => some i6
  | 0x1b => some i7
  | 0x1e => some i8
  | 0x20 => some i9
  | 0x24 => some i10
  | 0x26 => some i11
  | 0x2a => some i12
  | 0x2d => some i13
  | 0x2f => some i14
  | 0x32 => some i15
  | 0x34 => some i16
  | 0x35 => some i17
  | 0x3a => some i18
  | _    => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset (v.fork.getD .electra)) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ### Offset, Arithmetic & Memory Helpers -/

private theorem part_offset_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem count_offset_fits (p : Preset) (fk : Fork) :
    pendingPartialWithdrawalsCountOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem fits_part_off (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + pendingPartialWithdrawalsOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := part_offset_fits a.preset a.fork
  omega

private theorem fits_part_cnt (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := count_offset_fits a.preset a.fork
  omega

private theorem within_state_field_add (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset a.fork)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork) (addr (a.state + off + j)) := by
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

private theorem stack_slot_of_add {e : Env} {j : Nat} (hb : 8 ≤ e.bound)
    (hs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hj : j < 8) : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  simp only [stack, stackLow]
  bv_omega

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
    (hb : 8 ≤ e.bound)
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

/-! ### Step & Flag Helpers -/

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
  have h := step_add_reg_op .q r false (.mem ea) (s := s) (len := len) hlive
    (by simp [Operand.locked, hl])
  simp only [Bool.false_eq_true, ↓reduceIte, Cpu.readOperand, Cpu.readMem, getReg_q,
    Flags.addResult, trunc_q, Value.writeView] at h
  exact h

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

private theorem cc_e_of_zf (f : Flags) : Cc.eval .e f = f.zf := rfl
private theorem cc_ne_of_zf (f : Flags) : Cc.eval .ne f = !f.zf := rfl
private theorem cc_b_of_cf (f : Flags) : Cc.eval .b f = f.cf := rfl

private theorem zf_sub_q (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; bv_omega
  · intro h; rw [h, BitVec.sub_self]; rfl

private theorem cf_add_q (a b : Val) (f : Flags) :
    (Flags.add .q a b f).cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  simp [Flags.add, Flags.addCF, uval_q]

private theorem observe_map_snd (s : Cpu) (l : List Instr) :
    (observe s l).map Prod.snd = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [observe, ih]

/-! ### Trace & DataAccess Invariants -/

private def loopInstrs (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Instr
  | _, _, 0 => [i5, i6]
  | acc, idx, rem + 1 =>
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      if acc + entryAmount m a idx < 2 ^ 64 then
        [i5, i6, i7, i8, i9, i10, i11, i12, i13] ++
          loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        [i5, i6, i7, i8, i9, i10]
    else
      [i5, i6, i7, i8, i11, i12, i13] ++ loopInstrs m a acc (idx + 1) rem

private def tailInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  match loopOutcome m a 0 0 (partCount m a) with
  | some _ => [i14, i15, i16]
  | none => [i17, i18]

private def fullInstrs (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [i0, i1 a.preset a.fork, i2 a.preset a.fork, i3, i4] ++
    loopInstrs m a 0 0 (partCount m a) ++ tailInstrs m a

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩
    if entryValidatorIndex m a idx = validatorIndexVal m a then
      let rdAmt : DataAccess := ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩
      if acc + entryAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: loopAccesses m a (acc + entryAmount m a idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: loopAccesses m a acc (idx + 1) rem

private def tailAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  match loopOutcome m a 0 0 (partCount m a) with
  | some _ => [⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩]
  | none => [⟨false, rsp0, 8⟩]

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨false, addr a.validatorIndex, 8⟩,
   ⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩,
   ⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩] ++
    loopAccesses m a 0 0 (partCount m a) ++
    tailAccesses m a rsp0

private theorem loopInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx,
      (loopInstrs m a acc idx rem).length ≤
        match loopOutcome m a acc idx rem with
        | some _ => 2 + 9 * rem
        | none => 9 * rem
  | 0, acc, _ => by simp [loopInstrs, loopOutcome]
  | rem + 1, acc, idx => by
    simp only [loopInstrs, loopOutcome]
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte]
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte]
        have ih := loopInstrs_length_le m a rem (acc + entryAmount m a idx) (idx + 1)
        cases hres : loopOutcome m a (acc + entryAmount m a idx) (idx + 1) rem with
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
      have ih := loopInstrs_length_le m a rem acc (idx + 1)
      cases hres : loopOutcome m a acc (idx + 1) rem with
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

private theorem fullInstrs_length_le (m : Lantern.Reference.Memory) (a : Args) :
    (fullInstrs m a).length ≤ stepBound m a := by
  unfold fullInstrs tailInstrs stepBound
  have hl := loopInstrs_length_le m a (partCount m a) 0 0
  cases hres : loopOutcome m a 0 0 (partCount m a) with
  | some _ =>
    rw [hres] at hl; dsimp only at hl ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h8 : 5 + (2 + 9 * partCount m a) + 3 = 10 + 9 * partCount m a := by omega
    calc 5 + (loopInstrs m a 0 0 (partCount m a)).length + 3
        ≤ 5 + (2 + 9 * partCount m a) + 3 := Nat.add_le_add_right (Nat.add_le_add_left hl 5) 3
      _ = 10 + 9 * partCount m a := h8
  | none =>
    rw [hres] at hl; dsimp only at hl ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h7 : 5 + 9 * partCount m a + 2 = 7 + 9 * partCount m a := by omega
    calc 5 + (loopInstrs m a 0 0 (partCount m a)).length + 2
        ≤ 5 + 9 * partCount m a + 2 := Nat.add_le_add_right (Nat.add_le_add_left hl 5) 2
      _ = 7 + 9 * partCount m a := h7
      _ ≤ 10 + 9 * partCount m a := by omega

private theorem loopInstrs_no_call_ret (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem acc idx, ∀ x ∈ loopInstrs m a acc idx rem, isReturn x = false ∧ isCall x = false
  | 0, _, _, x, hx => by
    simp only [loopInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | rem + 1, acc, idx, x, hx => by
    simp only [loopInstrs] at hx
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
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
        · exact loopInstrs_no_call_ret m a rem (acc + entryAmount m a idx) (idx + 1) x hmem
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
      · exact loopInstrs_no_call_ret m a rem acc (idx + 1) x hmem

private theorem loopAccesses_mem_readable (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a)) :
    ∀ rem acc idx, idx + rem = partCount m a →
      ∀ accd ∈ loopAccesses m a acc idx rem,
        accd.write = false ∧ accd.bytes = 8 ∧
        (∀ j, j < accd.bytes →
          spec.readable m a (accd.address + BitVec.ofNat 64 j))
  | 0, _, _, _, _, hx => by simp [loopAccesses] at hx
  | rem + 1, acc, idx, hsum, accd, hx => by
    have hidx : idx < partCount m a := by omega
    simp only [loopAccesses] at hx
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · simp only [hmatch, ↓reduceIte] at hx
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · simp only [hstep, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | rfl | hrest
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx (by decide : withdrawalValidatorIndexOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
            dsimp only at hj; unfold Fits withdrawalValidatorIndexOffset at *; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            dsimp only at hj; unfold Fits withdrawalAmountOffset at *; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · exact loopAccesses_mem_readable m a hpart rem (acc + entryAmount m a idx) (idx + 1) (by omega) accd hrest
      · simp only [hstep, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx (by decide : withdrawalValidatorIndexOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
            dsimp only at hj; unfold Fits withdrawalValidatorIndexOffset at *; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
        · refine ⟨rfl, rfl, fun j hj => ?_⟩
          have hfit' := fits_withdrawal_field m a hpart hidx (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalAmountOffset) j (by
            dsimp only at hj; unfold Fits withdrawalAmountOffset at *; omega)
          rw [hadd]
          exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
    · simp only [hmatch, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · refine ⟨rfl, rfl, fun j hj => ?_⟩
        have hfit' := fits_withdrawal_field m a hpart hidx (by decide : withdrawalValidatorIndexOffset + 8 ≤ withdrawalMemBytes)
        have hadd := addr_add_nat (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) j (by
          dsimp only at hj; unfold Fits withdrawalValidatorIndexOffset at *; omega)
        rw [hadd]
        exact Or.inr (Or.inl (within_withdrawal_field_add m a hpart hidx (by decide) j hj))
      · exact loopAccesses_mem_readable m a hpart rem acc (idx + 1) (by omega) accd hrest

/-! ### Loop Simulation -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base)
    (hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem)
    (hm_all : ∀ p, e.cpu.mem.read p = m p)
    (hpart : Fits (a.state + partOffset m a) (withdrawalMemBytes * partCount m a))
    (rem idx acc : Nat) (hsum : idx + rem = partCount m a) (hacc_lt : acc < 2 ^ 64)
    (s : Cpu)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 0x16#64) (hsmem : s.mem = e.cpu.mem)
    (hdf : s.flags.df = false)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 (validatorIndexVal m a))
    (hrcx : s.regs.get .rcx = BitVec.ofNat 64 rem)
    (hr8 : s.regs.get .r8 = addr (withdrawalAddr m a idx))
    (hrax : s.regs.get .rax = BitVec.ofNat 64 acc)
    (hrdx : s.regs.get .rdx = addr a.out)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) :
    let sf := (loopInstrs m a acc idx rem).foldl (fun st i => X86.step i st) s
    Run e.fetch s ((observe s (loopInstrs m a acc idx rem)).map fun x => (x.1.rip, x.2)) sf ∧
    (∀ x ∈ loopInstrs m a acc idx rem, isReturn x = false ∧ isCall x = false) ∧
    sf.ms = none ∧ sf.mem = e.cpu.mem ∧ sf.flags.df = false ∧
    sf.regs.get .rdx = addr a.out ∧ sf.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
    (∀ z ∈ observe s (loopInstrs m a acc idx rem), z.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
    accessList (observe s (loopInstrs m a acc idx rem)) = loopAccesses m a acc idx rem ∧
    match loopOutcome m a acc idx rem with
    | some total => sf.rip = e.base + 0x2f#64 ∧ sf.regs.get .rax = BitVec.ofNat 64 total
    | none => sf.rip = e.base + 0x35#64 := by
  induction rem generalizing acc idx s with
  | zero =>
    have hsz : (forkPresetBytes a.preset a.fork).size = 59 := forkPresetBytes_size a.preset a.fork
    have hload : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s.mem := by rw [hsmem]; exact hload0
    -- i5: test %rcx, %rcx at 0x16 (22)
    have hf22 : e.fetch s = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s 22 i5 hload hrip rfl (by simp [i5, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i5 s := ⟨_, rfl⟩
    have hst5 := step_test_self .rcx 3 s hlive
    dsimp only [i5] at hs1_raw
    rw [← hs1_raw] at hst5
    obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_zf, hs1_regs⟩ := hst5
    have hs1_rip : s1.rip = e.base + 0x19#64 := by
      rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem := by
      rw [hs1_mem]; exact hload
    have hrcx0 : s.regs.get .rcx = 0#64 := hrcx
    have hzf1 : s1.flags.zf = true := by rw [hs1_zf, hrcx0]; decide
    -- i6: je +0x14 -> 0x2f (47)
    have hf25 : e.fetch s1 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s1 25 i6 hs1_load hs1_rip rfl (by simp [i6, hsz])
    have hcan47 : canonical (s1.rip + 2#64 + 0x14#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 47 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i6 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 0x2f#64 } := by
      rw [hs2_raw]; dsimp only [i6]
      rw [step_jcc .e 0x14#64 (by simp [Live, hs1_live]) (fun _ => hcan47), cc_e_of_zf, hzf1]
      have h47 : s1.rip + BitVec.ofNat 64 2 + 0x14#64 = e.base + 0x2f#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h47]
    have hs2_eq_sf : (loopInstrs m a acc idx 0).foldl (fun st i => X86.step i st) s = s2 := by
      simp [loopInstrs, i5, ← hs1_raw, ← hs2_raw]
    have hr1 : Run e.fetch s1 [(s1.rip, i6)] s2 := hs2_raw ▸ .step hs1_live hf25 (.nil _)
    have hrun : Run e.fetch s [(s.rip, i5), (s1.rip, i6)] s2 := .step hlive hf22 (hs1_raw ▸ hr1)
    have hobs : observe s (loopInstrs m a acc idx 0) = [(s, i5), (s1, i6)] := by
      simp [loopInstrs, observe, i5, ← hs1_raw]
    have hacc : accessList (observe s (loopInstrs m a acc idx 0)) = [] := by
      rw [hobs]; simp [accessList, accessOf, dataAccesses, operandAccess, i5, i6]
    have hobs_rsp : ∀ z ∈ observe s (loopInstrs m a acc idx 0), z.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro z hz; rw [hobs] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hrsp
      · rw [hs1_regs]; exact hrsp
    refine ⟨?_, loopInstrs_no_call_ret m a 0 acc idx, ?_, ?_, ?_, ?_, ?_, ?_, hobs_rsp, ?_, ?_⟩
    · rw [hs2_eq_sf]; simpa [loopInstrs, observe, i5, ← hs1_raw] using hrun
    · rw [hs2_eq_sf, hs2]; exact hs1_live
    · rw [hs2_eq_sf, hs2, hs1_mem]; exact hsmem
    · rw [hs2_eq_sf, hs2, hs1_df]; exact hdf
    · rw [hs2_eq_sf, hs2, hs1_regs]; exact hrdx
    · rw [hs2_eq_sf, hs2, hs1_regs]; exact hrsp
    · intro g hg; rw [hs2_eq_sf, hs2, hs1_regs]; exact hcs g hg
    · rw [hacc]; rfl
    · simp only [loopOutcome]
      rw [hs2_eq_sf, hs2, hs1_regs]
      exact ⟨rfl, hrax⟩
  | succ rem ih =>
    have hsz : (forkPresetBytes a.preset a.fork).size = 59 := forkPresetBytes_size a.preset a.fork
    have hidx : idx < partCount m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have := GetPendingBalanceToWithdraw.u64At_lt m (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork)
      change partCount m a < 2 ^ 64 at this
      omega
    have hload : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s.mem := by rw [hsmem]; exact hload0
    -- i5: test %rcx, %rcx at 0x16 (22)
    have hf22 : e.fetch s = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s 22 i5 hload hrip rfl (by simp [i5, hsz])
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i5 s := ⟨_, rfl⟩
    have hst5 := step_test_self .rcx 3 s hlive
    dsimp only [i5] at hs1_raw
    rw [← hs1_raw] at hst5
    obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_zf, hs1_regs⟩ := hst5
    have hs1_rip : s1.rip = e.base + 0x19#64 := by
      rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem := by
      rw [hs1_mem]; exact hload
    have hzf1 : s1.flags.zf = false := by
      rw [hs1_zf, hrcx, decide_eq_false_iff_not]
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      change rem + 1 = 0 at ht
      omega
    -- i6: je +0x14 (not taken -> 0x1b = 27)
    have hf25 : e.fetch s1 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s1 25 i6 hs1_load hs1_rip rfl (by simp [i6, hsz])
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i6 s1 := ⟨_, rfl⟩
    have hs2 : s2 = { s1 with rip := e.base + 0x1b#64 } := by
      rw [hs2_raw]; dsimp only [i6]
      rw [step_jcc .e 0x14#64 (by simp [Live, hs1_live]) (fun hc => by
        have : Cc.eval .e s1.flags = false := by rw [cc_e_of_zf, hzf1]
        rw [this] at hc; cases hc)]
      have hcc : Cc.eval .e s1.flags = false := by rw [cc_e_of_zf, hzf1]
      have h27 : s1.rip + BitVec.ofNat 64 2 = e.base + 0x1b#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp only [hcc, Bool.false_eq_true, ite_false, h27]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = e.base + 0x1b#64 := by rw [hs2]
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, hs1_mem, hsmem]
    have hs2_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem := by
      rw [hs2_mem]; exact hload0
    have hs2_regs : ∀ g, s2.regs.get g = s.regs.get g := fun g => by rw [hs2]; exact hs1_regs g
    -- i7: cmp (%r8), %rsi at 0x1b (27)
    have hf27 : e.fetch s2 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s2 27 i7 hs2_load hs2_rip rfl (by simp [i7, hsz])
    have hEa7 : Ea.addr { base := some .r8 } s2 (s2.rip + BitVec.ofNat 64 3) =
        addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_regs, hr8, withdrawalValidatorIndexOffset, Nat.add_zero, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    have hRead7 : s2.mem.readSize .q (addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset)) =
        BitVec.ofNat 64 (entryValidatorIndex m a idx) := by
      rw [hs2_mem]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
        (fits_withdrawal_field m a hpart hidx (by decide))
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with
        flags := Flags.sub .q (BitVec.ofNat 64 (validatorIndexVal m a))
          (BitVec.ofNat 64 (entryValidatorIndex m a idx)) s2.flags,
        rip := e.base + 0x1e#64 } := by
      rw [hs3_raw]; dsimp only [i7]
      rw [step_cmp_reg_mem_q .rsi { base := some .r8 } 3 s2 hs2_live rfl,
        getReg_q, hs2_regs, hrsi, hEa7, hRead7]
      have h30 : s2.rip + BitVec.ofNat 64 3 = e.base + 0x1e#64 := by
        rw [hs2_rip, BitVec.add_assoc]; congr 1
      rw [h30]
    have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
    have hs3_rip : s3.rip = e.base + 0x1e#64 := by rw [hs3]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, hs2_mem]
    have hs3_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by
      rw [hs3_mem]; exact hload0
    have hs3_regs : ∀ g, s3.regs.get g = s.regs.get g := fun g => by rw [hs3]; exact hs2_regs g
    have hs3_df : s3.flags.df = false := by rw [hs3, hs2]; exact hs1_df.trans hdf
    have hzf3 : s3.flags.zf = decide (entryValidatorIndex m a idx = validatorIndexVal m a) := by
      rw [hs3, zf_sub_q]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hv_lt : validatorIndexVal m a < 2 ^ 64 := GetPendingBalanceToWithdraw.u64At_lt m _
      have he_lt : entryValidatorIndex m a idx < 2 ^ 64 := GetPendingBalanceToWithdraw.u64At_lt m _
      constructor
      · intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt,
          Nat.mod_eq_of_lt he_lt] at ht
        exact ht.symm
      · intro h; rw [h]
    -- i8: jne +0x06 at 0x1e (30)
    have hf30 : e.fetch s3 = some i8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s3 30 i8 hs3_load hs3_rip rfl (by simp [i8, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i8 s3 := ⟨_, rfl⟩
    by_cases hmatch : entryValidatorIndex m a idx = validatorIndexVal m a
    · -- Match branch: jne NOT taken -> 0x20 (32)
      have hzf3_t : s3.flags.zf = true := by rw [hzf3, decide_eq_true hmatch]
      have hs4 : s4 = { s3 with rip := e.base + 0x20#64 } := by
        rw [hs4_raw]; dsimp only [i8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun hc => by
          have : Cc.eval .ne s3.flags = false := by rw [cc_ne_of_zf, hzf3_t]; rfl
          rw [this] at hc; cases hc)]
        have hcc : Cc.eval .ne s3.flags = false := by rw [cc_ne_of_zf, hzf3_t]; rfl
        have h32 : s3.rip + BitVec.ofNat 64 2 = e.base + 0x20#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp only [hcc, Bool.false_eq_true, ite_false, h32]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 0x20#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
      have hs4_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
        rw [hs4_mem]; exact hload0
      have hs4_regs : ∀ g, s4.regs.get g = s.regs.get g := fun g => by rw [hs4]; exact hs3_regs g
      -- i9: add 0x8(%r8), %rax at 0x20 (32)
      have hf32 : e.fetch s4 = some i9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
          e.base s4 32 i9 hs4_load hs4_rip rfl (by simp [i9, hsz])
      have hEa9 : Ea.addr { base := some .r8, disp := 8#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
          addr (withdrawalAddr m a idx + withdrawalAmountOffset) := by
        simp only [Ea.addr, Ea.offset, hs4_regs, hr8, withdrawalAmountOffset]
        rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        exact addr_add_nat (withdrawalAddr m a idx) 8 (by
          have := fits_withdrawal_field m a hpart hidx (by decide : withdrawalAmountOffset + 8 ≤ withdrawalMemBytes)
          unfold Fits withdrawalAmountOffset at *; omega)
      have hRead9 : s4.mem.readSize .q (addr (withdrawalAddr m a idx + withdrawalAmountOffset)) =
          BitVec.ofNat 64 (entryAmount m a idx) := by
        rw [hs4_mem]
        exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm_all
          (fits_withdrawal_field m a hpart hidx (by decide))
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i9 s4 := ⟨_, rfl⟩
      have hs5 : s5 = { s4 with
          regs := s4.regs.set .rax (BitVec.ofNat 64 acc + BitVec.ofNat 64 (entryAmount m a idx)),
          flags := Flags.add .q (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (entryAmount m a idx)) s4.flags,
          rip := e.base + 0x24#64 } := by
        rw [hs5_raw]; dsimp only [i9]
        rw [step_add_reg_mem_q .rax { base := some .r8, disp := 8#64 } 4 s4 hs4_live rfl,
          hs4_regs, hrax, hEa9, hRead9]
        have h36 : s4.rip + BitVec.ofNat 64 4 = e.base + 0x24#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        rw [h36]
      have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
      have hs5_rip : s5.rip = e.base + 0x24#64 := by rw [hs5]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, hs4_mem]
      have hs5_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s5.mem := by
        rw [hs5_mem]; exact hload0
      have hs5_df : s5.flags.df = false := by rw [hs5, hs4]; exact hs3_df
      have hcf5 : s5.flags.cf = decide (2 ^ 64 ≤ acc + entryAmount m a idx) := by
        rw [hs5, cf_add_q]
        have hamt_lt : entryAmount m a idx < 2 ^ 64 := GetPendingBalanceToWithdraw.u64At_lt m _
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      -- i10: jb +0x0f at 0x24 (36)
      have hf36 : e.fetch s5 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
          e.base s5 36 i10 hs5_load hs5_rip rfl (by simp [i10, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i10 s5 := ⟨_, rfl⟩
      by_cases hstep : acc + entryAmount m a idx < 2 ^ 64
      · -- No overflow: jb NOT taken -> 0x26 (38), continue loop
        have hcf5_f : s5.flags.cf = false := by rw [hcf5, decide_eq_false (by omega)]
        have hs6 : s6 = { s5 with rip := e.base + 0x26#64 } := by
          rw [hs6_raw]; dsimp only [i10]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs5_live]) (fun hc => by
            have : Cc.eval .b s5.flags = false := by rw [cc_b_of_cf, hcf5_f]
            rw [this] at hc; cases hc)]
          have hcc : Cc.eval .b s5.flags = false := by rw [cc_b_of_cf, hcf5_f]
          have h38 : s5.rip + BitVec.ofNat 64 2 = e.base + 0x26#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp only [hcc, Bool.false_eq_true, ite_false, h38]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = e.base + 0x26#64 := by rw [hs6]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, hs5_mem]
        have hs6_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s6.mem := by
          rw [hs6_mem]; exact hload0
        -- i11: add $0x18, %r8 at 0x26 (38)
        have hf38 : e.fetch s6 = some i11 := by
          rw [hfetch]
          exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
            e.base s6 38 i11 hs6_load hs6_rip rfl (by simp [i11, hsz])
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i11 s6 := ⟨_, rfl⟩
        have hs7 : s7 = { s6 with
            regs := s6.regs.set .r8 (s6.regs.get .r8 + BitVec.ofNat 64 withdrawalMemBytes),
            flags := Flags.add .q (s6.regs.get .r8) (BitVec.ofNat 64 withdrawalMemBytes) s6.flags,
            rip := e.base + 0x2a#64 } := by
          rw [hs7_raw]; dsimp only [i11]
          rw [step_add_reg_op .q .r8 false (.imm (BitVec.ofNat 64 withdrawalMemBytes))
            (s := s6) (len := 4) (by simp [Live, hs6_live]) (by simp [Operand.locked])]
          simp only [Bool.false_eq_true, ↓reduceIte, Cpu.readOperand, getReg_q,
            Flags.addResult, trunc_q, Value.writeView]
          have h42 : s6.rip + BitVec.ofNat 64 4 = e.base + 0x2a#64 := by
            rw [hs6_rip, BitVec.add_assoc]; congr 1
          rw [h42]
        have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
        have hs7_rip : s7.rip = e.base + 0x2a#64 := by rw [hs7]
        have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, hs6_mem]
        have hs7_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s7.mem := by
          rw [hs7_mem]; exact hload0
        -- i12: dec %rcx at 0x2a (42)
        have hf42 : e.fetch s7 = some i12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
            e.base s7 42 i12 hs7_load hs7_rip rfl (by simp [i12, hsz])
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i12 s7 := ⟨_, rfl⟩
        have hsd12 := step_dec_q .rcx 3 s7 hs7_live
        dsimp only [i12] at hs8_raw
        rw [← hs8_raw] at hsd12
        obtain ⟨hs8_live, hs8_mem', hs8_rip', hs8_df', hs8_rcx, hs8_regs⟩ := hsd12
        have hs8_rip : s8.rip = e.base + 0x2d#64 := by
          rw [hs8_rip', hs7_rip, BitVec.add_assoc]; congr 1
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem', hs7_mem]
        have hs8_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s8.mem := by
          rw [hs8_mem]; exact hload0
        -- i13: jmp rel -> 0x16 (22) at 0x2d (45)
        have hf45 : e.fetch s8 = some i13 := by
          rw [hfetch]
          exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
            e.base s8 45 i13 hs8_load hs8_rip rfl (by simp [i13, hsz])
        have hcan22 : canonical (s8.rip + 2#64 + 0xffffffffffffffe7#64) = true := by
          have h22 : s8.rip + 2#64 + 0xffffffffffffffe7#64 = e.base + 0x16#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h22]
          exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i13 s8 := ⟨_, rfl⟩
        have hs9 : s9 = { s8 with rip := e.base + 0x16#64 } := by
          rw [hs9_raw]; dsimp only [i13]
          rw [step_jmp_rel 0xffffffffffffffe7#64 (by simp [Live, hs8_live]) hcan22]
          have h22 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe7#64 = e.base + 0x16#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h22]
        have hs9_live : s9.ms = none := by rw [hs9]; exact hs8_live
        have hs9_rip : s9.rip = e.base + 0x16#64 := by rw [hs9]
        have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9]; exact hs8_mem
        have hs9_df : s9.flags.df = false := by
          rw [hs9, hs8_df', hs7, hs6]; exact hs5_df
        have hs9_rsi : s9.regs.get .rsi = BitVec.ofNat 64 (validatorIndexVal m a) := by
          rw [hs9, hs8_regs .rsi (by decide), hs7, regs_set_ne _ .r8 .rsi (by decide),
            hs6, hs5, regs_set_ne _ .rax .rsi (by decide), hs4_regs, hrsi]
        have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 rem := by
          rw [hs9, hs8_rcx, hs7, regs_set_ne _ .r8 .rcx (by decide),
            hs6, hs5, regs_set_ne _ .rax .rcx (by decide), hs4_regs, hrcx]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
            Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
          rw [show 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem from by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hs9_r8 : s9.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
          rw [hs9, hs8_regs .r8 (by decide), hs7, regs_set_same,
            hs6, hs5, regs_set_ne _ .rax .r8 (by decide), hs4_regs, hr8]
          change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = addr (withdrawalAddr m a (idx + 1))
          dsimp only [addr]
          rw [← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by unfold withdrawalAddr withdrawalMemBytes; omega)
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (acc + entryAmount m a idx) := by
          rw [hs9, hs8_regs .rax (by decide), hs7, regs_set_ne _ .r8 .rax (by decide),
            hs6, hs5, regs_set_same, ← BitVec.ofNat_add]
        have hs9_rdx : s9.regs.get .rdx = addr a.out := by
          rw [hs9, hs8_regs .rdx (by decide), hs7, regs_set_ne _ .r8 .rdx (by decide),
            hs6, hs5, regs_set_ne _ .rax .rdx (by decide), hs4_regs, hrdx]
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9, hs8_regs .rsp (by decide), hs7, regs_set_ne _ .r8 .rsp (by decide),
            hs6, hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs, hrsp]
        have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_r8 : g ≠ .r8 := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs9, hs8_regs g hne_rcx, hs7, regs_set_ne _ .r8 g hne_r8.symm,
            hs6, hs5, regs_set_ne _ .rax g hne_rax.symm, hs4_regs]
          exact hcs g hg
        obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs,
          hobs_rest_rsp, hacc_rest, hout_rest⟩ :=
          ih (idx + 1) (acc + entryAmount m a idx) (by omega) hstep s9
            hs9_live hs9_rip hs9_mem hs9_df hs9_rsi hs9_rcx hs9_r8 hs9_rax hs9_rdx hs9_rsp hs9_cs
        let pre : List Instr := [i5, i6, i7, i8, i9, i10, i11, i12, i13]
        have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s9 := by
          simp [pre, i5, i12, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
        have hloop_eq : loopInstrs m a acc idx (rem + 1) =
            pre ++ loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem := by
          simp [loopInstrs, hmatch, hstep, pre]
        have hr_step8 : Run e.fetch s8 ((s8.rip, i13) :: (observe s9 (loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem)).map fun x => (x.1.rip, x.2))
            ((loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem).foldl (fun st i => X86.step i st) s9) := by
          refine .step hs8_live hf45 ?_
          rw [← hs9_raw]; exact hrun_rest
        have hr_pre : Run e.fetch s
            ([(s.rip, i5), (s1.rip, i6), (s2.rip, i7), (s3.rip, i8), (s4.rip, i9),
              (s5.rip, i10), (s6.rip, i11), (s7.rip, i12), (s8.rip, i13)] ++
              (observe s9 (loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem)).map fun x => (x.1.rip, x.2))
            ((pre ++ loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem).foldl (fun st i => X86.step i st) s) := by
          rw [List.foldl_append, hpre_fold]
          refine .step hlive hf22 ?_
          rw [show X86.step i5 s = s1 by dsimp only [i5]; exact hs1_raw.symm]
          refine .step hs1_live hf25 ?_
          rw [← hs2_raw]; refine .step hs2_live hf27 ?_
          rw [← hs3_raw]; refine .step hs3_live hf30 ?_
          rw [← hs4_raw]; refine .step hs4_live hf32 ?_
          rw [← hs5_raw]; refine .step hs5_live hf36 ?_
          rw [← hs6_raw]; refine .step hs6_live hf38 ?_
          rw [← hs7_raw]; refine .step hs7_live hf42 ?_
          rw [show X86.step i12 s7 = s8 by dsimp only [i12]; exact hs8_raw.symm]
          exact hr_step8
        have hobs_pre : observe s pre =
            [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i9), (s5, i10), (s6, i11), (s7, i12), (s8, i13)] := by
          simp [pre, observe, i5, i12, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw]
        have hacc_pre : accessList (observe s pre) =
            [⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩,
             ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩] := by
          rw [hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i5, i6, i7, i8, i9, i10, i11, i12, i13,
            hEa7, hEa9, List.nil_append]
          rfl
        have hobs_full : observe s (loopInstrs m a acc idx (rem + 1)) =
            observe s pre ++ observe s9 (loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem) := by
          rw [hloop_eq, observe_append, hpre_fold]
        refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hloop_eq, observe_append, hpre_fold, List.map_append, hobs_pre]; exact hr_pre
        · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_live
        · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_mem
        · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_df
        · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_rdx
        · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_rsp
        · intro g hg; rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_cs g hg
        · intro z hz
          rw [hobs_full, List.mem_append] at hz
          rcases hz with hz | hz
          · rw [hobs_pre] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_regs]; exact hrsp
            · rw [hs2_regs]; exact hrsp
            · rw [hs3_regs]; exact hrsp
            · rw [hs4_regs]; exact hrsp
            · rw [hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs]; exact hrsp
            · rw [hs6, hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs]; exact hrsp
            · rw [hs7, regs_set_ne _ .r8 .rsp (by decide), hs6, hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs]; exact hrsp
            · rw [hs8_regs .rsp (by decide), hs7, regs_set_ne _ .r8 .rsp (by decide), hs6, hs5,
                regs_set_ne _ .rax .rsp (by decide), hs4_regs]; exact hrsp
          · exact hobs_rest_rsp z hz
        · rw [hobs_full]
          have hacc_split : accessList (observe s pre ++ observe s9 (loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem)) =
              accessList (observe s pre) ++ accessList (observe s9 (loopInstrs m a (acc + entryAmount m a idx) (idx + 1) rem)) := by
            simp [accessList, List.flatMap_append]
          rw [hacc_split, hacc_pre, hacc_rest]
          simp [loopAccesses, hmatch, hstep]
        · rw [hloop_eq, List.foldl_append, hpre_fold]
          simpa [loopOutcome, hmatch, hstep] using hout_rest
      · -- Overflow: jb TAKEN -> 0x35 (53)
        have hcf5_t : s5.flags.cf = true := by rw [hcf5, decide_eq_true (by omega)]
        have hcan53 : canonical (s5.rip + 2#64 + 0x0f#64) = true := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact bytesLoaded_canonical_at hload0 53 (by rw [hsz]; decide)
        have hs6 : s6 = { s5 with rip := e.base + 0x35#64 } := by
          rw [hs6_raw]; dsimp only [i10]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs5_live]) (fun _ => hcan53), cc_b_of_cf, hcf5_t]
          have h53 : s5.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + 0x35#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [ite_true, h53]
        have hloop_eq : loopInstrs m a acc idx (rem + 1) = [i5, i6, i7, i8, i9, i10] := by
          simp [loopInstrs, hmatch, hstep]
        have hs6_eq_sf : (loopInstrs m a acc idx (rem + 1)).foldl (fun st i => X86.step i st) s = s6 := by
          rw [hloop_eq]; simp [i5, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hobs : observe s (loopInstrs m a acc idx (rem + 1)) =
            [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i9), (s5, i10)] := by
          rw [hloop_eq]; simp [observe, i5, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        have hrun : Run e.fetch s
            [(s.rip, i5), (s1.rip, i6), (s2.rip, i7), (s3.rip, i8), (s4.rip, i9), (s5.rip, i10)] s6 :=
          .step hlive hf22 (hs1_raw ▸ .step hs1_live hf25 (hs2_raw ▸ .step hs2_live hf27
            (hs3_raw ▸ .step hs3_live hf30 (hs4_raw ▸ .step hs4_live hf32
            (hs5_raw ▸ .step hs5_live hf36 (hs6_raw ▸ .nil s6))))))
        have hacc : accessList (observe s (loopInstrs m a acc idx (rem + 1))) =
            loopAccesses m a acc idx (rem + 1) := by
          rw [hobs]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i5, i6, i7, i8, i9, i10,
            hEa7, hEa9, List.nil_append, loopAccesses, hmatch, hstep, ite_false]
          rfl
        refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hacc, ?_⟩
        · rw [hs6_eq_sf, hobs]; exact hrun
        · rw [hs6_eq_sf, hs6]; exact hs5_live
        · rw [hs6_eq_sf, hs6, hs5_mem]
        · rw [hs6_eq_sf, hs6, hs5_df]
        · rw [hs6_eq_sf, hs6, hs5, regs_set_ne _ .rax .rdx (by decide), hs4_regs, hrdx]
        · rw [hs6_eq_sf, hs6, hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs, hrsp]
        · intro g hg
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs6_eq_sf, hs6, hs5, regs_set_ne _ .rax g hne_rax.symm, hs4_regs]
          exact hcs g hg
        · intro z hz; rw [hobs] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_regs]; exact hrsp
          · rw [hs4_regs]; exact hrsp
          · rw [hs5, regs_set_ne _ .rax .rsp (by decide), hs4_regs]; exact hrsp
        · simp only [loopOutcome, hmatch, hstep, ↓reduceIte]
          rw [hs6_eq_sf, hs6]
    · -- Mismatch: jne TAKEN -> 0x26 (38), continue loop
      have hzf3_f : s3.flags.zf = false := by rw [hzf3, decide_eq_false hmatch]
      have hcan38 : canonical (s3.rip + 2#64 + 0x06#64) = true := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 38 (by rw [hsz]; decide)
      have hs4 : s4 = { s3 with rip := e.base + 0x26#64 } := by
        rw [hs4_raw]; dsimp only [i8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun _ => hcan38), cc_ne_of_zf, hzf3_f]
        have h38 : s3.rip + BitVec.ofNat 64 2 + 0x06#64 = e.base + 0x26#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [Bool.not_false, ite_true, h38]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = e.base + 0x26#64 := by rw [hs4]
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, hs3_mem]
      have hs4_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
        rw [hs4_mem]; exact hload0
      have hs4_regs : ∀ g, s4.regs.get g = s.regs.get g := fun g => by rw [hs4]; exact hs3_regs g
      -- i11: add $0x18, %r8 at 0x26 (38)
      have hf38 : e.fetch s4 = some i11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
          e.base s4 38 i11 hs4_load hs4_rip rfl (by simp [i11, hsz])
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
      have hs5 : s5 = { s4 with
          regs := s4.regs.set .r8 (s4.regs.get .r8 + BitVec.ofNat 64 withdrawalMemBytes),
          flags := Flags.add .q (s4.regs.get .r8) (BitVec.ofNat 64 withdrawalMemBytes) s4.flags,
          rip := e.base + 0x2a#64 } := by
        rw [hs5_raw]; dsimp only [i11]
        rw [step_add_reg_op .q .r8 false (.imm (BitVec.ofNat 64 withdrawalMemBytes))
          (s := s4) (len := 4) (by simp [Live, hs4_live]) (by simp [Operand.locked])]
        simp only [Bool.false_eq_true, ↓reduceIte, Cpu.readOperand, getReg_q,
          Flags.addResult, trunc_q, Value.writeView]
        have h42 : s4.rip + BitVec.ofNat 64 4 = e.base + 0x2a#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        rw [h42]
      have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
      have hs5_rip : s5.rip = e.base + 0x2a#64 := by rw [hs5]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, hs4_mem]
      have hs5_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s5.mem := by
        rw [hs5_mem]; exact hload0
      -- i12: dec %rcx at 0x2a (42)
      have hf42 : e.fetch s5 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
          e.base s5 42 i12 hs5_load hs5_rip rfl (by simp [i12, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i12 s5 := ⟨_, rfl⟩
      have hsd12 := step_dec_q .rcx 3 s5 hs5_live
      dsimp only [i12] at hs6_raw
      rw [← hs6_raw] at hsd12
      obtain ⟨hs6_live, hs6_mem', hs6_rip', hs6_df', hs6_rcx, hs6_regs⟩ := hsd12
      have hs6_rip : s6.rip = e.base + 0x2d#64 := by
        rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem', hs5_mem]
      have hs6_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s6.mem := by
        rw [hs6_mem]; exact hload0
      -- i13: jmp rel -> 0x16 (22) at 0x2d (45)
      have hf45 : e.fetch s6 = some i13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
          e.base s6 45 i13 hs6_load hs6_rip rfl (by simp [i13, hsz])
      have hcan22 : canonical (s6.rip + 2#64 + 0xffffffffffffffe7#64) = true := by
        have h22 : s6.rip + 2#64 + 0xffffffffffffffe7#64 = e.base + 0x16#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h22]
        exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i13 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with rip := e.base + 0x16#64 } := by
        rw [hs7_raw]; dsimp only [i13]
        rw [step_jmp_rel 0xffffffffffffffe7#64 (by simp [Live, hs6_live]) hcan22]
        have h22 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe7#64 = e.base + 0x16#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h22]
      have hs7_live : s7.ms = none := by rw [hs7]; exact hs6_live
      have hs7_rip : s7.rip = e.base + 0x16#64 := by rw [hs7]
      have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7]; exact hs6_mem
      have hs7_df : s7.flags.df = false := by
        rw [hs7, hs6_df', hs5, hs4]
        exact hs3_df
      have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (validatorIndexVal m a) := by
        rw [hs7, hs6_regs .rsi (by decide), hs5, regs_set_ne _ .r8 .rsi (by decide), hs4_regs, hrsi]
      have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 rem := by
        rw [hs7, hs6_rcx, hs5, regs_set_ne _ .r8 .rcx (by decide), hs4_regs, hrcx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
        rw [show 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem from by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hs7_r8 : s7.regs.get .r8 = addr (withdrawalAddr m a (idx + 1)) := by
        rw [hs7, hs6_regs .r8 (by decide), hs5, regs_set_same, hs4_regs, hr8]
        change addr (withdrawalAddr m a idx) + BitVec.ofNat 64 withdrawalMemBytes = addr (withdrawalAddr m a (idx + 1))
        dsimp only [addr]
        rw [← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by unfold withdrawalAddr withdrawalMemBytes; omega)
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs7, hs6_regs .rax (by decide), hs5, regs_set_ne _ .r8 .rax (by decide), hs4_regs, hrax]
      have hs7_rdx : s7.regs.get .rdx = addr a.out := by
        rw [hs7, hs6_regs .rdx (by decide), hs5, regs_set_ne _ .r8 .rdx (by decide), hs4_regs, hrdx]
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7, hs6_regs .rsp (by decide), hs5, regs_set_ne _ .r8 .rsp (by decide), hs4_regs, hrsp]
      have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hne_rcx : g ≠ .rcx := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_r8 : g ≠ .r8 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs7, hs6_regs g hne_rcx, hs5, regs_set_ne _ .r8 g hne_r8.symm, hs4_regs]
        exact hcs g hg
      obtain ⟨hrun_rest, _, hsf_live, hsf_mem, hsf_df, hsf_rdx, hsf_rsp, hsf_cs,
        hobs_rest_rsp, hacc_rest, hout_rest⟩ :=
          ih (idx + 1) acc (by omega) hacc_lt s7
            hs7_live hs7_rip hs7_mem hs7_df hs7_rsi hs7_rcx hs7_r8 hs7_rax hs7_rdx hs7_rsp hs7_cs
      let pre : List Instr := [i5, i6, i7, i8, i11, i12, i13]
      have hpre_fold : pre.foldl (fun st i => X86.step i st) s = s7 := by
        simp [pre, i5, i12, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hloop_eq : loopInstrs m a acc idx (rem + 1) =
          pre ++ loopInstrs m a acc (idx + 1) rem := by
        simp [loopInstrs, hmatch, pre]
      have hr_step6 : Run e.fetch s6 ((s6.rip, i13) :: (observe s7 (loopInstrs m a acc (idx + 1) rem)).map fun x => (x.1.rip, x.2))
          ((loopInstrs m a acc (idx + 1) rem).foldl (fun st i => X86.step i st) s7) := by
        refine .step hs6_live hf45 ?_
        rw [← hs7_raw]; exact hrun_rest
      have hr_pre : Run e.fetch s
          ([(s.rip, i5), (s1.rip, i6), (s2.rip, i7), (s3.rip, i8),
            (s4.rip, i11), (s5.rip, i12), (s6.rip, i13)] ++
            (observe s7 (loopInstrs m a acc (idx + 1) rem)).map fun x => (x.1.rip, x.2))
          ((pre ++ loopInstrs m a acc (idx + 1) rem).foldl (fun st i => X86.step i st) s) := by
        rw [List.foldl_append, hpre_fold]
        refine .step hlive hf22 ?_
        rw [show X86.step i5 s = s1 by dsimp only [i5]; exact hs1_raw.symm]
        refine .step hs1_live hf25 ?_
        rw [← hs2_raw]; refine .step hs2_live hf27 ?_
        rw [← hs3_raw]; refine .step hs3_live hf30 ?_
        rw [← hs4_raw]; refine .step hs4_live hf38 ?_
        rw [← hs5_raw]; refine .step hs5_live hf42 ?_
        rw [show X86.step i12 s5 = s6 by dsimp only [i12]; exact hs6_raw.symm]
        exact hr_step6
      have hobs_pre : observe s pre =
          [(s, i5), (s1, i6), (s2, i7), (s3, i8), (s4, i11), (s5, i12), (s6, i13)] := by
        simp [pre, observe, i5, i12, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      have hacc_pre : accessList (observe s pre) =
          [⟨false, addr (withdrawalAddr m a idx + withdrawalValidatorIndexOffset), 8⟩] := by
        rw [hobs_pre]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
          dataAccesses, operandAccess, i5, i6, i7, i8, i11, i12, i13, hEa7]
        rfl
      have hobs_full : observe s (loopInstrs m a acc idx (rem + 1)) =
          observe s pre ++ observe s7 (loopInstrs m a acc (idx + 1) rem) := by
          rw [hloop_eq, observe_append, hpre_fold]
      refine ⟨?_, loopInstrs_no_call_ret m a (rem + 1) acc idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hloop_eq, observe_append, hpre_fold, List.map_append, hobs_pre]; exact hr_pre
      · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_live
      · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_mem
      · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_df
      · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_rdx
      · rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_rsp
      · intro g hg; rw [hloop_eq, List.foldl_append, hpre_fold]; exact hsf_cs g hg
      · intro z hz
        rw [hobs_full, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [hobs_pre] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_regs]; exact hrsp
          · rw [hs2_regs]; exact hrsp
          · rw [hs3_regs]; exact hrsp
          · rw [hs4_regs]; exact hrsp
          · rw [hs5, regs_set_ne _ .r8 .rsp (by decide), hs4_regs]; exact hrsp
          · rw [hs6_regs .rsp (by decide), hs5, regs_set_ne _ .r8 .rsp (by decide), hs4_regs]; exact hrsp
        · exact hobs_rest_rsp z hz
      · rw [hobs_full]
        have hacc_split : accessList (observe s pre ++ observe s7 (loopInstrs m a acc (idx + 1) rem)) =
            accessList (observe s pre) ++ accessList (observe s7 (loopInstrs m a acc (idx + 1) rem)) := by
          simp [accessList, List.flatMap_append]
        rw [hacc_split, hacc_pre, hacc_rest]
        simp [loopAccesses, hmatch]
      · rw [hloop_eq, List.foldl_append, hpre_fold]
        simpa [loopOutcome, hmatch] using hout_rest

/-! ### Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset a.fork) :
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
  obtain ⟨hfork, hsalign, hsfit, hpoff_align, hpoff_le, hpart_fit,
    hvalign, hvfit, hoalign, hofit, hap_st, hap_pt, hap_vi⟩ := hent
  rcases hvm with ⟨v, hv, hpv, hfk_v, htext, hfetch, hload0_v, hentry, _⟩
  have hvb : variantBytes v = forkPresetBytes a.preset a.fork := variantBytes_eq hv hpv hfk_v
  rw [hvb] at htext hfetch hload0_v
  have hsz : (forkPresetBytes a.preset a.fork).size = 59 := forkPresetBytes_size a.preset a.fork
  have hfetch_eq : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base := by
    rw [hfetch, hpv, hfk_v]; rfl
  let s0 := e.cpu
  have hlive0 : s0.ms = none := hadm.live
  have hrip0 : s0.rip = e.base := by rw [hadm.pc, hentry, BitVec.add_zero]
  have hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s0.mem := hload0_v ▸ hadm.loaded
  have hm_all : ∀ p, s0.mem.read p = m p := hadm.memory
  have harg0 : s0.regs.get .rdi = addr a.state :=
    hadm.argValues 0 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have harg1 : s0.regs.get .rsi = addr a.validatorIndex :=
    hadm.argValues 1 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  have harg2 : s0.regs.get .rdx = addr a.out :=
    hadm.argValues 2 (by simp [argsList, GetPendingBalanceToWithdraw.argsList])
  -- i0: mov (%rsi), %rsi at 0x00 (0)
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s0 0 i0 hload0 (by rw [hrip0]; simp) rfl (by simp [i0, hsz])
  have hEa0 : Ea.addr { base := some .rsi } s0 (s0.rip + BitVec.ofNat 64 3) = addr a.validatorIndex := by
    simp [Ea.addr, Ea.offset, harg1, show (0 : Val) = 0#64 from rfl]
  have hRead0 : s0.mem.readSize .q (addr a.validatorIndex) = BitVec.ofNat 64 (validatorIndexVal m a) :=
    readSize_q_eq_ofNat_u64At s0.mem m a.validatorIndex hm_all hvfit
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rsi (BitVec.ofNat 64 (validatorIndexVal m a)),
      rip := e.base + 3#64 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem .q .rsi { base := some .rsi } hlive0 rfl, hEa0, hRead0,
      show s0.rip + BitVec.ofNat 64 3 = e.base + 3#64 from by rw [hrip0]]
    simp [Value.writeView]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive0
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]
  have hs1_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem := by rw [hs1_mem]; exact hload0
  -- i1: mov cnt(%rdi), %rcx at 0x03 (3)
  have hf3 : e.fetch s1 = some (i1 a.preset a.fork) := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s1 3 (i1 a.preset a.fork) hs1_load hs1_rip rfl (by dsimp [i1]; rw [hsz]; decide)
  have hEa1 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (pendingPartialWithdrawalsCountOffset a.preset a.fork) }
      s1 (s1.rip + BitVec.ofNat 64 7) =
      addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork) := by
    simp only [Ea.addr, Ea.offset, hs1, regs_set_ne _ .rsi .rdi (by decide), harg0,
      show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (pendingPartialWithdrawalsCountOffset a.preset a.fork)
      (by have := fits_part_cnt a hsfit; unfold Fits at this; omega)
  have hRead1 : s1.mem.readSize .q (addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork)) =
      BitVec.ofNat 64 (partCount m a) := by
    rw [hs1_mem]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hm_all (fits_part_cnt a hsfit)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i1 a.preset a.fork) s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rcx (BitVec.ofNat 64 (partCount m a)),
      rip := e.base + 0x0a#64 } := by
    rw [hs2_raw]; dsimp only [i1]
    rw [step_mov_reg_mem .q .rcx _ hs1_live rfl, hEa1, hRead1,
      show s1.rip + BitVec.ofNat 64 7 = e.base + 0x0a#64 from by rw [hs1_rip, BitVec.add_assoc]; congr 1]
    simp [Value.writeView]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = e.base + 0x0a#64 := by rw [hs2]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2, hs1_mem]
  have hs2_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem := by rw [hs2_mem]; exact hload0
  -- i2: mov off(%rdi), %r8 at 0x0a (10)
  have hf10 : e.fetch s2 = some (i2 a.preset a.fork) := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s2 10 (i2 a.preset a.fork) hs2_load hs2_rip rfl (by dsimp [i2]; rw [hsz]; decide)
  have hEa2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (pendingPartialWithdrawalsOffset a.preset a.fork) }
      s2 (s2.rip + BitVec.ofNat 64 7) =
      addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork) := by
    simp only [Ea.addr, Ea.offset, hs2, regs_set_ne _ .rcx .rdi (by decide), hs1,
      regs_set_ne _ .rsi .rdi (by decide), harg0, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (pendingPartialWithdrawalsOffset a.preset a.fork)
      (by have := fits_part_off a hsfit; unfold Fits at this; omega)
  have hRead2 : s2.mem.readSize .q (addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork)) =
      BitVec.ofNat 64 (partOffset m a) := by
    rw [hs2_mem]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hm_all (fits_part_off a hsfit)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i2 a.preset a.fork) s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .r8 (BitVec.ofNat 64 (partOffset m a)),
      rip := e.base + 0x11#64 } := by
    rw [hs3_raw]; dsimp only [i2]
    rw [step_mov_reg_mem .q .r8 _ hs2_live rfl, hEa2, hRead2,
      show s2.rip + BitVec.ofNat 64 7 = e.base + 0x11#64 from by rw [hs2_rip, BitVec.add_assoc]; congr 1]
    simp [Value.writeView]
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 0x11#64 := by rw [hs3]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3, hs2_mem]
  have hs3_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by rw [hs3_mem]; exact hload0
  -- i3: add %rdi, %r8 at 0x11 (17)
  have hf17 : e.fetch s3 = some i3 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s3 17 i3 hs3_load hs3_rip rfl (by simp [i3, hsz])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .r8 (addr (withdrawalAddr m a 0)),
      flags := Flags.add .q (s3.getReg .q .r8) (s3.getReg .q .rdi) s3.flags,
      rip := e.base + 0x14#64 } := by
    rw [hs4_raw]; dsimp only [i3]
    rw [step_add_reg_reg .q .r8 .rdi (by simp [Live, hs3_live])]
    have h17_sum : Value.writeView .q (s3.regs.get .r8) (Flags.addResult .q (s3.getReg .q .r8) (s3.getReg .q .rdi)) =
        addr (withdrawalAddr m a 0) := by
      simp only [Value.writeView, Flags.addResult, getReg_q, trunc_q]
      rw [hs3, regs_set_same, regs_set_ne _ .r8 .rdi (by decide), hs2, regs_set_ne _ .rcx .rdi (by decide),
        hs1, regs_set_ne _ .rsi .rdi (by decide), harg0, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by unfold withdrawalAddr; omega)
    have h20 : s3.rip + BitVec.ofNat 64 3 = e.base + 0x14#64 := by
      rw [hs3_rip, BitVec.add_assoc]; congr 1
    rw [h17_sum, h20]
  have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
  have hs4_rip : s4.rip = e.base + 0x14#64 := by rw [hs4]
  have hs4_mem : s4.mem = s0.mem := by rw [hs4, hs3_mem]
  have hs4_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by rw [hs4_mem]; exact hload0
  -- i4: xor %eax, %eax at 0x14 (20)
  have hf20 : e.fetch s4 = some i4 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s4 20 i4 hs4_load hs4_rip rfl (by simp [i4, hsz])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hsz4 := step_xor_zero_d .rax 2 s4 hs4_live
  dsimp only [i4] at hs5_raw
  rw [← hs5_raw] at hsz4
  obtain ⟨hs5_live, hs5_mem', hs5_rip', hs5_df', hs5_rax, hs5_regs⟩ := hsz4
  have hs5_rip : s5.rip = e.base + 0x16#64 := by
    rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem', hs4_mem]
  have hs5_df : s5.flags.df = false := by
    rw [hs5_df', hs4, hs3, hs2, hs1]; exact hadm.direction
  have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (validatorIndexVal m a) := by
    rw [hs5_regs .rsi (by decide), hs4, regs_set_ne _ .r8 .rsi (by decide),
      hs3, regs_set_ne _ .r8 .rsi (by decide), hs2, regs_set_ne _ .rcx .rsi (by decide),
      hs1, regs_set_same]
  have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (partCount m a) := by
    rw [hs5_regs .rcx (by decide), hs4, regs_set_ne _ .r8 .rcx (by decide),
      hs3, regs_set_ne _ .r8 .rcx (by decide), hs2, regs_set_same]
  have hs5_r8 : s5.regs.get .r8 = addr (withdrawalAddr m a 0) := by
    rw [hs5_regs .r8 (by decide), hs4, regs_set_same]
  have hs5_rdx : s5.regs.get .rdx = addr a.out := by
    rw [hs5_regs .rdx (by decide), hs4, regs_set_ne _ .r8 .rdx (by decide),
      hs3, regs_set_ne _ .r8 .rdx (by decide), hs2, regs_set_ne _ .rcx .rdx (by decide),
      hs1, regs_set_ne _ .rsi .rdx (by decide), harg2]
  have hs5_rsp : s5.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs5_regs .rsp (by decide), hs4, regs_set_ne _ .r8 .rsp (by decide),
      hs3, regs_set_ne _ .r8 .rsp (by decide), hs2, regs_set_ne _ .rcx .rsp (by decide),
      hs1, regs_set_ne _ .rsi .rsp (by decide)]
  have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = s0.regs.get g := by
    intro g hg
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_r8 : g ≠ .r8 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rcx : g ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs5_regs g hne_rax, hs4, regs_set_ne _ .r8 g hne_r8.symm,
      hs3, regs_set_ne _ .r8 g hne_r8.symm, hs2, regs_set_ne _ .rcx g hne_rcx.symm,
      hs1, regs_set_ne _ .rsi g hne_rsi.symm]
  -- Run loop
  have hloop := eval_loop e m a hfetch_eq hload0 hm_all hpart_fit (partCount m a) 0 0
    (Nat.zero_add _) (by decide) s5 hs5_live hs5_rip hs5_mem hs5_df
    hs5_rsi hs5_rcx hs5_r8 hs5_rax hs5_rdx hs5_rsp hs5_cs
  obtain ⟨hrun_loop, hnc_loop, hsl_live, hsl_mem, hsl_df, hsl_rdx, hsl_rsp, hsl_cs,
    hobs_loop_rsp, hacc_loop, hout_loop⟩ := hloop
  let pro : List Instr := [i0, i1 a.preset a.fork, i2 a.preset a.fork, i3, i4]
  have hpro_fold : pro.foldl (fun st i => X86.step i st) s0 = s5 := by
    simp [pro, i4, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hpro_nc : ∀ x ∈ pro, isReturn x = false ∧ isCall x = false := by
    intro x hx
    simp only [pro, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hobs_pro : observe s0 pro =
      [(s0, i0), (s1, i1 a.preset a.fork), (s2, i2 a.preset a.fork), (s3, i3), (s4, i4)] := by
    simp [pro, observe, i4, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
  have hpre_run : Run e.fetch s0 ((observe s0 pro).map fun x => (x.1.rip, x.2)) s5 := by
    rw [hobs_pro]
    exact .step hlive0 hf0 (hs1_raw ▸ .step hs1_live hf3 (hs2_raw ▸ .step hs2_live hf10
      (hs3_raw ▸ .step hs3_live hf17 (hs4_raw ▸ .step hs4_live hf20 (by simpa [i4] using (hs5_raw ▸ .nil s5))))))
  have hacc_pro : accessList (observe s0 pro) =
      [⟨false, addr a.validatorIndex, 8⟩,
       ⟨false, addr (a.state + pendingPartialWithdrawalsCountOffset a.preset a.fork), 8⟩,
       ⟨false, addr (a.state + pendingPartialWithdrawalsOffset a.preset a.fork), 8⟩] := by
    rw [hobs_pro]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i0, i1, i2, i3, i4, hEa0, hEa1, hEa2]
    rfl
  obtain ⟨sl, hsl_eq⟩ : ∃ sl, sl = (loopInstrs m a 0 0 (partCount m a)).foldl (fun st i => X86.step i st) s5 := ⟨_, rfl⟩
  rw [← hsl_eq] at hrun_loop hsl_live hsl_mem hsl_df hsl_rdx hsl_rsp hsl_cs hout_loop
  have hsl_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sl.mem := by
    rw [hsl_mem]; exact hload0
  have hbound_ge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl 8
  have hloop_reads_safe : ∀ accd ∈ accessList (observe s0 pro) ++ accessList (observe s5 (loopInstrs m a 0 0 (partCount m a))),
      accd.write = false ∧
      ∀ p ∈ accd.addresses, spec.readable m a p := by
    intro accd hmem
    rw [List.mem_append, hacc_pro, hacc_loop] at hmem
    rcases hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (Or.inr (within_of_add hvfit hj))
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_part_cnt a hsfit
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact Or.inl (within_state_field_add a hsfit (count_offset_fits a.preset a.fork) j hj)
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hfit' := fits_part_off a hsfit
        rw [addr_add_nat _ j (by unfold Fits at hfit'; omega)]
        exact Or.inl (within_state_field_add a hsfit (part_offset_fits a.preset a.fork) j hj)
    · have hlr := loopAccesses_mem_readable m a hpart_fit (partCount m a) 0 0 (Nat.zero_add _) accd hmem
      refine ⟨hlr.1, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact hlr.2.2 j hj
  cases hres : loopOutcome m a 0 0 (partCount m a) with
  | some total =>
    rw [hres] at hout_loop
    obtain ⟨hsl_rip, hsl_rax⟩ := hout_loop
    have htotal_lt : total < 2 ^ 64 := by
      have hl := loopOutcome_eq_of_lt m a (partCount m a) 0 0 (by decide)
      rw [hres, Nat.zero_add] at hl
      by_cases hlt : suffixSum m a 0 (partCount m a) < 2 ^ 64
      · simp [hlt] at hl; rw [hl]; exact hlt
      · simp [hlt] at hl
    -- i14: mov %rax, (%rdx) at 0x2f (47)
    have hf47 : e.fetch sl = some i14 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base sl 47 i14 hsl_load hsl_rip rfl (by simp [i14, hsz])
    have hEa14 : Ea.addr { base := some .rdx } sl (sl.rip + BitVec.ofNat 64 3) = addr a.out := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hsl_rdx, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨sf1, hsf1_raw⟩ : ∃ sf1, sf1 = X86.step i14 sl := ⟨_, rfl⟩
    have hsf1 : sf1 = { sl with
        mem := sl.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total),
        rip := e.base + 0x32#64 } := by
      rw [hsf1_raw]; dsimp only [i14]
      rw [step_mov_mem_reg .q { base := some .rdx } .rax hsl_live rfl,
        hEa14, getReg_q, hsl_rax]
      have h50 : sl.rip + BitVec.ofNat 64 3 = e.base + 0x32#64 := by
        rw [hsl_rip, BitVec.add_assoc]; congr 1
      rw [h50]
    have hsf1_live : sf1.ms = none := by rw [hsf1]; exact hsl_live
    have hsf1_rip : sf1.rip = e.base + 0x32#64 := by rw [hsf1]
    have hsf1_mem : sf1.mem = s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total) := by
      rw [hsf1, hsl_mem]
    have hsf1_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sf1.mem := by
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      rw [hsf1_mem]
      have hnotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        apply hadm.dataApart (e.base + BitVec.ofNat 64 k.val) hw
        show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        have hk59 : k.val < 59 := by rw [← hsz]; exact k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), htext]
        exact k.isLt
      rw [writeSize_q_unchanged s0.mem a.out (BitVec.ofNat 64 total) hofit _ hnotW]
      exact (hload0.2 k).2
    -- i15: xor %eax, %eax at 0x32 (50)
    have hf50 : e.fetch sf1 = some i15 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base sf1 50 i15 hsf1_load hsf1_rip rfl (by simp [i15, hsz])
    obtain ⟨sf2, hsf2_raw⟩ : ∃ sf2, sf2 = X86.step i15 sf1 := ⟨_, rfl⟩
    have hsz15 := step_xor_zero_d .rax 2 sf1 hsf1_live
    dsimp only [i15] at hsf2_raw
    rw [← hsf2_raw] at hsz15
    obtain ⟨hsf2_live, hsf2_mem', hsf2_rip', hsf2_df', hsf2_rax, hsf2_regs⟩ := hsz15
    have hsf2_rip : sf2.rip = e.base + 0x34#64 := by
      rw [hsf2_rip', hsf1_rip, BitVec.add_assoc]; congr 1
    have hsf2_mem : sf2.mem = s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total) := by
      rw [hsf2_mem', hsf1_mem]
    have hsf2_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sf2.mem := by
      rw [hsf2_mem']; exact hsf1_load
    -- i16: ret at 0x34 (52)
    have hf52 : e.fetch sf2 = some i16 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base sf2 52 i16 hsf2_load hsf2_rip rfl (by simp [i16, hsz])
    have hsf2_rsp : sf2.regs.get .rsp = s0.regs.get .rsp := by
      rw [hsf2_regs .rsp (by decide), hsf1]; exact hsl_rsp
    have hret52 : sf2.mem.readSize .q (sf2.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
      rw [hsf2_mem, hsf2_rsp]
      exact readSize_q_writeSize_q_rsp s0.mem e m a a.out _ hofit hbound_ge hadm.stackFits
        hadm.stackApart (fun _ hw => hw)
    have hcanRet : canonical (sf2.mem.readSize .q (sf2.regs.get .rsp)) = true := by
      rw [hret52]; exact hadm.returnCanonical
    obtain ⟨sf, hsf_raw⟩ : ∃ sf, sf = X86.step i16 sf2 := ⟨_, rfl⟩
    have hsf : sf = { sf2 with
        regs := sf2.regs.set .rsp (sf2.regs.get .rsp + 8#64),
        rip := sf2.mem.readSize .q (sf2.regs.get .rsp) } := by
      rw [hsf_raw]; dsimp only [i16]
      exact step_ret_taken (len := 1) (by simp [Live, hsf2_live]) (by simpa [Cpu.readMem] using hcanRet)
    have hfull_eq : fullInstrs m a = pro ++ loopInstrs m a 0 0 (partCount m a) ++ [i14, i15, i16] := by
      simp [fullInstrs, tailInstrs, hres, pro]
    let preTrace := (observe s0 pro).map fun x => (x.1.rip, x.2)
    let loopTrace := (observe s5 (loopInstrs m a 0 0 (partCount m a))).map fun x => (x.1.rip, x.2)
    let tailTrace := (observe sl [i14, i15, i16]).map fun x => (x.1.rip, x.2)
    have htail_obs : observe sl [i14, i15, i16] = [(sl, i14), (sf1, i15), (sf2, i16)] := by
      simp only [observe, i15, ← hsf1_raw, ← hsf2_raw]
    have htail_run : Run e.fetch sl tailTrace sf := by
      dsimp only [tailTrace]; rw [htail_obs]
      refine .step hsl_live hf47 ?_
      rw [← hsf1_raw]; refine .step hsf1_live hf50 ?_
      rw [show X86.step i15 sf1 = sf2 by dsimp only [i15]; exact hsf2_raw.symm]
      refine .step hsf2_live hf52 ?_
      rw [← hsf_raw]; exact .nil sf
    have hrun_full : Run e.fetch s0 (preTrace ++ loopTrace ++ tailTrace) sf :=
      Run.append (Run.append hpre_run hrun_loop) htail_run
    have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
      simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
      rw [observe_map_snd, observe_map_snd, observe_map_snd, hfull_eq]
    have hobs_full : observe s0 (fullInstrs m a) =
        observe s0 pro ++ observe s5 (loopInstrs m a 0 0 (partCount m a)) ++ observe sl [i14, i15, i16] := by
      rw [hfull_eq, observe_append, observe_append, List.foldl_append, hpro_fold, ← hsl_eq]
    have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++ [(sl.rip, i14), (sf1.rip, i15)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | (rfl | rfl)
      · have h := hpro_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · have h := hnc_loop x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
      have htt : tailTrace = [(sl.rip, i14), (sf1.rip, i15)] ++ [(sf2.rip, i16)] := by
        simp [tailTrace, htail_obs]
      rw [htt, ← List.append_assoc]
      exact closes_append_ret hnc_pre rfl
    have hacc_tail : accessList (observe sl [i14, i15, i16]) =
        [⟨true, addr a.out, 8⟩, ⟨false, s0.regs.get .rsp, 8⟩] := by
      rw [htail_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, i14, i15, i16, hEa14, hsf2_rsp]
      rfl
    have hacc_full : accessList (observe s0 (fullInstrs m a)) = fullAccesses m a (s0.regs.get .rsp) := by
      rw [hobs_full]
      simp only [accessList, List.flatMap_append]
      change accessList (observe s0 pro) ++
          accessList (observe s5 (loopInstrs m a 0 0 (partCount m a))) ++
          accessList (observe sl [i14, i15, i16]) = fullAccesses m a (s0.regs.get .rsp)
      rw [hacc_pro, hacc_loop, hacc_tail]
      simp only [fullAccesses, tailAccesses, hres]
    have hproj_reads : (project e sf (preTrace ++ loopTrace ++ tailTrace)).reads =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_writes : (project e sf (preTrace ++ loopTrace ++ tailTrace)).writes =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_calls : (project e sf (preTrace ++ loopTrace ++ tailTrace)).calls = [] := by
      simp only [project, hmap_full]
      apply calls_eq_nil_of_no_call
      intro y hy
      have hy' := observe_mem_snd hy
      rw [hfull_eq, List.mem_append, List.mem_append] at hy'
      rcases hy' with (h | h) | h
      · exact (hpro_nc y.2 h).2
      · exact (hnc_loop y.2 h).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> rw [h] <;> rfl
    have hproj_steps : (project e sf (preTrace ++ loopTrace ++ tailTrace)).steps = (fullInstrs m a).length := by
      simp [project, ← hmap_full]
    have hsf_mem : ∀ p, sf.mem.read p = (s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total)).read p := by
      intro p; rw [hsf, hsf2_mem]
    have hst : (project e sf (preTrace ++ loopTrace ++ tailTrace)).status = Status.OK := by
      simp only [project, Status.OK, hsf]
      rw [regs_set_ne _ _ _ (by decide), hsf2_rax]; rfl
    have hguar_result : spec.result m a (project e sf (preTrace ++ loopTrace ++ tailTrace)).status
        (project e sf (preTrace ++ loopTrace ++ tailTrace)).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, htotal_lt, ?_⟩
      change u64At (fun p => sf.mem.read p) a.out = total
      have heq_mem : (fun p => sf.mem.read p) =
          (fun p => (s0.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 total)).read p) :=
        funext hsf_mem
      rw [heq_mem]
      change readLE (s0.mem.writeN (addr a.out) (BitVec.ofNat 64 total) 8).read a.out 8 = total
      rw [readLE_write8 s0.mem a.out (BitVec.ofNat 64 total) hofit,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotal_lt]
    have hguar_writes : ∀ p ∈ (project e sf (preTrace ++ loopTrace ++ tailTrace)).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hproj_writes] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
      simp only [fullAccesses, tailAccesses, hres] at hacc_in
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (h | h | h) | hlp
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · have hlr := loopAccesses_mem_readable m a hpart_fit (partCount m a) 0 0 (Nat.zero_add _) acc hlp
          rw [hlr.1] at hacc_w; simp at hacc_w
      · rcases htail with hw1 | hw2
        · left
          rw [hw1] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact within_of_add hofit hj
        · rw [hw2] at hacc_w; simp at hacc_w
    have hguar_reads : ∀ p ∈ (project e sf (preTrace ++ loopTrace ++ tailTrace)).reads,
        spec.readable m a p := by
      intro p hp
      rw [hproj_reads] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, hnot_st, _⟩
      simp only [fullAccesses, tailAccesses, hres] at hacc_in
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | htail
      · rcases hpro with (h | h | h) | hlp
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_loop]; exact Or.inr hlp)).2
          exact hp_acc
      · rcases htail with hw1 | hw2
        · rw [hw1] at hacc_w; simp at hacc_w
        · rw [hw2] at hp_acc
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
          rcases hp_acc with ⟨j, hj, rfl⟩
          exact absurd (stack_slot_of_add hbound_ge hadm.stackFits hj) hnot_st
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e sf (preTrace ++ loopTrace ++ tailTrace)).after p = m p := by
      intro p hnw _ _
      change sf.mem.read p = m p
      rw [hsf_mem, writeSize_q_unchanged s0.mem a.out _ hofit p hnw, hadm.memory p]
    have hguar_stack : (project e sf (preTrace ++ loopTrace ++ tailTrace)).stack ≤ spec.stackBound .x86_64 m a := by
      have hne : observe s0 (fullInstrs m a) ≠ [] := by
        rw [hobs_full]; simp [hobs_pro]
      have hconst : ∀ y ∈ observe s0 (fullInstrs m a), (s0.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
        intro y hy
        rw [hobs_full, List.mem_append, List.mem_append] at hy
        have hy_rsp : y.1.regs.get .rsp = s0.regs.get .rsp := by
          rcases hy with (hy | hy) | hy
          · rw [hobs_pro] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl
            · rfl
            · rw [hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs3, regs_set_ne _ _ _ (by decide), hs2, regs_set_ne _ _ _ (by decide),
                hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide),
                hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
          · exact hobs_loop_rsp y hy
          · rw [htail_obs] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact hsl_rsp
            · rw [hsf1]; exact hsl_rsp
            · exact hsf2_rsp
        rw [hy_rsp]
        have h8 : s0.regs.get .rsp + 8 - s0.regs.get .rsp = 8#64 := by bv_omega
        rw [h8]; decide
      have hsu := stackUse_eq_of_const e (observe s0 (fullInstrs m a)) 8 hconst hne
      simp only [project, hmap_full]; rw [show e.cpu = s0 from rfl, hsu]
      simp [spec, GetPendingBalanceToWithdraw.spec]
    have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e sf (preTrace ++ loopTrace ++ tailTrace)) :=
      { result := hguar_result
        writes := hguar_writes
        reads := fun p hp => Or.inl (hguar_reads p hp)
        unchanged := hguar_unchanged
        rollback := fun hnz _ => absurd hst hnz
        noFailedEffects := fun hnz => absurd hst hnz
        calls := by rw [hproj_calls]; simp
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := hguar_stack
        steps := by rw [hproj_steps]; exact fullInstrs_length_le m a }
    have hret : Returned e sf := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsf, hsf2_mem, hsf2_rsp]
        exact readSize_q_writeSize_q_rsp s0.mem e m a a.out _ hofit hbound_ge hadm.stackFits
          hadm.stackApart (fun _ hw => hw)
      · rw [hsf]; change (sf2.regs.set .rsp (sf2.regs.get .rsp + 8)).get .rsp = _; rw [regs_set_same, hsf2_rsp]
      · intro g hg
        have hne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hsf]; change (sf2.regs.set .rsp _).get g = _
        rw [regs_set_ne _ .rsp g hne_rsp.symm, hsf2_regs g hne_rax, hsf1]
        exact hsl_cs g hg
      · rw [hsf]; dsimp only [Cpu.setReg]; rw [hsf2_df', hsf1]; exact hsl_df
    exact ⟨sf, preTrace ++ loopTrace ++ tailTrace, hrun_full, hcloses, hguar, hret,
      hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩
  | none =>
    rw [hres] at hout_loop
    have hsl_rip : sl.rip = e.base + 0x35#64 := hout_loop
    -- i17: mov $4, %eax at 0x35 (53)
    have hf53 : e.fetch sl = some i17 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base sl 53 i17 hsl_load hsl_rip rfl (by simp [i17, hsz])
    obtain ⟨sf1, hsf1_raw⟩ : ∃ sf1, sf1 = X86.step i17 sl := ⟨_, rfl⟩
    have hsf1 : sf1 = { sl with
        regs := sl.regs.set .rax 4#64,
        rip := e.base + 0x3a#64 } := by
      rw [hsf1_raw]; dsimp only [i17]
      rw [step_mov_reg_imm .d .rax 4#64 (by simp [Live, hsl_live])]
      have h58 : sl.rip + BitVec.ofNat 64 5 = e.base + 0x3a#64 := by
        rw [hsl_rip, BitVec.add_assoc]; congr 1
      simp [Value.writeView, Value.trunc, Size.mask, h58]
    have hsf1_live : sf1.ms = none := by rw [hsf1]; exact hsl_live
    have hsf1_rip : sf1.rip = e.base + 0x3a#64 := by rw [hsf1]
    have hsf1_mem : sf1.mem = s0.mem := by rw [hsf1]; exact hsl_mem
    have hsf1_load : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sf1.mem := by
      rw [hsf1_mem]; exact hload0
    have hsf1_rsp : sf1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hsf1, regs_set_ne _ .rax .rsp (by decide)]; exact hsl_rsp
    -- i18: ret at 0x3a (58)
    have hf58 : e.fetch sf1 = some i18 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base sf1 58 i18 hsf1_load hsf1_rip rfl (by simp [i18, hsz])
    have hret58 : sf1.mem.readSize .q (sf1.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
      rw [hsf1_mem, hsf1_rsp]
    have hcanRet : canonical (sf1.mem.readSize .q (sf1.regs.get .rsp)) = true := by
      rw [hret58]; exact hadm.returnCanonical
    obtain ⟨sf, hsf_raw⟩ : ∃ sf, sf = X86.step i18 sf1 := ⟨_, rfl⟩
    have hsf : sf = { sf1 with
        regs := sf1.regs.set .rsp (sf1.regs.get .rsp + 8#64),
        rip := sf1.mem.readSize .q (sf1.regs.get .rsp) } := by
      rw [hsf_raw]; dsimp only [i18]
      exact step_ret_taken (len := 1) (by simp [Live, hsf1_live]) (by simpa [Cpu.readMem] using hcanRet)
    have hfull_eq : fullInstrs m a = pro ++ loopInstrs m a 0 0 (partCount m a) ++ [i17, i18] := by
      simp [fullInstrs, tailInstrs, hres, pro]
    let preTrace := (observe s0 pro).map fun x => (x.1.rip, x.2)
    let loopTrace := (observe s5 (loopInstrs m a 0 0 (partCount m a))).map fun x => (x.1.rip, x.2)
    let tailTrace := (observe sl [i17, i18]).map fun x => (x.1.rip, x.2)
    have htail_obs : observe sl [i17, i18] = [(sl, i17), (sf1, i18)] := by
      simp only [observe, ← hsf1_raw]
    have htail_run : Run e.fetch sl tailTrace sf := by
      dsimp only [tailTrace]; rw [htail_obs]
      refine .step hsl_live hf53 ?_
      rw [← hsf1_raw]; refine .step hsf1_live hf58 ?_
      rw [← hsf_raw]; exact .nil sf
    have hrun_full : Run e.fetch s0 (preTrace ++ loopTrace ++ tailTrace) sf :=
      Run.append (Run.append hpre_run hrun_loop) htail_run
    have hmap_full : (preTrace ++ loopTrace ++ tailTrace).map Prod.snd = fullInstrs m a := by
      simp only [preTrace, loopTrace, tailTrace, List.map_append, List.map_map, Function.comp_def]
      rw [observe_map_snd, observe_map_snd, observe_map_snd, hfull_eq]
    have hobs_full : observe s0 (fullInstrs m a) =
        observe s0 pro ++ observe s5 (loopInstrs m a 0 0 (partCount m a)) ++ observe sl [i17, i18] := by
      rw [hfull_eq, observe_append, observe_append, List.foldl_append, hpro_fold, ← hsl_eq]
    have hnc_pre : ∀ p ∈ preTrace ++ loopTrace ++ [(sl.rip, i17)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [preTrace, loopTrace, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | rfl
      · have h := hpro_nc x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · have h := hnc_loop x.2 (observe_mem_snd hx); exact ⟨h.2, h.1⟩
      · exact ⟨rfl, rfl⟩
    have hcloses : closes 0 (preTrace ++ loopTrace ++ tailTrace) = true := by
      have htt : tailTrace = [(sl.rip, i17)] ++ [(sf1.rip, i18)] := by
        simp [tailTrace, htail_obs]
      rw [htt, ← List.append_assoc]
      exact closes_append_ret hnc_pre rfl
    have hacc_tail : accessList (observe sl [i17, i18]) =
        [⟨false, s0.regs.get .rsp, 8⟩] := by
      rw [htail_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, i17, i18, hsf1_rsp]
      rfl
    have hacc_full : accessList (observe s0 (fullInstrs m a)) = fullAccesses m a (s0.regs.get .rsp) := by
      rw [hobs_full]
      simp only [accessList, List.flatMap_append]
      change accessList (observe s0 pro) ++
          accessList (observe s5 (loopInstrs m a 0 0 (partCount m a))) ++
          accessList (observe sl [i17, i18]) = fullAccesses m a (s0.regs.get .rsp)
      rw [hacc_pro, hacc_loop, hacc_tail]
      simp only [fullAccesses, tailAccesses, hres]
    have hproj_reads : (project e sf (preTrace ++ loopTrace ++ tailTrace)).reads =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_writes : (project e sf (preTrace ++ loopTrace ++ tailTrace)).writes =
        (((fullAccesses m a (s0.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      simp only [project, dataBytes, hmap_full]; rw [show e.cpu = s0 from rfl, hacc_full]
    have hproj_calls : (project e sf (preTrace ++ loopTrace ++ tailTrace)).calls = [] := by
      simp only [project, hmap_full]
      apply calls_eq_nil_of_no_call
      intro y hy
      have hy' := observe_mem_snd hy
      rw [hfull_eq, List.mem_append, List.mem_append] at hy'
      rcases hy' with (h | h) | h
      · exact (hpro_nc y.2 h).2
      · exact (hnc_loop y.2 h).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> rw [h] <;> rfl
    have hproj_steps : (project e sf (preTrace ++ loopTrace ++ tailTrace)).steps = (fullInstrs m a).length := by
      simp [project, ← hmap_full]
    have hsf_mem : sf.mem = s0.mem := by rw [hsf, hsf1_mem]
    have hst : (project e sf (preTrace ++ loopTrace ++ tailTrace)).status = Status.INVALID_OVERFLOW := by
      simp only [project, Status.INVALID_OVERFLOW, hsf]
      rw [regs_set_ne _ _ _ (by decide), hsf1, regs_set_same]; rfl
    have hguar_result : spec.result m a (project e sf (preTrace ++ loopTrace ++ tailTrace)).status
        (project e sf (preTrace ++ loopTrace ++ tailTrace)).after := by
      change GetPendingBalanceToWithdraw.result m a _ _
      rw [result_eq_loopOutcome, hres]
      refine ⟨hst, fun i _ => ?_⟩
      change sf.mem.read (addr (a.out + i)) = m (addr (a.out + i))
      rw [hsf_mem, hadm.memory]
    have hguar_writes : ∀ p ∈ (project e sf (preTrace ++ loopTrace ++ tailTrace)).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hproj_writes] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, _⟩, _⟩
      simp only [fullAccesses, tailAccesses, hres] at hacc_in
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | hw
      · rcases hpro with (h | h | h) | hlp
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · rw [h] at hacc_w; simp at hacc_w
        · have hlr := loopAccesses_mem_readable m a hpart_fit (partCount m a) 0 0 (Nat.zero_add _) acc hlp
          rw [hlr.1] at hacc_w; simp at hacc_w
      · rw [hw] at hacc_w; simp at hacc_w
    have hguar_reads : ∀ p ∈ (project e sf (preTrace ++ loopTrace ++ tailTrace)).reads,
        spec.readable m a p := by
      intro p hp
      rw [hproj_reads] at hp
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, hnot_st, _⟩
      simp only [fullAccesses, tailAccesses, hres] at hacc_in
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
      rcases hacc_in with hpro | hw
      · rcases hpro with (h | h | h) | hlp
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_pro]; rw [h]; simp)).2
          exact hp_acc
        · apply (hloop_reads_safe acc (by rw [List.mem_append, hacc_loop]; exact Or.inr hlp)).2
          exact hp_acc
      · rw [hw] at hp_acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨j, hj, rfl⟩
        exact absurd (stack_slot_of_add hbound_ge hadm.stackFits hj) hnot_st
    have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        (project e sf (preTrace ++ loopTrace ++ tailTrace)).after p = m p := by
      intro p _ _ _
      change sf.mem.read p = m p
      rw [hsf_mem, hadm.memory p]
    have hguar_stack : (project e sf (preTrace ++ loopTrace ++ tailTrace)).stack ≤ spec.stackBound .x86_64 m a := by
      have hne : observe s0 (fullInstrs m a) ≠ [] := by
        rw [hobs_full]; simp [hobs_pro]
      have hconst : ∀ y ∈ observe s0 (fullInstrs m a), (s0.regs.get .rsp + 8 - y.1.regs.get .rsp).toNat = 8 := by
        intro y hy
        rw [hobs_full, List.mem_append, List.mem_append] at hy
        have hy_rsp : y.1.regs.get .rsp = s0.regs.get .rsp := by
          rcases hy with (hy | hy) | hy
          · rw [hobs_pro] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl
            · rfl
            · rw [hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs3, regs_set_ne _ _ _ (by decide), hs2, regs_set_ne _ _ _ (by decide),
                hs1, regs_set_ne _ _ _ (by decide)]
            · rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide),
                hs2, regs_set_ne _ _ _ (by decide), hs1, regs_set_ne _ _ _ (by decide)]
          · exact hobs_loop_rsp y hy
          · rw [htail_obs] at hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hsl_rsp
            · exact hsf1_rsp
        rw [hy_rsp]
        have h8 : s0.regs.get .rsp + 8 - s0.regs.get .rsp = 8#64 := by bv_omega
        rw [h8]; decide
      have hsu := stackUse_eq_of_const e (observe s0 (fullInstrs m a)) 8 hconst hne
      simp only [project, hmap_full]; rw [show e.cpu = s0 from rfl, hsu]
      simp [spec, GetPendingBalanceToWithdraw.spec]
    have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e sf (preTrace ++ loopTrace ++ tailTrace)) :=
      { result := hguar_result
        writes := hguar_writes
        reads := fun p hp => Or.inl (hguar_reads p hp)
        unchanged := hguar_unchanged
        rollback := fun _ _ hf => False.elim hf
        noFailedEffects := fun _ => rfl
        calls := by rw [hproj_calls]; simp
        effects := by simp [project, spec, GetPendingBalanceToWithdraw.spec]
        stack := hguar_stack
        steps := by rw [hproj_steps]; exact fullInstrs_length_le m a }
    have hret : Returned e sf := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsf, hsf1_mem, hsf1_rsp]
      · rw [hsf]; change (sf1.regs.set .rsp (sf1.regs.get .rsp + 8)).get .rsp = _; rw [regs_set_same, hsf1_rsp]
      · intro g hg
        have hne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hsf]; change (sf1.regs.set .rsp _).get g = _
        rw [regs_set_ne _ .rsp g hne_rsp.symm, hsf1, regs_set_ne _ .rax g hne_rax.symm]
        exact hsl_cs g hg
      · rw [hsf]; dsimp only [Cpu.setReg]; rw [hsf1]; exact hsl_df
    exact ⟨sf, preTrace ++ loopTrace ++ tailTrace, hrun_full, hcloses, hguar, hret,
      hproj_reads, hproj_writes, hproj_calls, rfl, hproj_steps⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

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

private theorem pub_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    validatorIndexVal m₁ a = validatorIndexVal m₂ a ∧
    partOffset m₁ a = partOffset m₂ a ∧
    partCount m₁ a = partCount m₂ a ∧
    (∀ i < partCount m₁ a,
      entryValidatorIndex m₁ a i = entryValidatorIndex m₂ a i ∧
      entryAmount m₁ a i = entryAmount m₂ a i) := by
  obtain ⟨_, _, hsfit, _, _, hpart_fit, _, hvfit, _, _, _, _, _⟩ := hent1
  have hvi : validatorIndexVal m₁ a = validatorIndexVal m₂ a := by
    apply u64At_eq_of_agree hvfit
    intro j hj
    rw [← addr_add_nat _ j (by unfold Fits at hvfit; omega)]
    exact hnonsec _ (Or.inr (Or.inr (within_of_add hvfit hj))) (by dsimp [spec]; exact not_false)
  have hpo : partOffset m₁ a = partOffset m₂ a := by
    apply u64At_eq_of_agree (fits_part_off a hsfit)
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hsfit (part_offset_fits a.preset a.fork) j hj))
      (by dsimp [spec]; exact not_false)
  have hpc : partCount m₁ a = partCount m₂ a := by
    apply u64At_eq_of_agree (fits_part_cnt a hsfit)
    intro j hj
    exact hnonsec _ (Or.inl (within_state_field_add a hsfit (count_offset_fits a.preset a.fork) j hj))
      (by dsimp [spec]; exact not_false)
  refine ⟨hvi, hpo, hpc, fun i hi => ⟨?_, ?_⟩⟩
  · have haddr : withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by
      simp only [withdrawalAddr, hpo]
    rw [entryValidatorIndex, entryValidatorIndex, ← haddr]
    apply u64At_eq_of_agree (fits_withdrawal_field m₁ a hpart_fit hi (by decide))
    intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_withdrawal_field_add m₁ a hpart_fit hi (by decide) j hj)))
      (by dsimp [spec]; exact not_false)
  · have haddr : withdrawalAddr m₁ a i = withdrawalAddr m₂ a i := by
      simp only [withdrawalAddr, hpo]
    rw [entryAmount, entryAmount, ← haddr]
    apply u64At_eq_of_agree (fits_withdrawal_field m₁ a hpart_fit hi (by decide))
    intro j hj
    exact hnonsec _ (Or.inr (Or.inl (within_withdrawal_field_add m₁ a hpart_fit hi (by decide) j hj)))
      (by dsimp [spec]; exact not_false)

private theorem loop_pub_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hvi : validatorIndexVal m₁ a = validatorIndexVal m₂ a)
    (hpo : partOffset m₁ a = partOffset m₂ a)
    (hitems : ∀ i < partCount m₁ a,
      entryValidatorIndex m₁ a i = entryValidatorIndex m₂ a i ∧
      entryAmount m₁ a i = entryAmount m₂ a i) :
    ∀ rem acc idx, idx + rem = partCount m₁ a →
      loopOutcome m₁ a acc idx rem = loopOutcome m₂ a acc idx rem ∧
      loopInstrs m₁ a acc idx rem = loopInstrs m₂ a acc idx rem ∧
      loopAccesses m₁ a acc idx rem = loopAccesses m₂ a acc idx rem
  | 0, acc, idx, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, acc, idx, hsum => by
    have hidx : idx < partCount m₁ a := by omega
    obtain ⟨hevi, heamt⟩ := hitems idx hidx
    have hwa : withdrawalAddr m₁ a idx = withdrawalAddr m₂ a idx := by
      simp only [withdrawalAddr, hpo]
    simp only [loopOutcome, loopInstrs, loopAccesses, hevi, hvi, heamt, hwa]
    by_cases hm : entryValidatorIndex m₂ a idx = validatorIndexVal m₂ a
    · simp only [hm, ↓reduceIte]
      by_cases hs : acc + entryAmount m₂ a idx < 2 ^ 64
      · obtain ⟨ih1, ih2, ih3⟩ := loop_pub_eq hvi hpo hitems rem (acc + entryAmount m₂ a idx) (idx + 1) (by omega)
        simp only [hs, ↓reduceIte, ih1, ih2, ih3, and_self]
      · simp [hs]
    · obtain ⟨ih1, ih2, ih3⟩ := loop_pub_eq hvi hpo hitems rem acc (idx + 1) (by omega)
      simp only [hm, ↓reduceIte, ih1, ih2, ih3, and_self]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f1', tr1', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f2', tr2', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr₂ hc₂
  obtain ⟨hvi, hpo, hpc, hitems⟩ := pub_readable_eq hent1 hnonsec
  obtain ⟨hlo, hli, hla⟩ := loop_pub_eq hvi hpo hitems (partCount m₁ a) 0 0 (Nat.zero_add _)
  have hfull_i : fullInstrs m₁ a = fullInstrs m₂ a := by
    simp only [fullInstrs, tailInstrs]; rw [hlo, hli, hpc]
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hfull_a : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) = fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    simp only [fullAccesses, tailAccesses]; rw [hlo, hla, hrsp_eq, hpc]
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hst : stack e₁ p ↔ stack e₂ p := by
      simp only [stack, stackLow, hpub.2.2, hb2]
    have hcd : code e₁ p ↔ code e₂ p := by
      simp only [code, hpub.1, hpub.2.1]
    simp [hst, hcd]
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrds1, hrds2, hfull_a, hfilt]
  · rw [hwrs1, hwrs2, hfull_a, hfilt]
  · rw [hstp1, hstp2, hfull_i]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .electra, 0x100000, 0x200000, 0x300000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem0 : Mem := mkCodeMem base bytes2
  let mem : Mem := mem0.writeSize .q (addr (a.state + pendingPartialWithdrawalsOffset .minimal .electra))
    (BitVec.ofNat 64 0x3000)
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set
    .rsi (addr a.validatorIndex)).set .rdx (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes2.size }
  let e : Env :=
    { base := base
      textSize := bytes2.size
      fetch := fetchAt bytes2 (instrAt .minimal .electra) base
      loaded := bytesLoaded bytes2 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload0 : bytesLoaded bytes2 base mem0 :=
    mkCodeMem_bytesLoaded base bytes2 (by decide) (by decide)
  have hload : bytesLoaded bytes2 base mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hnotW : ¬Within (a.state + pendingPartialWithdrawalsOffset .minimal .electra) 8
        (base + BitVec.ofNat 64 k.val) := by
      have hk : k.val < 59 := by simpa [show bytes2.size = 59 from by decide] using k.isLt
      dsimp only [base, a]
      unfold Within pendingPartialWithdrawalsOffset
      rw [addr_add_nat _ _ (by omega)]
      intro h; simp only [addr, BitVec.toNat_ofNat] at h
      omega
    dsimp only [mem]
    rw [writeSize_q_unchanged mem0 _ _ (by dsimp only [a]; unfold Fits pendingPartialWithdrawalsOffset; decide) _ hnotW]
    exact (hload0.2 k).2
  have hpoff_val : partOffset mem.read a = 0x3000 := by
    change readLE mem.read (a.state + pendingPartialWithdrawalsOffset .minimal .electra) 8 = 0x3000
    dsimp only [mem, Mem.writeSize, Size.bytes]
    rw [readLE_write8 mem0 _ _ (by dsimp only [a]; unfold Fits pendingPartialWithdrawalsOffset; decide)]
    decide
  have hpcnt_val : partCount mem.read a = 0 := by
    have heq : ∀ j < 8, mem.read (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) = 0#8 := by
      intro j hj
      have hnotW : ¬Within (a.state + pendingPartialWithdrawalsOffset .minimal .electra) 8
          (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) := by
        dsimp only [a]
        unfold Within pendingPartialWithdrawalsCountOffset pendingPartialWithdrawalsOffset
        bv_omega
      dsimp only [mem]
      rw [writeSize_q_unchanged mem0 _ _ (by dsimp only [a]; unfold Fits pendingPartialWithdrawalsOffset; decide) _ hnotW]
      have hfind : (List.finRange bytes2.size).find? (fun k =>
          addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j) ==
            base + BitVec.ofNat 64 k.val) = none := by
        rw [List.find?_eq_none]
        intro k _
        simp only [beq_iff_eq]
        intro heq_k
        have h1 := congrArg BitVec.toNat heq_k
        have hk : k.val < 59 := by simpa [show bytes2.size = 59 from by decide] using k.isLt
        dsimp only [base, a] at h1
        unfold pendingPartialWithdrawalsCountOffset pendingPartialWithdrawalsOffset at h1
        simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      change (mkCodeMem base bytes2).read (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) = 0#8
      simp only [mkCodeMem, Mem.read]
      have hfind2 : (List.map (fun k : Fin bytes2.size => (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes2[k.val].toNat))
          (List.finRange bytes2.size)).find?
          (fun p => p.fst == addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j)) = none := by
        rw [List.find?_eq_none]; intro p hp; simp only [List.mem_map] at hp
        rcases hp with ⟨k, _, rfl⟩
        simp only [beq_iff_eq]; intro h
        have h' : addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + j) = base + BitVec.ofNat 64 k.val := h.symm
        have h1 := congrArg BitVec.toNat h'
        have hk : k.val < 59 := by simpa [show bytes2.size = 59 from by decide] using k.isLt
        dsimp only [base, a] at h1; unfold pendingPartialWithdrawalsCountOffset pendingPartialWithdrawalsOffset at h1
        simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      rw [hfind2]; rfl
    have hrec : ∀ w off, off + w ≤ 8 →
        (∀ j < w, mem.read (addr (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + off + j)) = 0#8) →
        readLE mem.read (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + off) w = 0 := by
      intro w
      induction w with
      | zero => intro _ _ _; rfl
      | succ w ih =>
        intro off hw hsub
        have hb0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at hb0
        have hb : (byteAt mem.read (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + off)).toNat = 0 := by
          simp [byteAt, hb0]
        have hrest := ih (off + 1) (by omega) (fun j hj => by
          have h1 := hsub (j + 1) (by omega)
          rwa [show a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + off + (j + 1) =
            a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + (off + 1) + j from by omega] at h1)
        have hrest' : readLE mem.read
            (a.state + pendingPartialWithdrawalsCountOffset .minimal .electra + off + 1) w = 0 := by
          simpa [Nat.add_assoc] using hrest
        simp [readLE, hb, hrest']
    exact hrec 8 0 (Nat.le_refl 8) (fun j hj => by simpa using heq j hj)
  have hv : ⟨none, .minimal, some .electra, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .electra, 2⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, rfl, himg⟩⟩⟩
  · refine ⟨rfl, by decide,
      by dsimp only [a]; unfold Fits beaconStateMinBytes; decide,
      ?_, ?_, ?_, by decide, by dsimp only [a]; unfold Fits; decide, by decide,
      by dsimp only [a]; unfold Fits; decide,
      Or.inr (by dsimp only [a]; unfold beaconStateMinBytes; decide),
      ?_, Or.inr (by dsimp only [a]; decide)⟩
    · rw [hpoff_val]
    · rw [hpoff_val]; unfold beaconStateMinBytes; decide
    · rw [hpoff_val, hpcnt_val]; dsimp only [a]; unfold Fits; decide
    · rw [hpoff_val, hpcnt_val]; exact Or.inr (by dsimp only [a]; decide)
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, GetPendingBalanceToWithdraw.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, GetPendingBalanceToWithdraw.argsList, a,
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
              (by dsimp only [a]; unfold Fits pendingPartialWithdrawalsOffset; decide) _ (by
              dsimp only [a, rsp]; unfold Within pendingPartialWithdrawalsOffset; bv_omega)
          have hr0 : mem0.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr1, hr0]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 59
            bv_omega
          · dsimp only [spec, GetPendingBalanceToWithdraw.spec, readable]
            rw [hpoff_val, hpcnt_val]
            dsimp only [a]
            unfold Within beaconStateMinBytes pendingPartialWithdrawalsCountOffset pendingPartialWithdrawalsOffset
            bv_omega
          · dsimp only [spec, GetPendingBalanceToWithdraw.spec, writable]
            dsimp only [a]; unfold Within; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - 0x10000#64).toNat < 59
          dsimp only [a] at hp
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_get_pending_balance_to_withdraw
