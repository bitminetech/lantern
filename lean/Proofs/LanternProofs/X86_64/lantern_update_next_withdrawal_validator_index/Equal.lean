import LanternReference.UpdateNextWithdrawalValidatorIndex
import LanternModels.X86_64.lantern_update_next_withdrawal_validator_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_update_next_withdrawal_validator_index` (`fork` object, 59/57 bytes,
presets `mainnet` and `minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_update_next_withdrawal_validator_index

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_update_next_withdrawal_validator_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalValidatorIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalValidatorIndex.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 13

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

def textSize (p : Preset) : Nat :=
  match p with
  | .mainnet => 59
  | .minimal => 57

private theorem forkPresetBytes_size (p : Preset) (fk : Fork) :
    (forkPresetBytes p fk).size = textSize p := by
  cases p <;> cases fk <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset} {fk : Fork}
    (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantBytes v = forkPresetBytes p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; cases hfk; rfl

def mergeOff : Preset → Nat
  | .mainnet => 40
  | .minimal => 38

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 0x10#64 }), 4⟩
private def i4 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rax) (.imm (BitVec.ofNat 64 (maxWithdrawalsPerPayload p))), 4⟩
private def i8 : Instr := ⟨.jcc .ne 0x11#64, 2⟩
private def i10 : Instr := ⟨.un .dec .q (.reg .rax), 3⟩
private def i13 : Instr := ⟨.imulr .q .rax (.reg .rax) (some 0x30#64), 4⟩
private def i17 : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, index := some .rax, disp := 0x20#64 }), 5⟩
private def i22 : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def i25 (p : Preset) : Instr :=
  ⟨.jmp (.rel (match p with | .mainnet => 0x0d#64 | .minimal => 0x0b#64)), 2⟩
private def i27 (p : Preset) (fk : Fork) : Instr :=
  ⟨.mov .q (.reg .rax)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset p fk) }), 7⟩
private def i34 (p : Preset) : Instr :=
  match p with
  | .mainnet => ⟨.bin .add .q (.reg .rax) (.imm 0x4000#64), 6⟩
  | .minimal => ⟨.bin .add .q (.reg .rax) (.imm 0x10#64), 4⟩
private def iXorEdx : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def iDiv (p : Preset) : Instr :=
  ⟨.muldiv .div .q (.mem { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private def iStore (p : Preset) (fk : Fork) : Instr :=
  ⟨.mov .q (.mem { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset p fk) })
    (.reg .rdx), 7⟩
private def iXorEax : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def iRet : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (fk : Fork) (off : Nat) : Option Instr :=
  if off = 0 then some i0
  else if off = 4 then some (i4 p)
  else if off = 8 then some i8
  else if off = 10 then some i10
  else if off = 13 then some i13
  else if off = 17 then some i17
  else if off = 22 then some i22
  else if off = 25 then some (i25 p)
  else if off = 27 then some (i27 p fk)
  else if off = 34 then some (i34 p)
  else if off = mergeOff p then some iXorEdx
  else if off = mergeOff p + 2 then some (iDiv p)
  else if off = mergeOff p + 9 then some (iStore p fk)
  else if off = mergeOff p + 16 then some iXorEax
  else if off = mergeOff p + 18 then some iRet
  else none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset (v.fork.getD .capella)) e.base ∧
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

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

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

private theorem imulPair_q_small (k : Nat) (hk : k < 16) :
    (Value.imulPair .q (BitVec.ofNat 64 k) 0x30#64).1 = BitVec.ofNat 64 (k * 48) := by
  rcases (by omega :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem validators_count_offset_fits (p : Preset) (fk : Fork) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p fk := by
  cases p <;> cases fk <;> decide

private theorem next_idx_offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalValidatorIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  unfold beaconStateMinBytes; omega

private theorem fits_validators_count (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + validatorsCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := validators_count_offset_fits a.preset a.fork
  omega

private theorem fits_next_idx (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := next_idx_offset_fits a.preset a.fork
  omega

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) 8 := by
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem within_validators_count (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_validators_count a hfit
  have hadd : addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + validatorsCountOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + validatorsCountOffset a.preset + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := validators_count_offset_fits a.preset a.fork
  omega

private theorem within_next_idx (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd : addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := next_idx_offset_fits a.preset a.fork
  omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes; omega

private theorem within_last_validator_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_validator_index a m hfit hpos
  have hadd : addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
      BitVec.ofNat 64 j =
      addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem maxWithdrawals_le_16 (p : Preset) : maxWithdrawalsPerPayload p ≤ 16 := by
  cases p <;> decide

private theorem maxWithdrawals_pos (p : Preset) : 0 < maxWithdrawalsPerPayload p := by
  cases p <;> decide

private theorem maxWithdrawals_lt_2p64 (p : Preset) : maxWithdrawalsPerPayload p < 2 ^ 64 := by
  cases p <;> decide

private theorem maxSweep_lt_2p64 (p : Preset) :
    maxValidatorsPerWithdrawalsSweep p < 2 ^ 64 := by
  cases p <;> decide

private theorem readSize_q_eq_of_agree (m₁ m₂ : Mem) (a : Val)
    (h : ∀ j < 8, m₁.read (a + BitVec.ofNat 64 j) = m₂.read (a + BitVec.ofNat 64 j)) :
    m₁.readSize .q a = m₂.readSize .q a := by
  have hN : ∀ w ≤ 8, ∀ off,
      (∀ j < w, m₁.read (a + BitVec.ofNat 64 (off + j)) = m₂.read (a + BitVec.ofNat 64 (off + j))) →
      m₁.readN (a + BitVec.ofNat 64 off) w = m₂.readN (a + BitVec.ofNat 64 off) w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have had : a + BitVec.ofNat 64 (off + 1 + j) = a + BitVec.ofNat 64 (off + (1 + j)) := by
          rw [Nat.add_assoc]
        have hstep := hsub (j + 1) (by omega)
        simpa [had, Nat.add_assoc, Nat.add_comm 1 j] using hstep)
      have had : a + BitVec.ofNat 64 off + (1 : Val) = a + BitVec.ofNat 64 (off + 1) := by
        bv_omega
      simp only [Mem.readN, h0]
      rw [had, hrest]
  have h0 : a + BitVec.ofNat 64 0 = a := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem step_cmp_rax_imm (s : Cpu) (v : Val) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg .rax) (.imm v), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get .rax = v) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg .rax) (.imm v), 4⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (Value.trunc .q v) s.flags)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand]
  rw [heq]
  simp only [getReg_q, trunc_q, Flags.sub, Flags.subResult]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  change Value.isZero .q (s.regs.get .rax - v) = decide (s.regs.get .rax = v)
  simp only [Value.isZero, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> (intro h; bv_omega)

private theorem step_add_rax_imm (s : Cpu) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg .rax) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax + v ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg .rax) (.imm v), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) (Value.trunc .q v) s.flags)).setReg
        .q .rax (Flags.addResult .q (s.getReg .q .rax) (Value.trunc .q v))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q, Flags.addResult]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_xor_d_self (s : Cpu) (r : GPR) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg r) (.reg r), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))
        s.undefBit.1 s.flags)).setReg .d r
        (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ r g hg.symm]

private theorem step_div_mem (s : Cpu) (ea : Ea) (hlive : s.ms = none)
    (hlock : ea.lock = false) (hrdx : s.regs.get .rdx = 0#64)
    (hdiv_nz : s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) ≠ 0#64) :
    let s' := X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s
    let divisor := s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % divisor.toNat) ∧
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
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2,
      setReg_q_ne _ .rax g _ hg1]

private theorem foldl_max_le_gen {α : Type} (f : α → Nat) (b : Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ b → (∀ x ∈ l, f x ≤ b) →
    l.foldl (fun a x => max a (f x)) acc ≤ b := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons hd tl ih =>
    intro acc hacc hmem
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨hacc, hmem hd (by simp)⟩) (fun x hx => hmem x (by simp [hx]))

private theorem foldl_max_ge_acc {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc := by
  intro l
  induction l with
  | nil => intro acc; exact Nat.le_refl acc
  | cons hd tl ih =>
    intro acc
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_all_of_le {α : Type} (f : α → Nat) (b : Nat) :
    ∀ (l : List α) (acc : Nat), l.foldl (fun a x => max a (f x)) acc ≤ b →
    ∀ x ∈ l, f x ≤ b := by
  intro l
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons hd tl ih =>
    intro acc hle x hx
    simp only [List.foldl_cons] at hle
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (foldl_max_ge_acc f tl _) hle)
    · exact ih _ hle x hx

private theorem stackUse_le_of_all (e : Env) (tr : List (Cpu × Instr)) (b : Nat)
    (h : ∀ p ∈ tr, (e.cpu.regs.get .rsp + 8 - p.1.regs.get .rsp).toNat ≤ b) :
    stackUse e tr ≤ b :=
  foldl_max_le_gen (fun p : Cpu × Instr => (e.cpu.regs.get .rsp + 8 - p.1.regs.get .rsp).toNat)
    b tr 0 (Nat.zero_le _) h

private theorem stackUse_append_le (e : Env) (xs ys : List (Cpu × Instr)) (b : Nat)
    (hx : ∀ p ∈ xs, (e.cpu.regs.get .rsp + 8 - p.1.regs.get .rsp).toNat ≤ b)
    (hy : stackUse e ys ≤ b) :
    stackUse e (xs ++ ys) ≤ b := by
  apply stackUse_le_of_all
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp
  · exact hx p hp
  · exact foldl_max_all_of_le _ b ys 0 hy p hp

private theorem runMerge (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hSfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCntPos : 0 < validatorsCount m a)
    (htext : e.textSize = (forkPresetBytes a.preset a.fork).size)
    (hfetch : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base)
    (hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem)
    (hBndEq : e.bound = 8)
    (s0 : Cpu) (hs0 : s0 = e.cpu)
    (hsp0 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8)
    (sM : Cpu) (nextVal : Nat)
    (hLiveM : sM.ms = none) (hMemM : sM.mem = s0.mem)
    (hRipM : sM.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset))
    (hDfM : sM.flags.df = s0.flags.df) (hRdiM : sM.regs.get .rdi = addr a.state)
    (hRspM : sM.regs.get .rsp = s0.regs.get .rsp)
    (hRaxM : sM.regs.get .rax = BitVec.ofNat 64 nextVal)
    (hCalleeM : ∀ g ∈ sysvCalleeSaved, sM.regs.get g = s0.regs.get g)
    (hNextLt : nextVal < 2 ^ 64) :
    ∃ f tr, Run e.fetch sM tr f ∧ closes 0 tr = true ∧
      Returned e f ∧
      f.mem = (s0.mem.writeSize .q
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (nextVal % validatorsCount m a))) ∧
      f.regs.get .rax = 0#64 ∧
      (dataBytes e false (observe sM (tr.map Prod.snd)) =
        ((List.range 8).map fun j =>
          addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter
          (pubFilter e)) ∧
      (dataBytes e true (observe sM (tr.map Prod.snd)) =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      calls e (observe sM (tr.map Prod.snd)) = [] ∧
      stackUse e (observe sM (tr.map Prod.snd)) ≤ 8 ∧
      tr.length = 5 := by
  have hsz : (forkPresetBytes a.preset a.fork).size = textSize a.preset :=
    forkPresetBytes_size a.preset a.fork
  have hload0' : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s0.mem := hs0 ▸ hload0
  have hLoadM : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sM.mem := by
    rw [hMemM]; exact hload0'
  -- Step M0: xor %edx, %edx at mergeOff a.preset
  have hfM0 : e.fetch sM = some iXorEdx := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base sM (mergeOff a.preset) iXorEdx hLoadM hRipM
      (by cases a.preset <;> simp [instrAt, mergeOff])
      (by rw [hsz]; cases a.preset <;> decide)
      (hoff_lt := by cases a.preset <;> decide)
  obtain ⟨sM1, hsM1_raw⟩ : ∃ sM1, sM1 = X86.step iXorEdx sM := ⟨_, rfl⟩
  dsimp only [iXorEdx] at hsM1_raw
  obtain ⟨hLiveM1, hMemM1_raw, hRipM1_raw, hDfM1_raw, hRdxM1_raw, hRegM1⟩ :=
    step_xor_d_self sM .rdx hLiveM
  rw [← hsM1_raw] at hLiveM1 hMemM1_raw hRipM1_raw hDfM1_raw hRdxM1_raw hRegM1
  have hRipM1 : sM1.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset + 2) := by
    rw [hRipM1_raw, hRipM, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMemM1 : sM1.mem = s0.mem := by rw [hMemM1_raw, hMemM]
  have hLoadM1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sM1.mem := by
    rw [hMemM1]; exact hload0'
  have hRdiM1 : sM1.regs.get .rdi = addr a.state := by
    rw [hRegM1 .rdi (by decide), hRdiM]
  have hRspM1 : sM1.regs.get .rsp = s0.regs.get .rsp := by
    rw [hRegM1 .rsp (by decide), hRspM]
  have hRaxM1 : sM1.regs.get .rax = BitVec.ofNat 64 nextVal := by
    rw [hRegM1 .rax (by decide), hRaxM]
  -- Step M1: divq validatorsCountOffset(%rdi) at mergeOff + 2
  have hfM1 : e.fetch sM1 = some (iDiv a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base sM1 (mergeOff a.preset + 2) (iDiv a.preset) hLoadM1 hRipM1
      (by cases a.preset <;> simp [instrAt, mergeOff])
      (by rw [hsz]; cases a.preset <;> decide)
      (hoff_lt := by cases a.preset <;> decide)
  have hEaDiv : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      sM1 (sM1.rip + 7#64) = addr (a.state + validatorsCountOffset a.preset) := by
    simp only [Ea.addr, Ea.offset]
    rw [hRdiM1, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (validatorsCountOffset a.preset)
      (by have := fits_validators_count a hSfit; unfold Fits at this; omega)
  let vCntVal := BitVec.ofNat 64 (validatorsCount m a)
  have hvcnt_read : sM1.mem.readSize .q (Ea.addr
      { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      sM1 (sM1.rip + 7#64)) = vCntVal := by
    rw [hEaDiv, hMemM1]
    exact readSize_q_eq_ofNat_u64At s0.mem m (a.state + validatorsCountOffset a.preset)
      (hs0 ▸ hadm.memory) (fits_validators_count a hSfit)
  have hvcnt_nz : sM1.mem.readSize .q (Ea.addr
      { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      sM1 (sM1.rip + 7#64)) ≠ 0#64 := by
    rw [hvcnt_read]
    intro h0
    have ht := congrArg BitVec.toNat h0
    have hlt : validatorsCount m a < 2 ^ 64 := Mem.u64At_lt m _
    simp only [vCntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
    omega
  obtain ⟨sM2, hsM2_raw⟩ : ∃ sM2, sM2 = X86.step (iDiv a.preset) sM1 := ⟨_, rfl⟩
  dsimp only [iDiv] at hsM2_raw
  obtain ⟨hLiveM2, hMemM2_raw, hRipM2_raw, hDfM2_raw, hRdxM2_raw, hRegM2⟩ :=
    step_div_mem sM1 { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
      hLiveM1 rfl hRdxM1_raw hvcnt_nz
  rw [← hsM2_raw] at hLiveM2 hMemM2_raw hRipM2_raw hDfM2_raw hRdxM2_raw hRegM2
  have hRipM2 : sM2.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset + 9) := by
    rw [hRipM2_raw, hRipM1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMemM2 : sM2.mem = s0.mem := by rw [hMemM2_raw, hMemM1]
  have hLoadM2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sM2.mem := by
    rw [hMemM2]; exact hload0'
  have hRdiM2 : sM2.regs.get .rdi = addr a.state := by
    rw [hRegM2 .rdi (by decide) (by decide), hRdiM1]
  have hRspM2 : sM2.regs.get .rsp = s0.regs.get .rsp := by
    rw [hRegM2 .rsp (by decide) (by decide), hRspM1]
  have hRdxM2 : sM2.regs.get .rdx = BitVec.ofNat 64 (nextVal % validatorsCount m a) := by
    rw [hRdxM2_raw, hRaxM1, hvcnt_read]
    have hlt1 : nextVal < 2 ^ 64 := hNextLt
    have hlt2 : validatorsCount m a < 2 ^ 64 := Mem.u64At_lt m _
    simp [vCntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  -- Step M2: mov %rdx, off(%rdi) at mergeOff + 9
  have hfM2 : e.fetch sM2 = some (iStore a.preset a.fork) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base sM2 (mergeOff a.preset + 9) (iStore a.preset a.fork) hLoadM2 hRipM2
      (by cases a.preset <;> simp [instrAt, mergeOff])
      (by rw [hsz]; cases a.preset <;> (simp only [iStore, mergeOff, textSize]; decide))
      (hoff_lt := by cases a.preset <;> decide)
  have hEaSt : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) }
      sM2 (sM2.rip + BitVec.ofNat 64 7) =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
    simp only [Ea.addr, Ea.offset]
    rw [hRdiM2, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (nextWithdrawalValidatorIndexOffset a.preset a.fork)
      (by have := fits_next_idx a hSfit; unfold Fits at this; omega)
  obtain ⟨sM3, hsM3_raw⟩ : ∃ sM3, sM3 = X86.step (iStore a.preset a.fork) sM2 := ⟨_, rfl⟩
  have hsM3 : sM3 = { sM2 with
      mem := s0.mem.writeSize .q
        (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
        (BitVec.ofNat 64 (nextVal % validatorsCount m a))
      rip := e.base + BitVec.ofNat 64 (mergeOff a.preset + 16) } := by
    rw [hsM3_raw]; dsimp only [iStore]
    rw [step_mov_mem_reg .q _ .rdx hLiveM2 rfl]
    have hRipM3 : sM2.rip + BitVec.ofNat 64 7 =
        e.base + BitVec.ofNat 64 (mergeOff a.preset + 16) := by
      rw [hRipM2, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEaSt, hMemM2, hRipM3]
    simp [Cpu.getReg, hRdxM2]
  have hLiveM3 : Live sM3 := by change sM3.ms = none; rw [hsM3]; exact hLiveM2
  have hLoadM3 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sM3.mem := by
    refine ⟨hload0'.1, fun k => ⟨(hload0'.2 k).1, ?_⟩⟩
    rw [hsM3]
    have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
        (e.base + BitVec.ofNat 64 k.val) := by
      intro hw
      apply hadm.dataApart (e.base + BitVec.ofNat 64 k.val)
      · show Within a.state (beaconStateMinBytes a.preset a.fork) (e.base + BitVec.ofNat 64 k.val)
        unfold Within at hw ⊢
        have := next_idx_offset_fits a.preset a.fork
        omega
      · show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        have hkSz : k.val < textSize a.preset := by rw [← hsz]; exact k.isLt
        have hlt64 : textSize a.preset < 2 ^ 64 := by cases a.preset <;> decide
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), htext]
        exact k.isLt
    rw [writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hnotW]
    exact (hload0'.2 k).2
  have hRspM3 : sM3.regs.get .rsp = s0.regs.get .rsp := by rw [hsM3]; exact hRspM2
  -- Step M3: xor %eax, %eax at mergeOff + 16
  have hfM3 : e.fetch sM3 = some iXorEax := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base sM3 (mergeOff a.preset + 16) iXorEax hLoadM3 (by rw [hsM3])
      (by cases a.preset <;> simp [instrAt, mergeOff])
      (by rw [hsz]; cases a.preset <;> decide)
      (hoff_lt := by cases a.preset <;> decide)
  obtain ⟨sM4, hsM4_raw⟩ : ∃ sM4, sM4 = X86.step iXorEax sM3 := ⟨_, rfl⟩
  dsimp only [iXorEax] at hsM4_raw
  obtain ⟨hLiveM4, hMemM4_raw, hRipM4_raw, hDfM4_raw, hRaxM4_raw, hRegM4⟩ :=
    step_xor_d_self sM3 .rax hLiveM3
  rw [← hsM4_raw] at hLiveM4 hMemM4_raw hRipM4_raw hDfM4_raw hRaxM4_raw hRegM4
  have hRipM4 : sM4.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset + 18) := by
    rw [hRipM4_raw, hsM3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMemM4 : sM4.mem = s0.mem.writeSize .q
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
      (BitVec.ofNat 64 (nextVal % validatorsCount m a)) := by
    rw [hMemM4_raw, hsM3]
  have hLoadM4 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base sM4.mem := by
    rw [hMemM4_raw]; exact hLoadM3
  have hRspM4 : sM4.regs.get .rsp = s0.regs.get .rsp := by
    rw [hRegM4 .rsp (by decide), hRspM3]
  have hRetSlot : sM4.mem.readSize .q (sM4.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
    rw [hMemM4, hRspM4]
    apply readSize_q_eq_of_agree
    intro j hj
    have hStk : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      rw [hs0]; show (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound)).toNat < e.bound
      rw [hBndEq]
      have hsub : (s0.regs.get .rsp + BitVec.ofNat 64 j - (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8)) =
          BitVec.ofNat 64 j := by apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hs0] at hsub
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hNotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
        (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw
      apply (hadm.stackApart _ hStk).2.2
      show Within a.state (beaconStateMinBytes a.preset a.fork) (s0.regs.get .rsp + BitVec.ofNat 64 j)
      unfold Within at hw ⊢
      have := next_idx_offset_fits a.preset a.fork
      omega
    exact writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hNotW
  -- Step M4: ret at mergeOff + 18
  have hfM4 : e.fetch sM4 = some iRet := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base sM4 (mergeOff a.preset + 18) iRet hLoadM4 hRipM4
      (by cases a.preset <;> simp [instrAt, mergeOff])
      (by rw [hsz]; cases a.preset <;> decide)
      (hoff_lt := by cases a.preset <;> decide)
  obtain ⟨sM5, hsM5_raw⟩ : ∃ sM5, sM5 = X86.step iRet sM4 := ⟨_, rfl⟩
  have hsM5 : sM5 = { sM4.setReg .q .rsp (sM4.regs.get .rsp + 8) with
      rip := sM4.mem.readSize .q (sM4.regs.get .rsp) } := by
    rw [hsM5_raw]; dsimp only [iRet]
    exact step_ret_taken hLiveM4 (by
      change canonical (sM4.mem.readSize .q (sM4.regs.get .rsp)) = true
      rw [hRetSlot]; rw [hs0]; exact hadm.returnCanonical)
  let trM : List (Val × Instr) :=
    [(sM.rip, iXorEdx), (sM1.rip, iDiv a.preset), (sM2.rip, iStore a.preset a.fork),
     (sM3.rip, iXorEax), (sM4.rip, iRet)]
  have hrunM : Run e.fetch sM trM sM5 := by
    refine .step hLiveM hfM0 ?_
    dsimp only [iXorEdx]; rw [← hsM1_raw]; refine .step hLiveM1 hfM1 ?_
    dsimp only [iDiv]; rw [← hsM2_raw]; refine .step hLiveM2 hfM2 ?_
    rw [← hsM3_raw]; refine .step hLiveM3 hfM3 ?_
    dsimp only [iXorEax]; rw [← hsM4_raw]; refine .step hLiveM4 hfM4 ?_
    rw [← hsM5_raw]; exact .nil sM5
  have hclM : closes 0 trM = true := by
    simp [trM, closes, iXorEdx, iDiv, iStore, iXorEax, iRet, isReturn, isCall]
  let obsM := observe sM (trM.map Prod.snd)
  have hobsM_eq : obsM = [(sM, iXorEdx), (sM1, iDiv a.preset), (sM2, iStore a.preset a.fork),
      (sM3, iXorEax), (sM4, iRet)] := by
    simp only [obsM, trM, List.map, observe]
    dsimp only [iXorEdx, iDiv, iXorEax]
    rw [← hsM1_raw, ← hsM2_raw, ← hsM3_raw, ← hsM4_raw]
  have haccM0 : accessOf iXorEdx sM = [] := by simp [accessOf, dataAccesses, iXorEdx, operandAccess]
  have haccM1 : accessOf (iDiv a.preset) sM1 =
      [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] := by
    simp only [accessOf, dataAccesses, iDiv, operandAccess]
    have hEaDiv' : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }
        sM1 (sM1.rip + BitVec.ofNat 64 7) = addr (a.state + validatorsCountOffset a.preset) := hEaDiv
    rw [hEaDiv']; rfl
  have haccM2 : accessOf (iStore a.preset a.fork) sM2 =
      [⟨true, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩] := by
    simp only [accessOf, dataAccesses, iStore, operandAccess, List.nil_append]
    rw [hEaSt]; rfl
  have haccM3 : accessOf iXorEax sM3 = [] := by simp [accessOf, dataAccesses, iXorEax, operandAccess]
  have hret_f := ret_accesses_filtered e sM4 iRet rfl (by rw [hBndEq]; decide)
    (by rw [hBndEq]; decide) (hs0 ▸ hRspM4)
  have hrf1 : List.filter (fun p => !decide (stack e p) && !decide (code e p))
      (List.flatMap DataAccess.addresses (List.filter (fun x => !x.write) (accessOf iRet sM4))) = [] := by
    simpa using hret_f.1
  have hrf2 : List.filter (fun p => !decide (stack e p) && !decide (code e p))
      (List.flatMap DataAccess.addresses (List.filter (fun x => x.write) (accessOf iRet sM4))) = [] := by
    simpa using hret_f.2
  have hreadsM : dataBytes e false obsM =
      ((List.range 8).map fun j =>
        addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter
        (pubFilter e) := by
    rw [hobsM_eq]
    simp [dataBytes, accessList, haccM0, haccM1, haccM2, haccM3, DataAccess.addresses]
    rw [hrf1, List.append_nil]; rfl
  have hwritesM : dataBytes e true obsM =
      ((List.range 8).map fun j =>
        addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
          BitVec.ofNat 64 j).filter (pubFilter e) := by
    rw [hobsM_eq]
    simp [dataBytes, accessList, haccM0, haccM1, haccM2, haccM3, DataAccess.addresses]
    rw [hrf2, List.append_nil]; rfl
  have hcallsM : calls e obsM = [] := by
    rw [hobsM_eq]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hstackM : stackUse e obsM ≤ 8 := by
    rw [hobsM_eq]
    exact stackUse_le_of_all e _ 8 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [← hs0]; change (s0.regs.get .rsp + 8 - sM.regs.get .rsp).toNat ≤ 8; rw [hRspM]; exact hsp0
      · rw [← hs0]; change (s0.regs.get .rsp + 8 - sM1.regs.get .rsp).toNat ≤ 8; rw [hRspM1]; exact hsp0
      · rw [← hs0]; change (s0.regs.get .rsp + 8 - sM2.regs.get .rsp).toNat ≤ 8; rw [hRspM2]; exact hsp0
      · rw [← hs0]; change (s0.regs.get .rsp + 8 - sM3.regs.get .rsp).toNat ≤ 8; rw [hRspM3]; exact hsp0
      · rw [← hs0]; change (s0.regs.get .rsp + 8 - sM4.regs.get .rsp).toNat ≤ 8; rw [hRspM4]; exact hsp0)
  have hRetM : Returned e sM5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsM5, hRetSlot, hRspM4, hs0]
    · rw [hsM5, Cpu.setReg, regs_set_same, hRspM4, hs0]; simp [Value.writeView]
    · intro g hg
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rdx : g ≠ .rdx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsM5, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm,
        hRegM4 g hne_rax, hsM3, hRegM2 g hne_rax hne_rdx, hRegM1 g hne_rdx,
        hCalleeM g hg, hs0]
    · rw [hsM5, Cpu.setReg, hDfM4_raw, hsM3, hDfM2_raw, hDfM1_raw, hDfM]
      rw [hs0]; exact hadm.direction
  have hRaxM5 : sM5.regs.get .rax = 0#64 := by
    rw [hsM5, Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hRaxM4_raw]
  have hMemM5 : sM5.mem = s0.mem.writeSize .q
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
      (BitVec.ofNat 64 (nextVal % validatorsCount m a)) := by
    rw [hsM5, Cpu.setReg_mem, hMemM4]
  exact ⟨sM5, trM, hrunM, hclM, hRetM, hMemM5, hRaxM5, hreadsM, hwritesM, hcallsM, hstackM, rfl⟩

private theorem runFull_s2_to_s8 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (_hSal : a.state % 8 = 0) (_hSfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (_hCntPos : 0 < validatorsCount m a)
    (_hWal : a.withdrawals % 8 = 0)
    (_hWmax : listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset)
    (hWfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (_htext : e.textSize = (forkPresetBytes a.preset a.fork).size)
    (hfetch : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base)
    (hsz : (forkPresetBytes a.preset a.fork).size = textSize a.preset)
    (hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem)
    (_hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0)
    (harg0 : e.cpu.regs.get .rdi = addr a.state)
    (harg1 : e.cpu.regs.get .rsi = addr a.withdrawals)
    (_hBndEq : e.bound = 8)
    (_hf0 : e.fetch e.cpu = some i0)
    (s1 s2 : Cpu)
    (_hs1_raw : s1 = X86.step i0 e.cpu)
    (hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (BitVec.ofNat 64 (listCount m a.withdrawals))
      rip := e.base + BitVec.ofNat 64 4 })
    (_hLive1 : Live s1)
    (_hLoad1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem)
    (hRax1 : s1.regs.get .rax = BitVec.ofNat 64 (listCount m a.withdrawals))
    (_hf4 : e.fetch s1 = some (i4 a.preset))
    (_hs2_raw : s2 = X86.step { op := Op.bin .cmp .q (.reg .rax) (.imm (BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset))), len := 4 } s1)
    (hLive2 : Live s2)
    (hMem2 : s2.mem = e.cpu.mem)
    (hRip2 : s2.rip = e.base + BitVec.ofNat 64 8)
    (hDf2_raw : s2.flags.df = s1.flags.df)
    (hLoad2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem)
    (hRegs2 : s2.regs = s1.regs)
    (hZf2 : s2.flags.zf = decide (listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset))
    (_hacc0 : accessOf i0 e.cpu = [⟨false, addr (a.withdrawals + 16), 8⟩])
    (_hacc1 : accessOf (i4 a.preset) s1 = [])
    (_hsp0 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8)
    (hNoOvFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset → lastValidatorIndex m a + 1 < 2 ^ 64)
    (hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset) :
    ∃ s3 s4 s5 s6 s7 s8,
      s3 = X86.step i8 s2 ∧
      s4 = X86.step i10 s3 ∧
      s5 = X86.step i13 s4 ∧
      s6 = X86.step i17 s5 ∧
      s7 = X86.step i22 s6 ∧
      s8 = X86.step (i25 a.preset) s7 ∧
      Live s3 ∧ Live s4 ∧ Live s5 ∧ Live s6 ∧ Live s7 ∧ Live s8 ∧
      e.fetch s2 = some i8 ∧
      e.fetch s3 = some i10 ∧
      e.fetch s4 = some i13 ∧
      e.fetch s5 = some i17 ∧
      e.fetch s6 = some i22 ∧
      e.fetch s7 = some (i25 a.preset) ∧
      s8.mem = e.cpu.mem ∧
      s8.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset) ∧
      s8.flags.df = e.cpu.flags.df ∧
      s8.regs.get .rdi = addr a.state ∧
      s8.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s8.regs.get .rax = BitVec.ofNat 64 (lastValidatorIndex m a + 1) ∧
      (∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g) ∧
      accessOf i8 s2 = [] ∧
      accessOf i10 s3 = [] ∧
      accessOf i13 s4 = [] ∧
      accessOf i17 s5 = [⟨false, addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8), 8⟩] ∧
      accessOf i22 s6 = [] ∧
      accessOf (i25 a.preset) s7 = [] ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s5.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s6.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s7.regs.get .rsp = e.cpu.regs.get .rsp := by
  let s0 := e.cpu
  let cntVal := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hLive0 : Live s0 := hadm.live
  have hs0 : s0 = e.cpu := rfl
  have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
  have hNoOvPos : lastValidatorIndex m a + 1 < 2 ^ 64 := hNoOvFull hFull
  have hzf2_true : s2.flags.zf = true := by rw [hZf2, hFull]; cases a.preset <;> decide
  -- Step 2: jne 0x11 (not taken -> offset 10)
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s2 8 i8 hLoad2 hRip2 rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 10 } := by
    rw [hs3_raw]; dsimp only [i8]
    rw [step_jcc .ne 0x11#64 hLive2 (fun hc => by
      have : Cc.ne.eval s2.flags = false := by simp [Cc.eval, hzf2_true]
      rw [this] at hc; cases hc)]
    have hcc : Cc.ne.eval s2.flags = false := by simp [Cc.eval, hzf2_true]
    have hRip3 : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 10 := by
      rw [hRip2, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [hcc, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by
    rw [hs3]; exact hLoad2
  have hRax3 : s3.regs.get .rax = cntVal := by rw [hs3, hRegs2, hRax1]
  -- Step 3: dec %rax at 10
  have hf10 : e.fetch s3 = some i10 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s3 10 i10 hLoad3 (by rw [hs3]) rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i10 s3 := ⟨_, rfl⟩
  have hdec_val : Flags.subResult .q cntVal 1#64 = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
    simp only [Flags.subResult, Value.trunc_q, cntVal]
    have hltCnt : listCount m a.withdrawals < 2 ^ 64 := Mem.u64At_lt m _
    have hcnt1 : listCount m a.withdrawals - 1 < 2 ^ 64 := by omega
    have hA : (BitVec.ofNat 64 (listCount m a.withdrawals)).toNat = listCount m a.withdrawals := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (listCount m a.withdrawals) - 1#64).toNat = _
    rw [BitVec.toNat_sub, hA, show (1#64 : BitVec 64).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt1]
    omega
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rax (BitVec.ofNat 64 (listCount m a.withdrawals - 1))
      flags := Flags.dec .q cntVal s3.flags
      rip := e.base + BitVec.ofNat 64 13 } := by
    rw [hs4_raw]; dsimp only [i10]
    rw [step_dec_reg .q .rax hLive3]
    have hRip4 : s3.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 13 := by
      rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc_q, hRax3, Value.writeView, hRip4]; rw [hdec_val]
  have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
  have hLoad4 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
    rw [hs4]; exact hLoad3
  have hRax4 : s4.regs.get .rax = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
    rw [hs4]; exact regs_set_same _ .rax _
  -- Step 4: imul $0x30, %rax, %rax at 13
  have hf13 : e.fetch s4 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s4 13 i13 hLoad4 (by rw [hs4]) rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i13 s4 := ⟨_, rfl⟩
  have hlt16 : listCount m a.withdrawals - 1 < 16 := by
    have := maxWithdrawals_le_16 a.preset; omega
  have hs5 : s5 = { s4 with
      regs := s4.regs.set .rax (BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride))
      flags := Flags.mulFlags (Value.imulOverflow .q (BitVec.ofNat 64 (listCount m a.withdrawals - 1)) 0x30#64)
        (s4.oracle.bits s4.oracle.cursor) (s4.oracle.bits (s4.oracle.cursor + 1))
        (s4.oracle.bits (s4.oracle.cursor + 2)) (s4.oracle.bits (s4.oracle.cursor + 3)) s4.flags
      oracle := { s4.oracle with cursor := s4.oracle.cursor + 4 }
      rip := e.base + BitVec.ofNat 64 17 } := by
    rw [hs5_raw]; dsimp only [i13]
    rw [step_imulr .q .rax (.reg .rax) (some 0x30#64) hLive4 rfl rfl]
    have hRip5 : s4.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 17 := by
      rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Cpu.readOperand, Cpu.getReg, Value.trunc_q, hRax4,
      Bool.false_eq_true, ↓reduceIte, imulPair_q_small _ hlt16,
      Value.writeView, hRip5, withdrawalStride]
  have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hLive4
  have hLoad5 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s5.mem := by
    rw [hs5]; exact hLoad4
  -- Step 5: mov 0x20(%rsi, %rax, 1), %rax at 17
  have hf17 : e.fetch s5 = some i17 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s5 17 i17 hLoad5 (by rw [hs5]) rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i17 s5 := ⟨_, rfl⟩
  have hRsi5 : s5.regs.get .rsi = addr a.withdrawals := by
    rw [hs5, regs_set_ne _ .rax .rsi (by decide), hs4, regs_set_ne _ .rax .rsi (by decide),
      hs3, hRegs2, hs1, regs_set_ne s0.regs .rax .rsi (by decide)]
    exact harg1
  have hRax5 : s5.regs.get .rax = BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride) := by
    rw [hs5]; exact regs_set_same _ .rax _
  have hEa17 : Ea.addr { base := some .rsi, index := some .rax, disp := 0x20#64 }
      s5 (s5.rip + BitVec.ofNat 64 5) =
      addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) := by
    simp only [Ea.addr, Ea.offset]
    rw [hRsi5, hRax5]
    have hfitL := fits_last_validator_index a m hWfit hPos
    unfold Fits at hfitL
    apply BitVec.eq_of_toNat_eq
    simp only [addr, Scale.toVal, Bool.false_eq_true, ite_false,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : a.withdrawals < 2 ^ 64 := by omega
    have h2 : (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64 := by omega
    have h4 : (32 : Nat) < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, (show BitVec.toNat (1 : BitVec 64) = 1 from rfl), Nat.mul_one,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride + 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8 < 2 ^ 64)]
    omega
  have hMem5 : s5.mem = s0.mem := by rw [hs5, hs4, hs3, hMem2]
  let lastValNat := lastValidatorIndex m a
  let lastVal := BitVec.ofNat 64 lastValNat
  have hlast_read : s5.mem.readSize .q
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8)) =
      lastVal := by
    rw [hMem5]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hadm.memory
      (fits_last_validator_index a m hWfit hPos)
  have hs6 : s6 = { s5 with
      regs := s5.regs.set .rax lastVal
      rip := e.base + BitVec.ofNat 64 22 } := by
    rw [hs6_raw]; dsimp only [i17]
    rw [step_mov_reg_mem .q .rax _ hLive5 rfl]
    have hRip6 : s5.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 22 := by
      rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa17, hlast_read, hRip6]
    simp [Value.writeView]
  have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
  have hLoad6 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s6.mem := by
    rw [hs6]; exact hLoad5
  have hRax6 : s6.regs.get .rax = lastVal := by rw [hs6]; exact regs_set_same _ .rax _
  -- Step 6: inc %rax at 22
  have hf22 : e.fetch s6 = some i22 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s6 22 i22 hLoad6 (by rw [hs6]) rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i22 s6 := ⟨_, rfl⟩
  let nextValNat := lastValNat + 1
  let nextVal := BitVec.ofNat 64 nextValNat
  have hinc_val : Flags.addResult .q lastVal 1#64 = nextVal := by
    simp only [Flags.addResult, Value.trunc_q, lastVal]
    have hltLast : lastValNat < 2 ^ 64 := Mem.u64At_lt m _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 lastValNat + 1#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltLast,
      show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
  have hs7 : s7 = { s6 with
      regs := s6.regs.set .rax nextVal
      flags := Flags.inc .q lastVal s6.flags
      rip := e.base + BitVec.ofNat 64 25 } := by
    rw [hs7_raw]; dsimp only [i22]
    rw [step_inc_reg .q .rax hLive6]
    have hRip7 : s6.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 25 := by
      rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc_q, hRax6, Value.writeView, hRip7]; rw [hinc_val]
  have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
  have hLoad7 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s7.mem := by
    rw [hs7]; exact hLoad6
  -- Step 7: jmp to mergeOff a.preset at 25
  have hf25 : e.fetch s7 = some (i25 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s7 25 (i25 a.preset) hLoad7 (by rw [hs7]) rfl
      (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (i25 a.preset) s7 := ⟨_, rfl⟩
  have hRip8_eq : s7.rip + 2#64 + (match a.preset with | .mainnet => 0x0d#64 | .minimal => 0x0b#64) =
      e.base + BitVec.ofNat 64 (mergeOff a.preset) := by
    cases a.preset <;> (rw [hs7, BitVec.add_assoc, BitVec.add_assoc]; rfl)
  have hCan8 : canonical (s7.rip + BitVec.ofNat 64 2 +
      (match a.preset with | .mainnet => 0x0d#64 | .minimal => 0x0b#64)) = true := by
    change canonical (s7.rip + 2#64 + _) = true
    rw [hRip8_eq]
    exact bytesLoaded_canonical_at hload0 (mergeOff a.preset)
      (by rw [hsz]; cases a.preset <;> decide)
  have hs8 : s8 = { s7 with rip := e.base + BitVec.ofNat 64 (mergeOff a.preset) } := by
    rw [hs8_raw]; dsimp only [i25]
    rw [step_jmp_rel _ (len := 2) hLive7 hCan8]
    change { s7 with rip := s7.rip + 2#64 + _ } = _
    rw [hRip8_eq]
  have hLive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hLive7
  have hMem8 : s8.mem = s0.mem := by rw [hs8, hs7, hs6, hMem5]
  have hRip8 : s8.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset) := by rw [hs8]
  have hDf8 : s8.flags.df = s0.flags.df := by
    rw [hs8, hs7, hs6, hs5, hs4, hs3]; simp only [Flags.inc, Flags.mulFlags, Flags.dec, Flags.fromResult]; rw [hDf2_raw, hs1]
  have hRdi8 : s8.regs.get .rdi = addr a.state := by
    rw [hs8, hs7, regs_set_ne _ .rax .rdi (by decide), hs6, regs_set_ne _ .rax .rdi (by decide),
      hs5, regs_set_ne _ .rax .rdi (by decide), hs4, regs_set_ne _ .rax .rdi (by decide),
      hs3, hRegs2, hs1, regs_set_ne s0.regs .rax .rdi (by decide)]
    exact harg0
  have hRsp8 : s8.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs8, hs7, regs_set_ne _ .rax .rsp (by decide), hs6, regs_set_ne _ .rax .rsp (by decide),
      hs5, regs_set_ne _ .rax .rsp (by decide), hs4, regs_set_ne _ .rax .rsp (by decide),
      hs3, hRegs2, hs1, regs_set_ne s0.regs .rax .rsp (by decide)]
  have hRax8 : s8.regs.get .rax = BitVec.ofNat 64 nextValNat := by
    rw [hs8, hs7, regs_set_same]
  have hCallee8 : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = s0.regs.get g := by
    intro g hg
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs8, hs7, regs_set_ne _ .rax g hne_rax.symm, hs6, regs_set_ne _ .rax g hne_rax.symm,
      hs5, regs_set_ne _ .rax g hne_rax.symm, hs4, regs_set_ne _ .rax g hne_rax.symm,
      hs3, hRegs2, hs1, regs_set_ne s0.regs .rax g hne_rax.symm]
  have hacc2 : accessOf i8 s2 = [] := by simp [accessOf, dataAccesses, i8]
  have hacc3 : accessOf i10 s3 = [] := by simp [accessOf, dataAccesses, i10, operandAccess]
  have hacc4 : accessOf i13 s4 = [] := by simp [accessOf, dataAccesses, i13, operandAccess]
  have hacc5 : accessOf i17 s5 =
      [⟨false, addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8), 8⟩] := by
    simp only [accessOf, dataAccesses, i17, operandAccess, hEa17, List.append_nil]; rfl
  have hacc6 : accessOf i22 s6 = [] := by simp [accessOf, dataAccesses, i22, operandAccess]
  have hacc7 : accessOf (i25 a.preset) s7 = [] := by simp [accessOf, dataAccesses, i25]
  have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs1, regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
  have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hRegs2, hrsp1]
  have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hrsp2]
  have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs4, regs_set_ne _ .rax .rsp (by decide), hrsp3]
  have hrsp5 : s5.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs5, regs_set_ne _ .rax .rsp (by decide), hrsp4]
  have hrsp6 : s6.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs6, regs_set_ne _ .rax .rsp (by decide), hrsp5]
  have hrsp7 : s7.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs7, regs_set_ne _ .rax .rsp (by decide), hrsp6]
  exact ⟨s3, s4, s5, s6, s7, s8, hs3_raw, hs4_raw, hs5_raw, hs6_raw, hs7_raw, hs8_raw,
    hLive3, hLive4, hLive5, hLive6, hLive7, hLive8,
    hf8, hf10, hf13, hf17, hf22, hf25,
    hMem8, hRip8, hDf8, hRdi8, hRsp8, hRax8, hCallee8,
    hacc2, hacc3, hacc4, hacc5, hacc6, hacc7,
    hrsp3, hrsp4, hrsp5, hrsp6, hrsp7⟩

private theorem eval_branch_full (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (_hSal : a.state % 8 = 0) (hSfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCntPos : 0 < validatorsCount m a)
    (_hWal : a.withdrawals % 8 = 0)
    (hWmax : listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset)
    (hWfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (htext : e.textSize = (forkPresetBytes a.preset a.fork).size)
    (hfetch : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base)
    (hsz : (forkPresetBytes a.preset a.fork).size = textSize a.preset)
    (hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem)
    (hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0)
    (harg0 : e.cpu.regs.get .rdi = addr a.state)
    (harg1 : e.cpu.regs.get .rsi = addr a.withdrawals)
    (hBndEq : e.bound = 8)
    (hf0 : e.fetch e.cpu = some i0)
    (s1 s2 : Cpu)
    (hs1_raw : s1 = X86.step i0 e.cpu)
    (hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (BitVec.ofNat 64 (listCount m a.withdrawals))
      rip := e.base + BitVec.ofNat 64 4 })
    (hLive1 : Live s1)
    (hLoad1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem)
    (hRax1 : s1.regs.get .rax = BitVec.ofNat 64 (listCount m a.withdrawals))
    (hf4 : e.fetch s1 = some (i4 a.preset))
    (hs2_raw : s2 = X86.step { op := Op.bin .cmp .q (.reg .rax) (.imm (BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset))), len := 4 } s1)
    (hLive2 : Live s2)
    (hMem2 : s2.mem = e.cpu.mem)
    (hRip2 : s2.rip = e.base + BitVec.ofNat 64 8)
    (hDf2_raw : s2.flags.df = s1.flags.df)
    (hLoad2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem)
    (hRegs2 : s2.regs = s1.regs)
    (hZf2 : s2.flags.zf = decide (listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset))
    (hacc0 : accessOf i0 e.cpu = [⟨false, addr (a.withdrawals + 16), 8⟩])
    (hacc1 : accessOf (i4 a.preset) s1 = [])
    (hsp0 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8)
    (hNoOvFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset → lastValidatorIndex m a + 1 < 2 ^ 64)
    (hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      (project e f trace).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 13 else 10) := by
  let s0 := e.cpu
  let cntVal := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hLive0 : Live s0 := hadm.live
  have hs0 : s0 = e.cpu := rfl
  have hacc0' : accessOf i0 s0 = [⟨false, addr (a.withdrawals + 16), 8⟩] := hacc0
  have hPos : 0 < listCount m a.withdrawals := by rw [hFull]; exact maxWithdrawals_pos a.preset
  have hNoOvPos : lastValidatorIndex m a + 1 < 2 ^ 64 := hNoOvFull hFull
  let lastValNat := lastValidatorIndex m a
  let nextValNat := lastValNat + 1
  obtain ⟨s3, s4, s5, s6, s7, s8, hs3_raw, hs4_raw, hs5_raw, hs6_raw, hs7_raw, hs8_raw,
      hLive3, hLive4, hLive5, hLive6, hLive7, hLive8,
      hf8, hf10, hf13, hf17, hf22, hf25,
      hMem8, hRip8, hDf8, hRdi8, hRsp8, hRax8, hCallee8,
      hacc2, hacc3, hacc4, hacc5, hacc6, hacc7,
      hrsp3, hrsp4, hrsp5, hrsp6, hrsp7⟩ :=
    runFull_s2_to_s8 e m a hadm _hSal hSfit hCntPos _hWal hWmax hWfit htext hfetch hsz hload0 hrip0
      harg0 harg1 hBndEq hf0 s1 s2 hs1_raw hs1 hLive1 hLoad1 hRax1 hf4 hs2_raw hLive2 hMem2 hRip2
      hDf2_raw hLoad2 hRegs2 hZf2 hacc0 hacc1 hsp0 hNoOvFull hFull
  obtain ⟨f, trM, hrunM, hclM, hRetM, hMemF, hRaxF, hreadsM, hwritesM, hcallsM, hstackM, hlenM⟩ :=
    runMerge e m a hadm hSfit hCntPos htext hfetch hload0 hBndEq s0 rfl hsp0 s8 nextValNat hLive8 hMem8 hRip8 hDf8 hRdi8 hRsp8 hRax8 hCallee8 hNoOvPos
  let pfx : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i4 a.preset), (s2.rip, i8), (s3.rip, i10), (s4.rip, i13),
     (s5.rip, i17), (s6.rip, i22), (s7.rip, i25 a.preset)]
  obtain ⟨tr, htr_eq⟩ : ∃ tr, tr = pfx ++ trM := ⟨_, rfl⟩
  have hrun : Run e.fetch e.cpu tr f := by
    rw [htr_eq]
    refine .step hLive0 hf0 ?_
    rw [← hs1_raw]; refine .step hLive1 hf4 ?_
    dsimp only [i4]; rw [← hs2_raw]; refine .step hLive2 hf8 ?_
    rw [← hs3_raw]; refine .step hLive3 hf10 ?_
    rw [← hs4_raw]; refine .step hLive4 hf13 ?_
    rw [← hs5_raw]; refine .step hLive5 hf17 ?_
    rw [← hs6_raw]; refine .step hLive6 hf22 ?_
    rw [← hs7_raw]; refine .step hLive7 hf25 ?_
    rw [← hs8_raw]; exact hrunM
  have hcl : closes 0 tr = true := by
    rw [htr_eq]
    simpa [pfx, closes, i0, i4, i8, i10, i13, i17, i22, i25, isReturn, isCall] using hclM
  have hobs_split : observe e.cpu (tr.map Prod.snd) =
      [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i10), (s4, i13),
       (s5, i17), (s6, i22), (s7, i25 a.preset)] ++ observe s8 (trM.map Prod.snd) := by
    rw [htr_eq]
    change observe s0 ([i0, i4 a.preset, i8, i10, i13, i17, i22, i25 a.preset] ++ trM.map Prod.snd) = _
    rw [List.cons_append, observe, ← hs1_raw,
        List.cons_append, observe]
    dsimp only [i4]
    rw [← hs2_raw,
        List.cons_append, observe, ← hs3_raw,
        List.cons_append, observe, ← hs4_raw,
        List.cons_append, observe, ← hs5_raw,
        List.cons_append, observe, ← hs6_raw,
        List.cons_append, observe, ← hs7_raw,
        List.cons_append, observe, ← hs8_raw,
        List.nil_append]
    rfl
  have hreads_eq : (project e f tr).reads =
      (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j =>
         addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
           BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j =>
         addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e false ((observe e.cpu (tr.map Prod.snd))) = _
    rw [hobs_split, dataBytes_append]
    have hpfxR : dataBytes e false
        [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i10), (s4, i13),
          (s5, i17), (s6, i22), (s7, i25 a.preset)] =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
             BitVec.ofNat 64 j)).filter (pubFilter e) := by
      rw [List.filter_append]
      simp [dataBytes, accessList, hacc0', hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7,
        DataAccess.addresses]; rfl
    rw [hpfxR, hreadsM, ← List.filter_append]
  have hwrites_eq : (project e f tr).writes =
      ((List.range 8).map fun j =>
        addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
          BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e true ((observe e.cpu (tr.map Prod.snd))) = _
    rw [hobs_split, dataBytes_append]
    have hpfxW : dataBytes e true
        [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i10), (s4, i13),
          (s5, i17), (s6, i22), (s7, i25 a.preset)] = [] := by
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0', hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7]
      simp
    rw [hpfxW, hwritesM, List.nil_append]
  have hcalls_eq : (project e f tr).calls = [] := by
    change calls e (observe e.cpu (tr.map Prod.snd)) = []
    rw [hobs_split, calls_append]
    have hpfxC : calls e [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i10), (s4, i13),
        (s5, i17), (s6, i22), (s7, i25 a.preset)] = [] := by
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rw [hpfxC, hcallsM, List.append_nil]
  have hstack_le : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8 := by
    rw [hobs_split]
    have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs1, regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
    have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hRegs2, hrsp1]
    exact stackUse_append_le e _ _ 8 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsp0
      · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hrsp1]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hrsp2]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hrsp3]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hrsp4]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 8; rw [hrsp5]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 8; rw [hrsp6]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 8; rw [hrsp7]; exact hsp0) hstackM
  refine ⟨f, tr, hrun, hcl, ?_, hRetM, ?_, hwrites_eq, hcalls_eq, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change (f.regs.get .rax).toNat = 0; rw [hRaxF]; rfl, ?_, ?_⟩
      · refine ⟨nextValNat % validatorsCount m a,
          expectedNextWithdrawalValidatorIndex_full hCntPos hFull hNoOvPos,
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos, ?_⟩
        change u64At f.mem.read (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
          nextValNat % validatorsCount m a
        unfold u64At
        rw [hMemF]
        change readLE (s0.mem.writeN
          (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
          (BitVec.ofNat 64 (nextValNat % validatorsCount m a)) 8).read
          (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 =
          nextValNat % validatorsCount m a
        rw [readLE_write8 _ _ _ (fits_next_idx a hSfit)]
        have hmod_lt : nextValNat % validatorsCount m a < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvPos
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
      · intro i _ hnot
        change f.mem.read (addr (a.state + i)) = m (addr (a.state + i))
        rw [hMemF]
        have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
            (addr (a.state + i)) := by
          intro hw
          unfold Within at hw
          have hfitS := fits_next_idx a hSfit; unfold Fits at hfitS
          have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSfit; omega
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw
          omega
        rw [writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hnotW, hs0, hadm.memory]
    · intro p hp
      rw [hwrites_eq] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact Or.inl (within_next_idx a hSfit j hj)
    · intro p hp
      rw [hreads_eq] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · exact Or.inl (Or.inr (within_count a m hWfit j hj))
      · exact Or.inl (Or.inr (within_last_validator_index a m hWfit hPos j hj))
      · exact Or.inl (Or.inl (within_validators_count a hSfit j hj))
    · intro p hnw _ _
      change f.mem.read p = m p
      rw [hMemF]
      have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 p := by
        intro hw; apply hnw
        show Within a.state (beaconStateMinBytes a.preset a.fork) p
        unfold Within at hw ⊢
        have := next_idx_offset_fits a.preset a.fork
        omega
      rw [writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hnotW, hs0, hadm.memory]
    · intro hst _; exact absurd (by simp [hRaxF] : (f.regs.get .rax).toNat = 0) hst
    · intro _; rfl
    · intro c hc; rw [hcalls_eq] at hc; cases hc
    · change stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8
      exact hstack_le
    · change tr.length ≤ 13
      have hpfx_len : pfx.length = 8 := rfl
      rw [htr_eq, List.length_append, hpfx_len, hlenM]
      decide
    · rfl
  · rw [hreads_eq]; simp only [hFull, ↓reduceIte]
  · change tr.length = if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 13 else 10
    simp only [hFull, ↓reduceIte]
    have hpfx_len : pfx.length = 8 := rfl
    rw [htr_eq, List.length_append, hpfx_len, hlenM]

private theorem eval_branch_sweep (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (_hSal : a.state % 8 = 0) (hSfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (hCntPos : 0 < validatorsCount m a)
    (_hWal : a.withdrawals % 8 = 0)
    (_hWmax : listCount m a.withdrawals ≤ maxWithdrawalsPerPayload a.preset)
    (hWfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (htext : e.textSize = (forkPresetBytes a.preset a.fork).size)
    (hfetch : e.fetch = fetchAt (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork) e.base)
    (hsz : (forkPresetBytes a.preset a.fork).size = textSize a.preset)
    (hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem)
    (_hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0)
    (harg0 : e.cpu.regs.get .rdi = addr a.state)
    (_harg1 : e.cpu.regs.get .rsi = addr a.withdrawals)
    (hBndEq : e.bound = 8)
    (hf0 : e.fetch e.cpu = some i0)
    (s1 s2 : Cpu)
    (hs1_raw : s1 = X86.step i0 e.cpu)
    (hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (BitVec.ofNat 64 (listCount m a.withdrawals))
      rip := e.base + BitVec.ofNat 64 4 })
    (hLive1 : Live s1)
    (_hLoad1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem)
    (_hRax1 : s1.regs.get .rax = BitVec.ofNat 64 (listCount m a.withdrawals))
    (hf4 : e.fetch s1 = some (i4 a.preset))
    (hs2_raw : s2 = X86.step { op := Op.bin .cmp .q (.reg .rax) (.imm (BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset))), len := 4 } s1)
    (hLive2 : Live s2)
    (hMem2 : s2.mem = e.cpu.mem)
    (hRip2 : s2.rip = e.base + BitVec.ofNat 64 8)
    (hDf2_raw : s2.flags.df = s1.flags.df)
    (hLoad2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem)
    (hRegs2 : s2.regs = s1.regs)
    (hZf2 : s2.flags.zf = decide (listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset))
    (hacc0 : accessOf i0 e.cpu = [⟨false, addr (a.withdrawals + 16), 8⟩])
    (hacc1 : accessOf (i4 a.preset) s1 = [])
    (hsp0 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8)
    (hNoOvSweep : listCount m a.withdrawals ≠ maxWithdrawalsPerPayload a.preset → nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64)
    (hFull : ¬listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      (project e f trace).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 13 else 10) := by
  let s0 := e.cpu
  let cntVal := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hLive0 : Live s0 := hadm.live
  have hs0 : s0 = e.cpu := rfl
  have hacc0' : accessOf i0 s0 = [⟨false, addr (a.withdrawals + 16), 8⟩] := hacc0
  have hNoOvSw : nextValidatorIndex m a + maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 :=
    hNoOvSweep hFull
  have hzf2_false : s2.flags.zf = false := by rw [hZf2]; exact decide_eq_false hFull
  -- Step 2: jne 0x11 (taken -> offset 27)
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s2 8 i8 hLoad2 hRip2 rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hCan27 : canonical (s2.rip + BitVec.ofNat 64 2 + 0x11#64) = true := by
    rw [hRip2, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    change canonical (e.base + BitVec.ofNat 64 27) = true
    exact bytesLoaded_canonical_at hload0 27 (by rw [hsz]; cases a.preset <;> decide)
  have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 27 } := by
    rw [hs3_raw]; dsimp only [i8]
    rw [step_jcc .ne 0x11#64 hLive2 (fun _ => hCan27)]
    have hcc : Cc.ne.eval s2.flags = true := by simp [Cc.eval, hzf2_false]
    have hRip3 : s2.rip + BitVec.ofNat 64 2 + 0x11#64 = e.base + BitVec.ofNat 64 27 := by
      rw [hRip2, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [hcc, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by
    rw [hs3]; exact hLoad2
  have hMem3 : s3.mem = s0.mem := by rw [hs3, hMem2]
  have hRdi3 : s3.regs.get .rdi = addr a.state := by
    rw [hs3, hRegs2, hs1, regs_set_ne s0.regs .rax .rdi (by decide)]
    exact harg0
  -- Step 3: mov off(%rdi), %rax at 27
  have hf27 : e.fetch s3 = some (i27 a.preset a.fork) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s3 27 (i27 a.preset a.fork) hLoad3 (by rw [hs3]) rfl
      (by rw [hsz]; cases a.preset <;> (simp only [i27, textSize]; decide))
  have hEa27 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalValidatorIndexOffset a.preset a.fork) }
      s3 (s3.rip + BitVec.ofNat 64 7) =
      addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) := by
    simp only [Ea.addr, Ea.offset]
    rw [hRdi3, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (nextWithdrawalValidatorIndexOffset a.preset a.fork)
      (by have := fits_next_idx a hSfit; unfold Fits at this; omega)
  let curValNat := nextValidatorIndex m a
  let curVal := BitVec.ofNat 64 curValNat
  have hcur_read : s3.mem.readSize .q
      (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork)) = curVal := by
    rw [hMem3]
    exact readSize_q_eq_ofNat_u64At s0.mem m _ hadm.memory (fits_next_idx a hSfit)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i27 a.preset a.fork) s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rax curVal
      rip := e.base + BitVec.ofNat 64 34 } := by
    rw [hs4_raw]; dsimp only [i27]
    rw [step_mov_reg_mem .q .rax _ hLive3 rfl]
    have hRip4 : s3.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 34 := by
      rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa27, hcur_read, hRip4]
    simp [Value.writeView]
  have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
  have hLoad4 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
    rw [hs4]; exact hLoad3
  have hRax4 : s4.regs.get .rax = curVal := by rw [hs4]; exact regs_set_same _ .rax _
  -- Step 4: add $MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP, %rax at 34
  have hf34 : e.fetch s4 = some (i34 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s4 34 (i34 a.preset) hLoad4 (by rw [hs4]) rfl
      (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (i34 a.preset) s4 := ⟨_, rfl⟩
  let nextValNat := curValNat + maxValidatorsPerWithdrawalsSweep a.preset
  have hStepAdd : ∀ (s : Cpu), s.ms = none →
      let s' := X86.step (i34 a.preset) s
      s'.ms = none ∧ s'.mem = s.mem ∧
      s'.rip = s.rip + BitVec.ofNat 64 (match a.preset with | .mainnet => 6 | .minimal => 4) ∧
      s'.flags.df = s.flags.df ∧
      s'.regs.get .rax = s.regs.get .rax + BitVec.ofNat 64 (maxValidatorsPerWithdrawalsSweep a.preset) ∧
      (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
    intro s hl
    cases a.preset
    · exact step_add_rax_imm s 0x4000#64 6 hl
    · exact step_add_rax_imm s 0x10#64 4 hl
  obtain ⟨hLive5, hMem5_raw, hRip5_raw, hDf5_raw, hRax5_raw, hReg5⟩ := hStepAdd s4 hLive4
  rw [← hs5_raw] at hLive5 hMem5_raw hRip5_raw hDf5_raw hRax5_raw hReg5
  have hMem5 : s5.mem = s0.mem := by rw [hMem5_raw, hs4, hMem3]
  have hRip5 : s5.rip = e.base + BitVec.ofNat 64 (mergeOff a.preset) := by
    rw [hRip5_raw, hs4, BitVec.add_assoc]
    cases a.preset <;> (rw [← BitVec.ofNat_add]; rfl)
  have hDf5 : s5.flags.df = s0.flags.df := by
    rw [hDf5_raw, hs4, hs3, hDf2_raw, hs1]
  have hRdi5 : s5.regs.get .rdi = addr a.state := by
    rw [hReg5 .rdi (by decide), hs4, regs_set_ne _ .rax .rdi (by decide), hRdi3]
  have hRsp5 : s5.regs.get .rsp = s0.regs.get .rsp := by
    rw [hReg5 .rsp (by decide), hs4, regs_set_ne _ .rax .rsp (by decide), hs3, hRegs2,
      hs1, regs_set_ne s0.regs .rax .rsp (by decide)]
  have hRax5 : s5.regs.get .rax = BitVec.ofNat 64 nextValNat := by
    rw [hRax5_raw, hRax4]
    apply BitVec.eq_of_toNat_eq
    have h1 : curValNat < 2 ^ 64 := Mem.u64At_lt m _
    have h2 : maxValidatorsPerWithdrawalsSweep a.preset < 2 ^ 64 := maxSweep_lt_2p64 a.preset
    simp only [curVal, nextValNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hCallee5 : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = s0.regs.get g := by
    intro g hg
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hReg5 g hne_rax, hs4, regs_set_ne _ .rax g hne_rax.symm, hs3, hRegs2,
      hs1, regs_set_ne s0.regs .rax g hne_rax.symm]
  obtain ⟨f, trM, hrunM, hclM, hRetM, hMemF, hRaxF, hreadsM, hwritesM, hcallsM, hstackM, hlenM⟩ :=
    runMerge e m a hadm hSfit hCntPos htext hfetch hload0 hBndEq s0 rfl hsp0 s5 nextValNat hLive5 hMem5 hRip5 hDf5 hRdi5 hRsp5 hRax5 hCallee5 hNoOvSw
  let pfx : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i4 a.preset), (s2.rip, i8), (s3.rip, i27 a.preset a.fork),
     (s4.rip, i34 a.preset)]
  let tr := pfx ++ trM
  have hrun : Run e.fetch e.cpu tr f := by
    refine .step hLive0 hf0 ?_
    rw [← hs1_raw]; refine .step hLive1 hf4 ?_
    dsimp only [i4]; rw [← hs2_raw]; refine .step hLive2 hf8 ?_
    rw [← hs3_raw]; refine .step hLive3 hf27 ?_
    rw [← hs4_raw]; refine .step hLive4 hf34 ?_
    rw [← hs5_raw]; exact hrunM
  have hcl : closes 0 tr = true := by
    cases hPre : a.preset <;>
      simpa [tr, pfx, hPre, closes, i0, i4, i8, i27, i34, isReturn, isCall] using hclM
  have hobs_split : observe e.cpu (tr.map Prod.snd) =
      [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i27 a.preset a.fork),
       (s4, i34 a.preset)] ++ observe s5 (trM.map Prod.snd) := by
    change observe s0 ([i0, i4 a.preset, i8, i27 a.preset a.fork, i34 a.preset] ++ trM.map Prod.snd) = _
    rw [List.cons_append, observe, ← hs1_raw,
        List.cons_append, observe]
    dsimp only [i4]
    rw [← hs2_raw,
        List.cons_append, observe, ← hs3_raw,
        List.cons_append, observe, ← hs4_raw,
        List.cons_append, observe, ← hs5_raw,
        List.nil_append]
    rfl
  have hacc2 : accessOf i8 s2 = [] := by simp [accessOf, dataAccesses, i8]
  have hacc3 : accessOf (i27 a.preset a.fork) s3 =
      [⟨false, addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork), 8⟩] := by
    simp only [accessOf, dataAccesses, i27, operandAccess, hEa27, List.append_nil]; rfl
  have hacc4 : accessOf (i34 a.preset) s4 = [] := by
    cases a.preset <;> simp [accessOf, dataAccesses, i34, operandAccess]
  have hreads_eq : (project e f tr).reads =
      (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j =>
         addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
           BitVec.ofNat 64 j) ++
       ((List.range 8).map fun j =>
         addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e false ((observe e.cpu (tr.map Prod.snd))) = _
    rw [hobs_split, dataBytes_append]
    have hpfxR : dataBytes e false
        [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i27 a.preset a.fork),
          (s4, i34 a.preset)] =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
             BitVec.ofNat 64 j)).filter (pubFilter e) := by
      rw [List.filter_append]
      simp [dataBytes, accessList, hacc0', hacc1, hacc2, hacc3, hacc4,
        DataAccess.addresses]; rfl
    rw [hpfxR, hreadsM, ← List.filter_append]
  have hwrites_eq : (project e f tr).writes =
      ((List.range 8).map fun j =>
        addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
          BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e true ((observe e.cpu (tr.map Prod.snd))) = _
    rw [hobs_split, dataBytes_append]
    have hpfxW : dataBytes e true
        [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i27 a.preset a.fork),
          (s4, i34 a.preset)] = [] := by
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0', hacc1, hacc2, hacc3, hacc4]
      simp
    rw [hpfxW, hwritesM, List.nil_append]
  have hcalls_eq : (project e f tr).calls = [] := by
    change calls e (observe e.cpu (tr.map Prod.snd)) = []
    rw [hobs_split, calls_append]
    have hpfxC : calls e [(s0, i0), (s1, i4 a.preset), (s2, i8), (s3, i27 a.preset a.fork),
        (s4, i34 a.preset)] = [] := by
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · cases a.preset <;> rfl)
    rw [hpfxC, hcallsM, List.append_nil]
  have hstack_le : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8 := by
    rw [hobs_split]
    have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs1, regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
    have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hRegs2, hrsp1]
    have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hrsp2]
    have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs4, regs_set_ne _ .rax .rsp (by decide), hrsp3]
    exact stackUse_append_le e _ _ 8 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hsp0
      · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hrsp1]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hrsp2]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hrsp3]; exact hsp0
      · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hrsp4]; exact hsp0) hstackM
  refine ⟨f, tr, hrun, hcl, ?_, hRetM, ?_, hwrites_eq, hcalls_eq, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change (f.regs.get .rax).toNat = 0; rw [hRaxF]; rfl, ?_, ?_⟩
      · refine ⟨nextValNat % validatorsCount m a,
          expectedNextWithdrawalValidatorIndex_sweep hCntPos hFull hNoOvSw,
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw, ?_⟩
        change u64At f.mem.read (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) =
          nextValNat % validatorsCount m a
        unfold u64At
        rw [hMemF]
        change readLE (s0.mem.writeN
          (addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork))
          (BitVec.ofNat 64 (nextValNat % validatorsCount m a)) 8).read
          (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 =
          nextValNat % validatorsCount m a
        rw [readLE_write8 _ _ _ (fits_next_idx a hSfit)]
        have hmod_lt : nextValNat % validatorsCount m a < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) hNoOvSw
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
      · intro i _ hnot
        change f.mem.read (addr (a.state + i)) = m (addr (a.state + i))
        rw [hMemF]
        have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8
            (addr (a.state + i)) := by
          intro hw
          unfold Within at hw
          have hfitS := fits_next_idx a hSfit; unfold Fits at hfitS
          have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSfit; omega
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw
          omega
        rw [writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hnotW, hs0, hadm.memory]
    · intro p hp
      rw [hwrites_eq] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact Or.inl (within_next_idx a hSfit j hj)
    · intro p hp
      rw [hreads_eq] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp.1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · exact Or.inl (Or.inr (within_count a m hWfit j hj))
      · exact Or.inl (Or.inl (within_next_idx a hSfit j hj))
      · exact Or.inl (Or.inl (within_validators_count a hSfit j hj))
    · intro p hnw _ _
      change f.mem.read p = m p
      rw [hMemF]
      have hnotW : ¬Within (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) 8 p := by
        intro hw; apply hnw
        show Within a.state (beaconStateMinBytes a.preset a.fork) p
        unfold Within at hw ⊢
        have := next_idx_offset_fits a.preset a.fork
        omega
      rw [writeSize_q_unchanged s0.mem _ _ (fits_next_idx a hSfit) _ hnotW, hs0, hadm.memory]
    · intro hst _; exact absurd (by simp [hRaxF] : (f.regs.get .rax).toNat = 0) hst
    · intro _; rfl
    · intro c hc; rw [hcalls_eq] at hc; cases hc
    · change stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8
      exact hstack_le
    · change tr.length ≤ 13
      have hpfx_len : pfx.length = 5 := rfl
      rw [show tr.length = pfx.length + trM.length from List.length_append, hpfx_len, hlenM]
      decide
    · rfl
  · rw [hreads_eq]; simp only [hFull, ↓reduceIte]
  · change tr.length = if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 13 else 10
    simp only [hFull, ↓reduceIte]
    have hpfx_len : pfx.length = 5 := rfl
    rw [show tr.length = pfx.length + trM.length from List.length_append, hpfx_len, hlenM]


private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then
           (List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + 8) +
               BitVec.ofNat 64 j
          else
           (List.range 8).map fun j =>
             addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
               BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      (project e f trace).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalValidatorIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps =
        (if listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset then 13 else 10) := by
  obtain ⟨_, _hSal, hSfit, hCntPos, _hWal, hWmax, hWfit, _hApart, hNoOvFull, hNoOvSweep⟩ := hent
  obtain ⟨v, hv, hpv, hfkv, htext, hfetch, hload, hentry, _hval⟩ := hvMatch
  have hbs : variantBytes v = forkPresetBytes a.preset a.fork := variantBytes_eq hv hpv hfkv
  have hinstr : instrAt v.preset (v.fork.getD .capella) = instrAt a.preset a.fork := by
    rw [hpv, hfkv]; rfl
  rw [hbs] at htext hfetch hload
  rw [hinstr] at hfetch
  have hsz : (forkPresetBytes a.preset a.fork).size = textSize a.preset :=
    forkPresetBytes_size a.preset a.fork
  have hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem := by
    rw [← hload]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have harg0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.withdrawals := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 1 (by simp [argsList])
  have hBndEq : e.bound = 8 := by rw [hbound]; rfl
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s0 0 i0 hload0 hrip0 rfl (by rw [hsz]; cases a.preset <;> decide)
  let cntVal := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hcnt_read : s0.mem.readSize .q (addr (a.withdrawals + 16)) = cntVal :=
    readSize_q_eq_ofNat_u64At s0.mem m (a.withdrawals + 16) hadm.memory (fits_count a m hWfit)
  -- Step 0: mov 0x10(%rsi), %rax at 0
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hEa0 : Ea.addr { base := some .rsi, disp := 0x10#64 } s0 (s0.rip + BitVec.ofNat 64 4) =
      addr (a.withdrawals + 16) := by
    simp only [Ea.addr, Ea.offset]
    dsimp only [s0]
    rw [harg1, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.withdrawals 16 (by have := fits_count a m hWfit; unfold Fits at this; omega)
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rax cntVal
      rip := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem .q .rax _ hLive0 rfl]
    have hRip1 : s0.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 4 := by
      rw [hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa0, hcnt_read, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem := by
    rw [hs1]; exact hload0
  have hRax1 : s1.regs.get .rax = cntVal := by
    rw [hs1]; exact regs_set_same s0.regs .rax cntVal
  -- Step 1: cmp $MAX_WITHDRAWALS_PER_PAYLOAD, %rax at 4
  have hf4 : e.fetch s1 = some (i4 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s1 4 (i4 a.preset) hLoad1 (by rw [hs1]) rfl (by rw [hsz]; cases a.preset <;> decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (i4 a.preset) s1 := ⟨_, rfl⟩
  dsimp only [i4] at hs2_raw
  obtain ⟨hLive2, hMem2_raw, hRip2_raw, hDf2_raw, hZf2_raw, hRegs2⟩ :=
    step_cmp_rax_imm s1 (BitVec.ofNat 64 (maxWithdrawalsPerPayload a.preset)) hLive1
  rw [← hs2_raw] at hLive2 hMem2_raw hRip2_raw hDf2_raw hZf2_raw hRegs2
  have hRip2 : s2.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hRip2_raw, hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMem2 : s2.mem = s0.mem := by rw [hMem2_raw, hs1]
  have hLoad2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem := by
    rw [hMem2]; exact hload0
  have hZf2 : s2.flags.zf = decide (listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset) := by
    rw [hZf2_raw, hRax1]
    have hltCnt : listCount m a.withdrawals < 2 ^ 64 := Mem.u64At_lt m _
    have hltMax : maxWithdrawalsPerPayload a.preset < 2 ^ 64 := maxWithdrawals_lt_2p64 a.preset
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simpa [cntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt, Nat.mod_eq_of_lt hltMax] using ht
    · intro h; simp [cntVal, h]
  have hacc0 : accessOf i0 s0 = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
    simp only [accessOf, dataAccesses, i0, operandAccess, hEa0, List.append_nil]; rfl
  have hacc1 : accessOf (i4 a.preset) s1 = [] := by
    simp [accessOf, dataAccesses, i4, operandAccess]
  have hsp0 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8 := by bv_omega
  -- Branch on listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
  by_cases hFull : listCount m a.withdrawals = maxWithdrawalsPerPayload a.preset
  · exact eval_branch_full e m a hadm _hSal hSfit hCntPos _hWal hWmax hWfit htext hfetch hsz hload0 hrip0
      harg0 harg1 hBndEq hf0 s1 s2 hs1_raw hs1 hLive1 hLoad1 hRax1 hf4 hs2_raw hLive2 hMem2 hRip2
      hDf2_raw hLoad2 hRegs2 hZf2 hacc0 hacc1 hsp0 hNoOvFull hFull
  · exact eval_branch_sweep e m a hadm _hSal hSfit hCntPos _hWal hWmax hWfit htext hfetch hsz hload0 hrip0
      harg0 harg1 hBndEq hf0 s1 s2 hs1_raw hs1 hLive1 hLoad1 hRax1 hf4 hs2_raw hLive2 hMem2 hRip2
      hDf2_raw hLoad2 hRegs2 hZf2 hacc0 hacc1 hsp0 hNoOvSweep hFull

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvMatch⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvMatch
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hv1⟩
    ⟨⟨hfix2, hadm2, hb2⟩, hv2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hv1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hv2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁' hcl₁' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂' hcl₂' hr₂ hc₂
  have hcnt_eq : listCount m₁ a.withdrawals = listCount m₂ a.withdrawals := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_count a m₁ hent1.2.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inr hw) (by dsimp [spec]; exact not_false)
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds₁, hrds₂, hcnt_eq, hpf]
  · rw [hwrs₁, hwrs₂, hpf]
  · rw [hstp₁, hstp₂, hcnt_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .capella, 0x100000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := (mkCodeMem base bytes2).write (addr (a.state + validatorsCountOffset .minimal)) 1#8
  let regs : Regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.withdrawals)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.state (beaconStateMinBytes a.preset a.fork) p ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes2.size }
  let e : Env :=
    { base := base
      textSize := bytes2.size
      fetch := fetchAt bytes2 (instrAt .minimal .capella) base
      loaded := bytesLoaded bytes2 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload0 : bytesLoaded bytes2 base (mkCodeMem base bytes2) :=
    mkCodeMem_bytesLoaded base bytes2 (by decide) (by decide)
  have hload : bytesLoaded bytes2 base mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hne : base + BitVec.ofNat 64 k.val ≠ addr (a.state + validatorsCountOffset .minimal) := by
      have hk : k.val < 57 := k.isLt
      intro heq
      have ht := congrArg BitVec.toNat heq
      have hb : base.toNat = 0x10000 := by decide
      have ha : (addr (a.state + validatorsCountOffset .minimal)).toNat = 0x101130 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), ha] at ht
      omega
    change ((mkCodeMem base bytes2).write (addr (a.state + validatorsCountOffset .minimal)) 1#8).read
      (base + BitVec.ofNat 64 k.val) = _
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact (hload0.2 k).2
  have hcnt0 : listCount mem.read a.withdrawals = 0 := by decide
  have hvcnt1 : validatorsCount mem.read a = 1 := by decide
  have hnext0 : nextValidatorIndex mem.read a = 0 := by decide
  have hv : ⟨none, .minimal, some .capella, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .capella, 2⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, rfl, himg⟩⟩⟩
  · refine ⟨rfl, by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalValidatorIndexOffset; decide,
      by rw [hvcnt1]; decide,
      by decide, by rw [hcnt0]; decide,
      by unfold Fits withdrawalsBytes a; rw [hcnt0]; decide,
      Or.inl (by unfold a beaconStateMinBytes nextWithdrawalValidatorIndexOffset; decide),
      fun h => by rw [hcnt0] at h; simp [maxWithdrawalsPerPayload, a] at h,
      fun _ => by rw [hnext0]; decide⟩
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
          have hr : mem.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 57
            bv_omega
          · change ¬(Within 0x100000 (beaconStateMinBytes .minimal .capella) p ∨
              Within 0x400000 (withdrawalsBytes mem.read a.withdrawals) p)
            rw [show withdrawalsBytes mem.read a.withdrawals = 24 from by
              unfold withdrawalsBytes; rw [hcnt0]; decide]
            unfold Within beaconStateMinBytes nextWithdrawalValidatorIndexOffset; bv_omega
          · change ¬Within 0x100000 (beaconStateMinBytes .minimal .capella) p
            unfold Within beaconStateMinBytes nextWithdrawalValidatorIndexOffset; bv_omega
        dataApart := fun p hp => by
          change Within 0x100000 (beaconStateMinBytes .minimal .capella) p at hp
          change ¬(p - 0x10000#64).toNat < 57
          unfold Within beaconStateMinBytes nextWithdrawalValidatorIndexOffset at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_update_next_withdrawal_validator_index
