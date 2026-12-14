import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternModels.X86_64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_get_max_effective_balanceImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_has_compounding_withdrawal_credential.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_max_effective_balance` (`<fork>.o`, electra..gloas × 2 presets).

Composes the pre-verified `Lantern.X86_64.lantern_has_compounding_withdrawal_credential`
contract across the `call rel32` at `+0xd`.
-/
namespace Lantern.X86_64.lantern_get_max_effective_balance

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_max_effective_balance
open Lantern.Reference
open Lantern.Reference.GetMaxEffectiveBalance
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetMaxEffectiveBalance.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetMaxEffectiveBalance.argsList a

def stepBound : Memory → Args → Nat := fun _ _ => 21

private abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev i04 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
private abbrev i08 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev i0d (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i12 : Instr := ⟨.mov .q (.reg .rax false) (.imm 0x773594000#64), 10⟩
private abbrev i1c : Instr := ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 0#64), 6⟩
private abbrev i22 : Instr := ⟨.jcc .e 10#64, 2⟩
private abbrev i24 : Instr := ⟨.mov .q (.reg .rax false) (.imm 0x1dcd6500000#64), 10⟩
private abbrev i2e : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp }), 4⟩
private abbrev i32 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private abbrev i35 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i37 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev i3b : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x08 => some i08
  | 0x0d => some (i0d disp)
  | 0x12 => some i12
  | 0x1c => some i1c
  | 0x22 => some i22
  | 0x24 => some i24
  | 0x2e => some i2e
  | 0x32 => some i32
  | 0x35 => some i35
  | 0x37 => some i37
  | 0x3b => some i3b
  | _    => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x34, 0x24, 0x48, 0x8d, 0x74, 0x24, 0x08] ++
  ByteArray.mk #[0xe8, UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00] ++
  ByteArray.mk #[0x48, 0x83, 0x7c, 0x24, 0x08, 0x00, 0x74, 0x0a] ++
  ByteArray.mk #[0x48, 0xb8, 0x00, 0x00, 0x50, 0xd6, 0xdc, 0x01, 0x00, 0x00] ++
  ByteArray.mk #[0x48, 0x8b, 0x34, 0x24, 0x48, 0x89, 0x06, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x18, 0xc3]

abbrev c2Bytes0 := Lantern.Models.X86_64.lantern_has_compounding_withdrawal_credential.bytes0
abbrev c2InstrAt0 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt0
abbrev c2Bytes1 := Lantern.Models.X86_64.lantern_has_compounding_withdrawal_credential.bytes1
abbrev c2LinkedBytes1 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.linkedBytes1
abbrev c2InstrAt1 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt1
abbrev c2CombinedFetch := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch
abbrev c3Bytes := Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
abbrev c3InstrAt := Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt

def combinedFetch (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase : Val) (calleeFetch : Cpu → Option Instr) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none => calleeFetch s

def fixEnv (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.textSize = bytes0.size ∧
  ∃ callee2Base callee3Base : Val,
    let disp := callee2Base - (e.base + 18#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.calleeName callee2Base = "lantern_has_compounding_withdrawal_credential" ∧
    (∀ p, (p - callee3Base).toNat < c3Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
    ((callee3Base = callee2Base + 6#64 - 22#64 ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes0.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - callee2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes0.size → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base
        (c2CombinedFetch c2Bytes0 c2InstrAt0 callee2Base callee3Base) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp) e.base mem ∧
        bytesLoaded c2Bytes0 callee2Base mem ∧
        bytesLoaded c3Bytes callee3Base mem)) ∨
     (let disp3 := callee3Base - (callee2Base + 9#64)
      disp3 = (disp3.setWidth 32).signExtend 64 ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes1.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - callee2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes1.size → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base
        (c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) callee2Base callee3Base) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp) e.base mem ∧
        bytesLoaded (c2LinkedBytes1 disp3) callee2Base mem ∧
        bytesLoaded c3Bytes callee3Base mem)))

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 60 := rfl
private theorem linkedBytes_size (d : Val) : (linkedBytes d).size = 60 := by simp [linkedBytes, ByteArray.size]
private theorem c2Bytes0_size : c2Bytes0.size = 6 := rfl
private theorem c2Bytes1_size : c2Bytes1.size = 9 := rfl
private theorem c2LinkedBytes1_size (d : Val) : (c2LinkedBytes1 d).size = 9 := rfl
private theorem c3Bytes_size : c3Bytes.size = 14 := rfl

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem run_append {f : Cpu → Option Instr} {a b c : Cpu} {t1 t2 : List (Val × Instr)} :
    Run f a t1 b → Run f b t2 c → Run f a (t1 ++ t2) c
  | .nil _, h2 => h2
  | .step hl hf h1, h2 => .step hl hf (run_append h1 h2)

private theorem instrAt_lt {d : Val} {n : Nat} {i : Instr} (h : instrAt d n = some i) :
    n < bytes0.size := by
  by_cases hlt : n < 60
  · rw [bytes0_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem c2InstrAt0_lt {n : Nat} {i : Instr} (h : c2InstrAt0 n = some i) : n < c2Bytes0.size := by
  by_cases hlt : n < 6
  · rw [c2Bytes0_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c2InstrAt0, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt0] at h

private theorem c2InstrAt1_lt {d : Val} {n : Nat} {i : Instr} (h : c2InstrAt1 d n = some i) :
    n < c2Bytes1.size := by
  by_cases hlt : n < 9
  · rw [c2Bytes1_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c2InstrAt1, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt1] at h

private theorem c3InstrAt_lt {n : Nat} {i : Instr} (h : c3InstrAt n = some i) : n < c3Bytes.size := by
  by_cases hlt : n < 14
  · rw [c3Bytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c3InstrAt, Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt] at h

private theorem fetchAt_callee_agree0
    (base c2Base c3Base d : Val)
    (hdisj02 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c2Base).toNat < c2Bytes0.size))
    (hdisj03 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base s = some i) :
    combinedFetch (linkedBytes d) (instrAt d) base
      (c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base) s = some i := by
  have hloc : (s.rip - c2Base).toNat < c2Bytes0.size ∨ (s.rip - c3Base).toNat < c3Bytes.size := by
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
    dsimp only at hf
    cases hi2 : c2InstrAt0 (s.rip - c2Base).toNat with
    | some ins => exact Or.inl (c2InstrAt0_lt hi2)
    | none =>
      rw [hi2] at hf; dsimp only at hf
      cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (s.rip - c3Base).toNat with
      | none => rw [hi3] at hf; cases hf
      | some ins => exact Or.inr (c3InstrAt_lt hi3)
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d).size) := by
    rw [linkedBytes_size]
    intro hc
    rcases hloc with h2 | h3
    · exact hdisj02 s.rip hc h2
    · exact hdisj03 s.rip hc h3
  have hcallerNone : fetchAt (linkedBytes d) (instrAt d) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size]; exact instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_callee_agree1
    (base c2Base c3Base d d3 : Val)
    (hdisj02 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c2Base).toNat < c2Bytes1.size))
    (hdisj03 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : c2CombinedFetch (c2LinkedBytes1 d3) (c2InstrAt1 d3) c2Base c3Base s = some i) :
    combinedFetch (linkedBytes d) (instrAt d) base
      (c2CombinedFetch (c2LinkedBytes1 d3) (c2InstrAt1 d3) c2Base c3Base) s = some i := by
  have hloc : (s.rip - c2Base).toNat < c2Bytes1.size ∨ (s.rip - c3Base).toNat < c3Bytes.size := by
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
    dsimp only at hf
    cases hi2 : c2InstrAt1 d3 (s.rip - c2Base).toNat with
    | some ins => exact Or.inl (c2InstrAt1_lt hi2)
    | none =>
      rw [hi2] at hf; dsimp only at hf
      cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (s.rip - c3Base).toNat with
      | none => rw [hi3] at hf; cases hf
      | some ins => exact Or.inr (c3InstrAt_lt hi3)
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d).size) := by
    rw [linkedBytes_size]
    intro hc
    rcases hloc with h2 | h3
    · exact hdisj02 s.rip hc h2
    · exact hdisj03 s.rip hc h3
  have hcallerNone : fetchAt (linkedBytes d) (instrAt d) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size]; exact instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

/-! ### Instruction Step Lemmas -/

private theorem step_sub_rsp (s : Cpu) (imm : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - imm ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q imm = imm := trunc_q imm
  have heq : X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) imm s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - imm))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (imm : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + imm ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q imm = imm := trunc_q imm
  have heq : X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) imm s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + imm))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rsp0 (s : Cpu) (src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp }) (.reg src false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rsi_rsp8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i08 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i08 s =
      (s.setReg .q .rsi (s.regs.get .rsp + 8#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_rax_imm (s : Cpu) (imm : Val) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg .rax false) (.imm imm), 10⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 10#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = imm ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q imm = imm := trunc_q imm
  have heq : X86.step ⟨.mov .q (.reg .rax false) (.imm imm), 10⟩ s =
      (s.setReg .q .rax imm).setRip (s.rip + 10#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_cmp_rsp8_zero (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i1c s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 6#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.mem.readSize .q (s.regs.get .rsp + 8#64) == 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 0#64 = 0#64 := trunc_q 0#64
  have heq : X86.step i1c s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 0#64 s.flags)).setRip
        (s.rip + 6#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hsub : Flags.subResult .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 0#64 =
      s.mem.readSize .q (s.regs.get .rsp + 8#64) := by
    simp [Flags.subResult]
  simp [Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult, hsub, Value.isZero]

private theorem step_jcc_e (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + 10#64) = true) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 + 10#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step i22 s = s.setRip (s.rip + 2#64 + 10#64) := by
      simp [X86.step, hstop, Cc.eval, hzf, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step i22 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem step_mov_load_rsp0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2e s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i2e s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_store_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i32 s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i32 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i35 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i35 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; change Value.trunc .d _ = 0#64; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i3b s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3b s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_add_rdi_48 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.regs.get .rdi = s.regs.get .rdi + 48#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 48#64 = 48#64 := trunc_q 48#64
  have heq : X86.step ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) 48#64 s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + 48#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jmp (.rel disp), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
    simp [X86.step, hstop, Cpu.setRipChecked, hcanon]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl⟩

private theorem c3_step_cmp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩ s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi)) (Value.trunc .b 2#64) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl⟩

private theorem c3_step_setcc (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.setcc .e (.reg .rax false), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.setcc .e (.reg .rax false), 3⟩ s =
      (s.setReg .b .rax (if s.flags.zf then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.writeOperand, Cc.eval]
    by_cases hzf : s.flags.zf <;> simp [hzf]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_⟩
  intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem c3_step_mov (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩ s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl⟩

/-! ### BitVec & Memory Helpers -/

private theorem val_sub_24_fits (rsp : Val) (hge : 32 ≤ rsp.toNat) : (rsp - 24#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_16_fits (rsp : Val) (hge : 32 ≤ rsp.toNat) : (rsp - 16#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_32_fits (rsp : Val) (hge : 32 ≤ rsp.toNat) : (rsp - 32#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_24_sub_8 (rsp : Val) : rsp - 24#64 - 8#64 = rsp - 32#64 := by bv_omega
private theorem val_sub_24_add_8 (rsp : Val) : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
private theorem val_sub_24_add_24 (rsp : Val) : rsp - 24#64 + 24#64 = rsp := by bv_omega
private theorem val_sub_32_add_8 (rsp : Val) : rsp - 32#64 + 8 = rsp - 24#64 := by bv_omega
private theorem val_sub_32_aligned (rsp : Val) (hal : rsp.toNat % 16 = 8) : (rsp - 32#64).toNat % 16 = 8 := by bv_omega
private theorem val_sub_32_stackFits (rsp : Val) (hge : 32 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    8 ≤ (rsp - 32#64).toNat + 8 ∧ (rsp - 32#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_32_add8_sub8 (rsp : Val) : rsp - 32#64 + 8 - BitVec.ofNat 64 8 = rsp - 32#64 := by bv_omega
private theorem val_sub_diff_40 (p rsp : Val) : p - (rsp + 8 - BitVec.ofNat 64 40) = p - (rsp - 32#64) := by bv_omega
private theorem val_sub_24_add_j (rsp : Val) (j : Nat) :
    rsp - 24#64 + BitVec.ofNat 64 j = rsp - 32#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
private theorem val_sub_16_add_j (rsp : Val) (j : Nat) :
    rsp - 16#64 + BitVec.ofNat 64 j = rsp - 32#64 + BitVec.ofNat 64 (16 + j) := by bv_omega
private theorem val_rsp_add_j (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j = rsp - 32#64 + BitVec.ofNat 64 (32 + j) := by bv_omega
private theorem val_rsp_diff_40 (rsp : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 32#64)).toNat = 40 := by bv_omega
private theorem val_rsp_diff_32 (rsp : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 24#64)).toNat = 32 := by bv_omega
private theorem val_rsp_diff_8 (rsp : Val) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - rsp).toNat = 8 := by bv_omega
private theorem val_c2_rel (c2 : Val) : c2 + 4#64 + BitVec.ofNat 64 2 + (-22#64) = c2 + 6#64 - 22#64 := by bv_omega
private theorem val_c2_disp3 (c2 c3 : Val) : c2 + 4#64 + BitVec.ofNat 64 5 + (c3 - (c2 + 9#64)) = c3 := by bv_omega

private theorem stack_of_within_sub16 (rsp p : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - 16#64).toNat 8 p) : (p - (rsp - 32#64)).toNat < 40 := by
  unfold Within at hw; bv_omega

private theorem stack_of_within_sub24 (rsp p : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - 24#64).toNat 8 p) : (p - (rsp - 32#64)).toNat < 40 := by
  unfold Within at hw; bv_omega

private theorem stack_of_within_sub32 (rsp p : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - 32#64).toNat 8 p) : (p - (rsp - 32#64)).toNat < 40 := by
  unfold Within at hw; bv_omega

private theorem within_sub32_of_stack8 (rsp p : Val) (_hge : 32 ≤ rsp.toNat)
    (hp : (p - (rsp - 32#64)).toNat < 8) : Within (rsp - 32#64).toNat 8 p := by
  unfold Within; bv_omega

private theorem not_within_sub16_of_sub32 (rsp p : Val) (_hge : 32 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hp : (p - (rsp - 32#64)).toNat < 8) : ¬Within (rsp - 16#64).toNat 8 p := by
  unfold Within; bv_omega

private theorem readSize_q_eq_of_bytes (m1 m2 : Mem) (base : Val)
    (h : ∀ j < 8, m1.read (base + BitVec.ofNat 64 j) = m2.read (base + BitVec.ofNat 64 j)) :
    m1.readSize .q base = m2.readSize .q base := by
  have hN : ∀ n (hn : n ≤ 8) (off : Nat) (hoff : off + n ≤ 8),
      m1.readN (base + BitVec.ofNat 64 off) n = m2.readN (base + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [Mem.readN]
    | succ n ih =>
      intro hn off hoff
      simp only [Mem.readN]
      have hadd : base + BitVec.ofNat 64 off + 1 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [h off (by omega), hadd, ih (by omega) (off + 1) (by omega)]
  simp only [Mem.readSize]
  have h8 := hN 8 (Nat.le_refl _) 0 (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h8

private theorem readN_writeN_outside_eq (mem : Mem) (v : Val) (outAddr : Nat)
    (hfitOut : Fits outAddr 8) (rsp : Val)
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (rsp + BitVec.ofNat 64 j)) :
    (mem.writeN (addr outAddr) v 8).readSize .q rsp = mem.readSize .q rsp :=
  readSize_q_eq_of_bytes _ _ rsp fun j hj =>
    writeN_read_outside_within mem v 8 outAddr hfitOut _ (hdisjStack j hj)

private theorem readSize_q_writeN_self (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have haddr : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
  apply BitVec.eq_of_toNat_eq
  rw [← haddr, readSize_q_u64At _ _ _ (fun _ => rfl) hfit]
  simp only [u64At]
  rw [readLE_write8 _ _ _ hfit]

private theorem readSize_q_of_holdsU64 (mem : Mem) (m : Memory) (a v : Nat)
    (hmem : ∀ p, mem.read p = m p) (hfit : Fits a 8) (h : HoldsU64 m a v) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At mem m a hmem hfit, h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]

private theorem addr_self (v : Val) : addr v.toNat = v := BitVec.eq_of_toNat_eq (by simp [addr])

private theorem filter_stack_addresses_nil (e : Env) (xs : List DataAccess)
    (h : ∀ d ∈ xs, ∀ j < d.bytes, stack e (d.address + BitVec.ofNat 64 j)) :
    (xs.flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨d, hd, hp_d⟩
  unfold DataAccess.addresses at hp_d
  rw [List.mem_map] at hp_d
  rcases hp_d with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  simp [h d hd j hj]

/-! ### Callee Trace Extraction (`PublicTrace`, `stackUse`, `calls`, `steps`) -/

private theorem compounding_trace_info {c2Base c3Base : Val} {c2Bytes : ByteArray}
    {c2InstrAt : Nat → Option Instr} {jmpLen : Nat} {jmpDisp : Val} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hc2Size : c2Bytes.size = 4 + jmpLen)
    (hc2Instr0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2Instr4 : c2InstrAt 4 = some ⟨.jmp (.rel jmpDisp), jmpLen⟩)
    (hc2InstrLt : ∀ n ins, c2InstrAt n = some ins → n < c2Bytes.size)
    (hc2Jmp : c2Base + 4#64 + BitVec.ofNat 64 jmpLen + jmpDisp = c3Base)
    (hdisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hload2 : bytesLoaded c2Bytes c2Base s.mem)
    (hload3 : bytesLoaded c3Bytes c3Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = c2Base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = 8 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let j0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
  let j1 : Instr := ⟨.jmp (.rel jmpDisp), jmpLen⟩
  let c3_0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let c3_2 : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩
  let c3_5 : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
  let c3_8 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
  let c3_11 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let c3_13 : Instr := ⟨.ret, 1⟩
  have hpc0 : s.rip = c2Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s = some j0 := by
    have h := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s 0 j0 hload2 hpc0 hc2Instr0 (by dsimp only [j0]; rw [hc2Size]; omega)
    simp [c2CombinedFetch, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch, h]
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step j0 s
    obtain ⟨hlive1, hmem1, hrip1, hrdi1, hother1⟩ := step_add_rdi_48 s hlive
    have hpc1 : s1.rip = c2Base + BitVec.ofNat 64 4 := by
      change (X86.step j0 s).rip = _; rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload2_1 : bytesLoaded c2Bytes c2Base s1.mem := by
      change bytesLoaded c2Bytes c2Base (X86.step j0 s).mem
      rw [show (X86.step j0 s).mem = s.mem from hmem1]; exact hload2
    have hload3_1 : bytesLoaded c3Bytes c3Base s1.mem := by
      change bytesLoaded c3Bytes c3Base (X86.step j0 s).mem
      rw [show (X86.step j0 s).mem = s.mem from hmem1]; exact hload3
    have hf1 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s1 = some j1 := by
      have h := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s1 4 j1 hload2_1 hpc1 hc2Instr4 (by dsimp only [j1]; rw [hc2Size]; omega)
      simp [c2CombinedFetch, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch, h]
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, j0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      have hcanon3 : canonical (s1.rip + BitVec.ofNat 64 jmpLen + jmpDisp) = true := by
        have ht : s1.rip + BitVec.ofNat 64 jmpLen + jmpDisp = c3Base := by
          rw [hpc1]; exact hc2Jmp
        have hc := bytesLoaded_canonical_at hload3_1 0 (by rw [c3Bytes_size]; omega)
        rw [show c3Base + BitVec.ofNat 64 0 = c3Base from BitVec.add_zero c3Base] at hc
        rw [ht]; exact hc
      let s2 := X86.step j1 s1
      obtain ⟨hlive2, hmem2, hrip2, hregs2⟩ := step_jmp_rel s1 jmpDisp jmpLen hlive1 hcanon3
      have hpc2 : s2.rip = c3Base + BitVec.ofNat 64 0 := by
        change (X86.step j1 s1).rip = _
        rw [hrip2, hpc1, BitVec.add_zero]; exact hc2Jmp
      have hload3_2 : bytesLoaded c3Bytes c3Base s2.mem := by
        change bytesLoaded c3Bytes c3Base (X86.step j1 s1).mem
        rw [show (X86.step j1 s1).mem = s1.mem from hmem2]; exact hload3_1
      have hrsi1 : s1.regs.get .rsi = addr outAddr := by
        change (X86.step j0 s).regs.get .rsi = _; rw [hother1 .rsi (by decide), hrsi]
      have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
        change (X86.step j0 s).regs.get .rsp = _; exact hother1 .rsp (by decide)
      have hrsi2 : s2.regs.get .rsi = addr outAddr := by
        change (X86.step j1 s1).regs.get .rsi = _; rw [hregs2, hrsi1]
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
        change (X86.step j1 s1).regs.get .rsp = _; rw [hregs2, hrsp1]
      have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi + 48#64 := by
        change (X86.step j1 s1).regs.get .rdi = _; rw [hregs2]; exact hrdi1
      have hc2AtC3 : ∀ (st : Cpu) (off : Nat), off < 14 → st.rip = c3Base + BitVec.ofNat 64 off →
          c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st =
            fetchAt c3Bytes c3InstrAt c3Base st := by
        intro st off hoff hst
        have hnc : ¬((st.rip - c2Base).toNat < c2Bytes.size) := by
          intro h2; apply hdisj23 st.rip h2
          rw [hst, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]
          exact hoff
        have hnone : fetchAt c2Bytes c2InstrAt c2Base st = none := by
          unfold fetchAt; dsimp only
          cases hi : c2InstrAt (st.rip - c2Base).toNat with
          | none => rfl
          | some ins => exact absurd (hc2InstrLt _ _ hi) hnc
        simp [c2CombinedFetch, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch, hnone]
      have hf2 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s2 = some c3_0 := by
        rw [hc2AtC3 s2 0 (by omega) hpc2]
        exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s2 0 c3_0 hload3_2 hpc2 rfl (by decide)
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, isReturn, isCall, j0, j1] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step c3_0 s2
        have hstep3 : s3.ms = none ∧ s3.mem = s2.mem ∧ s3.rip = s2.rip + 2#64 ∧
            s3.regs.get .rax = 0#64 ∧ ∀ g, g ≠ .rax → s3.regs.get g = s2.regs.get g := by
          obtain ⟨a1, a2, a3, _, a5, a6⟩ := step_xor_eax s2 hlive2
          exact ⟨a1, a2, a3, a5, a6⟩
        obtain ⟨hlive3, hmem3, hrip3, _, hother3⟩ := hstep3
        have hpc3 : s3.rip = c3Base + BitVec.ofNat 64 2 := by
          rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hload3_3 : bytesLoaded c3Bytes c3Base s3.mem := by rw [hmem3]; exact hload3_2
        have hf3 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s3 = some c3_2 := by
          rw [hc2AtC3 s3 2 (by omega) hpc3]
          exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s3 2 c3_2 hload3_3 hpc3 rfl (by decide)
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, isReturn, isCall, j0, j1, c3_0] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step c3_2 s3
          obtain ⟨hlive4, hmem4, hrip4, hregs4⟩ := c3_step_cmp s3 hlive3
          have hpc4 : s4.rip = c3Base + BitVec.ofNat 64 5 := by
            change (X86.step c3_2 s3).rip = _; rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hload3_4 : bytesLoaded c3Bytes c3Base s4.mem := by
            change bytesLoaded c3Bytes c3Base (X86.step c3_2 s3).mem; rw [hmem4]; exact hload3_3
          have hf4 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s4 = some c3_5 := by
            rw [hc2AtC3 s4 5 (by omega) hpc4]
            exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s4 5 c3_5 hload3_4 hpc4 rfl (by decide)
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, isReturn, isCall, j0, j1, c3_0, c3_2] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step c3_5 s4
            obtain ⟨hlive5, hmem5, hrip5, hother5⟩ := c3_step_setcc s4 hlive4
            have hpc5 : s5.rip = c3Base + BitVec.ofNat 64 8 := by
              change (X86.step c3_5 s4).rip = _; rw [hrip5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by
              change bytesLoaded c3Bytes c3Base (X86.step c3_5 s4).mem; rw [hmem5]; exact hload3_4
            have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi + 48#64 := by
              rw [hother3 .rdi (by decide), hrdi2]
            have hrsi3 : s3.regs.get .rsi = addr outAddr := by
              rw [hother3 .rsi (by decide), hrsi2]
            have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
              rw [hother3 .rsp (by decide), hrsp2]
            have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_2 s3).regs.get .rsp = _; rw [hregs4, hrsp3]
            have hrsi4 : s4.regs.get .rsi = addr outAddr := by
              change (X86.step c3_2 s3).regs.get .rsi = _; rw [hregs4, hrsi3]
            have hrsi5 : s5.regs.get .rsi = addr outAddr := by
              change (X86.step c3_5 s4).regs.get .rsi = _; rw [hother5 .rsi (by decide), hrsi4]
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_5 s4).regs.get .rsp = _; rw [hother5 .rsp (by decide), hrsp4]
            have hf5 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s5 = some c3_8 := by
              rw [hc2AtC3 s5 8 (by omega) hpc5]
              exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s5 8 c3_8 hload3_5 hpc5 rfl (by decide)
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, isReturn, isCall, j0, j1, c3_0, c3_2, c3_5] at hcl
            · rw [hf5] at hf5'; cases hf5'
              let s6 := X86.step c3_8 s5
              obtain ⟨hlive6, hmem6, hrip6, hregs6⟩ := c3_step_mov s5 hlive5
              have hpc6 : s6.rip = c3Base + BitVec.ofNat 64 11 := by
                change (X86.step c3_8 s5).rip = _; rw [hrip6, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
              have hmem6_eq : s6.mem = s.mem.writeN (addr outAddr) (s5.regs.get .rax) 8 := by
                change (X86.step c3_8 s5).mem = _
                have hs2m : s2.mem = s.mem := by
                  change (X86.step j1 s1).mem = _; rw [hmem2]; exact hmem1
                have hs5m : s5.mem = s.mem := by
                  change (X86.step c3_5 s4).mem = _; rw [hmem5]
                  change (X86.step c3_2 s3).mem = _; rw [hmem4, hmem3, hs2m]
                rw [hmem6, hs5m, hrsi5]
              have hload3_6 : bytesLoaded c3Bytes c3Base s6.mem := by
                refine ⟨hload3.1, fun k => ⟨(hload3.2 k).1, ?_⟩⟩
                rw [hmem6_eq, writeN_read_outside_within _ _ 8 outAddr hfitOut _ (hdisjOut k.val k.isLt)]
                exact (hload3.2 k).2
              have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
                change (X86.step c3_8 s5).regs.get .rsp = _; rw [hregs6, hrsp5]
              have hf6 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s6 = some c3_11 := by
                rw [hc2AtC3 s6 11 (by omega) hpc6]
                exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s6 11 c3_11 hload3_6 hpc6 rfl (by decide)
              rcases hrun6 with _ | ⟨_, hf6', hrun7⟩
              · simp [closes, isReturn, isCall, j0, j1, c3_0, c3_2, c3_5, c3_8] at hcl
              · rw [hf6] at hf6'; cases hf6'
                let s7 := X86.step c3_11 s6
                have hstep7 : s7.ms = none ∧ s7.mem = s6.mem ∧ s7.rip = s6.rip + 2#64 ∧
                    s7.regs.get .rax = 0#64 ∧ ∀ g, g ≠ .rax → s7.regs.get g = s6.regs.get g := by
                  obtain ⟨a1, a2, a3, _, a5, a6⟩ := step_xor_eax s6 hlive6
                  exact ⟨a1, a2, a3, a5, a6⟩
                obtain ⟨hlive7, hmem7, hrip7, _, hother7⟩ := hstep7
                have hpc7 : s7.rip = c3Base + BitVec.ofNat 64 13 := by
                  rw [hrip7, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
                have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem := by rw [hmem7]; exact hload3_6
                have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp := by
                  rw [hother7 .rsp (by decide), hrsp6]
                have hcanon7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
                  rw [hmem7, hmem6_eq, hrsp7, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
                  exact hcanonRet
                have hf7 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s7 = some c3_13 := by
                  rw [hc2AtC3 s7 13 (by omega) hpc7]
                  exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s7 13 c3_13 hload3_7 hpc7 rfl (by decide)
                rcases hrun7 with _ | ⟨_, hf7', hrun8⟩
                · simp [closes, isReturn, isCall, j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11] at hcl
                · rw [hf7] at hf7'; cases hf7'
                  rcases hrun8 with _ | ⟨_, _, hrun9⟩
                  · have hstep8 : (X86.step c3_13 s7).ms = none := (step_ret s7 hlive7 hcanon7).1
                    have hobs_eq : observe s [j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13] =
                        [(s, j0), (s1, j1), (s2, c3_0), (s3, c3_2), (s4, c3_5), (s5, c3_8), (s6, c3_11), (s7, c3_13)] := rfl
                    refine ⟨hstep8, rfl, ?_, ?_, ?_, ?_⟩
                    · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil]
                      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                        j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13, hrdi3, hrsp7, BitVec.add_zero]
                    · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil]
                      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                        j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13, hrsi5, hrsi, BitVec.add_zero]
                    · intro x hx
                      simp only [List.map_cons, List.map_nil] at hx
                      rw [hobs_eq] at hx
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                    · intro x hx
                      simp only [List.map_cons, List.map_nil] at hx
                      rw [hobs_eq] at hx
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · rfl
                      · exact hrsp1
                      · exact hrsp2
                      · exact hrsp3
                      · exact hrsp4
                      · exact hrsp5
                      · exact hrsp6
                      · exact hrsp7
                  · simp [closes, isReturn, isCall, j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13] at hcl

/-! ### Main Evaluation Theorem (`eval_fn`) -/

set_option maxHeartbeats 600000 in
private theorem eval_fn (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) ∧
      (project e f trace).writes =
        ((List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      (project e f trace).calls = ["lantern_has_compounding_withdrawal_credential"] ∧
      (project e f trace).steps =
        if Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩
        then 21 else 20 := by
  rcases hfix with ⟨hentryOff, _, hText, c2Base, c3Base, hdisp32, hC2Name, hC3Auth, hDisj03, hVar⟩
  have hrsp0_ge : 32 ≤ (e.cpu.regs.get .rsp).toNat := by
    have h1 := hadm.stackFits.1
    rw [hbound] at h1
    change 40 ≤ (e.cpu.regs.get .rsp).toNat + 8 at h1
    omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by
    have h2 := hadm.stackFits.2; omega
  have hb40 : e.bound = 40 := by rw [hbound]; rfl
  have hstackIn : ∀ off < 40, stack e (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    unfold stack stackLow
    rw [hb40, val_sub_diff_40]
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    exact hoff
  have hstack_no_read : ∀ p, stack e p → ¬spec.readable m a p := fun p hp => (hadm.stackApart p hp).2.1
  have hstack_no_write : ∀ p, stack e p → ¬spec.writable m a p := fun p hp => (hadm.stackApart p hp).2.2
  have hstack_no_code : ∀ p, stack e p → ¬code e p := fun p hp => (hadm.stackApart p hp).1
  have hstack_no_c3 : ∀ p, stack e p → ¬((p - c3Base).toNat < c3Bytes.size) := by
    intro p hp hc3
    exact (hC3Auth p hc3).2.2 (hadm.stackPerm p hp).2
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentryOff]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.validator := by
    have h := hadm.argValues 0 (by simp [argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList])
    simpa [argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList, sysvArgRegs] using h
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList])
    simpa [argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList, sysvArgRegs] using h
  let disp := c2Base - (e.base + 18#64)
  -- Variant-independent extraction of caller bytes, fetch, and callee execution
  have hPre :
      ∃ (s4 fc2 : Cpu) (trC2 : List (Val × Instr)),
        e.fetch e.cpu = some i00 ∧
        let s1 := X86.step i00 e.cpu
        e.fetch s1 = some i04 ∧
        let s2 := X86.step i04 s1
        e.fetch s2 = some i08 ∧
        let s3 := X86.step i08 s2
        e.fetch s3 = some (i0d disp) ∧
        s4 = X86.step (i0d disp) s3 ∧
        Run e.fetch s4 trC2 fc2 ∧
        closes 0 trC2 = true ∧
        trC2.length = 8 ∧
        bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
        bytesLoaded (linkedBytes disp) e.base fc2.mem ∧
        fc2.ms = none ∧
        fc2.rip = e.base + 18#64 ∧
        fc2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        fc2.flags.df = false ∧
        (∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g) ∧
        HoldsU64 fc2.mem.read (e.cpu.regs.get .rsp - 16#64).toNat
          (if Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩
           then 1 else 0) ∧
        (∀ p, ¬Within (e.cpu.regs.get .rsp - 16#64).toNat 8 p →
            ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p →
            fc2.mem.read p = s3.mem.read p) ∧
        (accessList (observe s4 (trC2.map Prod.snd))).filter (·.write == false) =
          [⟨false, s4.regs.get .rdi + 48#64, 1⟩, ⟨false, s4.regs.get .rsp, 8⟩] ∧
        (accessList (observe s4 (trC2.map Prod.snd))).filter (·.write == true) =
          [⟨true, s4.regs.get .rsi, 8⟩] ∧
        (∀ x ∈ observe s4 (trC2.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe s4 (trC2.map Prod.snd), x.1.regs.get .rsp = s4.regs.get .rsp) ∧
        s1.ms = none ∧ s2.ms = none ∧ s3.ms = none ∧
        s1.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s3.rip = e.base + BitVec.ofNat 64 13 ∧
        s4.regs.get .rdi = addr a.validator ∧
        s4.regs.get .rsi = e.cpu.regs.get .rsp - 16#64 ∧
        s4.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 ∧
        s3.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 24#64) (addr a.out) 8 := by
    have hPreCommon :
        ∀ (c2Auth : ∀ p, (p - c2Base).toNat < c2Bytes0.size → True)
          (c2Fetch : Cpu → Option Instr), True := fun _ _ => trivial
    -- Prove pre-call steps once given hload_caller and hfetch_caller
    have hCallerSteps :
        ∀ (hloadCaller : bytesLoaded (linkedBytes disp) e.base e.cpu.mem)
          (hfetchCaller : ∀ s i, fetchAt (linkedBytes disp) (instrAt disp) e.base s = some i → e.fetch s = some i)
          (hcanonC2 : canonical c2Base = true),
        e.fetch e.cpu = some i00 ∧
        let s1 := X86.step i00 e.cpu
        e.fetch s1 = some i04 ∧
        let s2 := X86.step i04 s1
        e.fetch s2 = some i08 ∧
        let s3 := X86.step i08 s2
        e.fetch s3 = some (i0d disp) ∧
        let s4 := X86.step (i0d disp) s3
        s1.ms = none ∧ s2.ms = none ∧ s3.ms = none ∧ s4.ms = none ∧
        s1.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 ∧
        s3.rip = e.base + BitVec.ofNat 64 13 ∧
        s4.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 ∧
        s4.regs.get .rdi = addr a.validator ∧
        s4.regs.get .rsi = e.cpu.regs.get .rsp - 16#64 ∧
        s4.rip = c2Base ∧
        s4.flags.df = e.cpu.flags.df ∧
        (∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g) ∧
        s3.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 24#64) (addr a.out) 8 ∧
        s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 32#64) (e.base + 18#64) 8 ∧
        bytesLoaded (linkedBytes disp) e.base s4.mem := by
      intro hloadCaller hfetchCaller hcanonC2
      have hf0 : e.fetch e.cpu = some i00 :=
        hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base e.cpu 0 i00 hloadCaller hpc0 rfl (by rw [linkedBytes_size]; decide))
      let s1 := X86.step i00 e.cpu
      obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp e.cpu 24#64 4 hadm.live
      have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
        change (X86.step i00 e.cpu).rip = _; rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hload1 : bytesLoaded (linkedBytes disp) e.base s1.mem := by
        change bytesLoaded _ _ (X86.step i00 e.cpu).mem; rw [hmem1]; exact hloadCaller
      have hf1 : e.fetch s1 = some i04 :=
        hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base s1 4 i04 hload1 hpc1 rfl (by rw [linkedBytes_size]; decide))
      let s2 := X86.step i04 s1
      obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_mov_store_rsp0 s1 .rsi 4 hlive1
      have hpc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by
        change (X86.step i04 s1).rip = _; rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs1_rsi : s1.regs.get .rsi = addr a.out := by
        change (X86.step i00 e.cpu).regs.get .rsi = _; rw [hother1 .rsi (by decide), hrsi0]
      have hs1_rdi : s1.regs.get .rdi = addr a.validator := by
        change (X86.step i00 e.cpu).regs.get .rdi = _; rw [hother1 .rdi (by decide), hrdi0]
      have hs2_mem : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 24#64) (addr a.out) 8 := by
        change (X86.step i04 s1).mem = _
        rw [hmem2, hmem1, hrsp1, hs1_rsi]
      have hload2 : bytesLoaded (linkedBytes disp) e.base s2.mem := by
        refine ⟨hloadCaller.1, fun k => ⟨(hloadCaller.2 k).1, ?_⟩⟩
        rw [hs2_mem]
        have hdisj : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := by
          intro hw
          have hst : stack e (e.base + BitVec.ofNat 64 k.val) := by
            have hk : (e.base + BitVec.ofNat 64 k.val - (e.cpu.regs.get .rsp - 24#64)).toNat < 8 := by
              unfold Within at hw
              rw [BitVec.toNat_sub]
              have hle : (e.cpu.regs.get .rsp - 24#64).toNat ≤ (e.base + BitVec.ofNat 64 k.val).toNat := hw.1
              have hlt : (e.base + BitVec.ofNat 64 k.val).toNat < (e.cpu.regs.get .rsp - 24#64).toNat + 8 := hw.2
              bv_omega
            unfold stack stackLow; rw [hb40, val_sub_diff_40]
            have := val_sub_diff_40 (e.base + BitVec.ofNat 64 k.val) (e.cpu.regs.get .rsp)
            have : (e.base + BitVec.ofNat 64 k.val - (e.cpu.regs.get .rsp - 32#64)).toNat < 40 := by bv_omega
            exact this
          exact hstack_no_code _ hst (by
            change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
            have hkl : k.val < 60 := by simpa [linkedBytes_size] using k.isLt
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
            exact hkl)
        rw [← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hdisj]
        exact (hloadCaller.2 k).2
      have hf2 : e.fetch s2 = some i08 :=
        hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base s2 8 i08 hload2 hpc2 rfl (by rw [linkedBytes_size]; decide))
      let s3 := X86.step i08 s2
      obtain ⟨hlive3, hmem3, hrip3, hdf3, hrsi3, hother3⟩ := step_lea_rsi_rsp8 s2 hlive2
      have hpc3 : s3.rip = e.base + BitVec.ofNat 64 13 := by
        change (X86.step i08 s2).rip = _; rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs3_mem : s3.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 24#64) (addr a.out) 8 := by
        change (X86.step i08 s2).mem = _; rw [hmem3]; exact hs2_mem
      have hload3 : bytesLoaded (linkedBytes disp) e.base s3.mem := by
        change bytesLoaded _ _ (X86.step i08 s2).mem; rw [hmem3]; exact hload2
      have hf3 : e.fetch s3 = some (i0d disp) :=
        hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base s3 13 (i0d disp) hload3 hpc3 rfl (by rw [linkedBytes_size]; simp))
      have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
        change (X86.step i08 s2).regs.get .rsp = _
        rw [hother3 .rsp (by decide), hregs2, hrsp1]
      have hs3_rsi : s3.regs.get .rsi = e.cpu.regs.get .rsp - 16#64 := by
        change (X86.step i08 s2).regs.get .rsi = _
        rw [hrsi3, hregs2, hrsp1, val_sub_24_add_8]
      have hs3_rdi : s3.regs.get .rdi = addr a.validator := by
        change (X86.step i08 s2).regs.get .rdi = _
        rw [hother3 .rdi (by decide), hregs2, hs1_rdi]
      have hrip_c2 : s3.rip + 5#64 + disp = c2Base := by
        rw [hpc3]
        change e.base + BitVec.ofNat 64 13 + 5#64 + (c2Base - (e.base + 18#64)) = c2Base
        bv_omega
      have hcanon_call : canonical (s3.rip + 5#64 + disp) = true := by rw [hrip_c2]; exact hcanonC2
      let s4 := X86.step (i0d disp) s3
      obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsp4, hother4⟩ := step_call_rel s3 disp hlive3 hcanon_call
      have hs4_mem : s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 32#64) (e.base + 18#64) 8 := by
        change (X86.step (i0d disp) s3).mem = _
        rw [hmem4, hs3_rsp, val_sub_24_sub_8, hpc3]
        congr 1; bv_omega
      have hload4 : bytesLoaded (linkedBytes disp) e.base s4.mem := by
        refine ⟨hloadCaller.1, fun k => ⟨(hloadCaller.2 k).1, ?_⟩⟩
        rw [hs4_mem]
        have hdisj : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := by
          intro hw
          have hst : stack e (e.base + BitVec.ofNat 64 k.val) := by
            unfold stack stackLow; rw [hb40, val_sub_diff_40]
            unfold Within at hw
            have : (e.base + BitVec.ofNat 64 k.val - (e.cpu.regs.get .rsp - 32#64)).toNat < 40 := by bv_omega
            exact this
          exact hstack_no_code _ hst (by
            change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
            have hkl : k.val < 60 := by simpa [linkedBytes_size] using k.isLt
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
            exact hkl)
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hdisj]
        exact (hload3.2 k).2
      refine ⟨hf0, hf1, hf2, hf3, hlive1, hlive2, hlive3, hlive4, hrsp1, ?_, hs3_rsp, hpc3, ?_, ?_, ?_, ?_, ?_, ?_, hs3_mem, hs4_mem, hload4⟩
      · change (X86.step i04 s1).regs.get .rsp = _; rw [hregs2, hrsp1]
      · change (X86.step (i0d disp) s3).regs.get .rsp = _; rw [hrsp4, hs3_rsp, val_sub_24_sub_8]
      · change (X86.step (i0d disp) s3).regs.get .rdi = _; rw [hother4 .rdi (by decide), hs3_rdi]
      · change (X86.step (i0d disp) s3).regs.get .rsi = _; rw [hother4 .rsi (by decide), hs3_rsi]
      · exact hrip4.trans hrip_c2
      · change (X86.step (i0d disp) s3).flags.df = _; rw [hdf4, hdf3, hdf2, hdf1]
      · intro g hg
        have hne1 : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne2 : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
        change (X86.step (i0d disp) s3).regs.get g = _
        rw [hother4 g hne1]
        change (X86.step i08 s2).regs.get g = _
        rw [hother3 g hne2]
        change (X86.step i04 s1).regs.get g = _
        rw [hregs2]
        exact hother1 g hne1
    -- Now split on the two callee variants of `lantern_has_compounding_withdrawal_credential`
    rcases hVar with ⟨hc3_rel, hC2Auth, hDisj02, hDisj23, hFetch, hLoad⟩ |
                     ⟨hdisp3, hC2Auth, hDisj02, hDisj23, hFetch, hLoad⟩
    · -- Variant 0: Linux ELF 6B callee (`bytes0`)
      have hloadInit : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
          bytesLoaded c2Bytes0 c2Base e.cpu.mem ∧
          bytesLoaded c3Bytes c3Base e.cpu.mem := by
        simpa [hLoad] using hadm.loaded
      have hfetchCaller : ∀ s i, fetchAt (linkedBytes disp) (instrAt disp) e.base s = some i → e.fetch s = some i := by
        intro s i hf; rw [hFetch]; unfold combinedFetch; rw [hf]
      have hcanonC2 : canonical c2Base = true := by
        have hc := bytesLoaded_canonical_at hloadInit.2.1 0 (by rw [c2Bytes0_size]; omega)
        simpa using hc
      obtain ⟨hf0, hf1, hf2, hf3, hlive1, hlive2, hlive3, hlive4,
        hs1_rsp, hs2_rsp, hs3_rsp, hpc3, hs4_rsp, hs4_rdi, hs4_rsi, hs4_rip, hs4_df, hs4_saved,
        hs3_mem, hs4_mem, hload4⟩ := hCallerSteps hloadInit.1 hfetchCaller hcanonC2
      let s1 := X86.step i00 e.cpu
      let s2 := X86.step i04 s1
      let s3 := X86.step i08 s2
      let s4 := X86.step (i0d disp) s3
      have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes0.size) := by
        intro p hp hc2; exact (hC2Auth p hc2).2.2 (hadm.stackPerm p hp).2
      have hC2Loaded4 : bytesLoaded c2Bytes0 c2Base s4.mem := by
        refine ⟨hloadInit.2.1.1, fun k => ⟨(hloadInit.2.1.2 k).1, ?_⟩⟩
        rw [hs4_mem, hs3_mem]
        have hkl : k.val < 6 := by simpa [c2Bytes0_size] using k.isLt
        have hk : (c2Base + BitVec.ofNat 64 k.val - c2Base).toNat < c2Bytes0.size := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
          exact k.isLt
        have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (c2Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c2 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (c2Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c2 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
            ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24]
        exact (hloadInit.2.1.2 k).2
      have hC3Loaded4 : bytesLoaded c3Bytes c3Base s4.mem := by
        refine ⟨hloadInit.2.2.1, fun k => ⟨(hloadInit.2.2.2 k).1, ?_⟩⟩
        rw [hs4_mem, hs3_mem]
        have hkl : k.val < 14 := by simpa [c3Bytes_size] using k.isLt
        have hk : (c3Base + BitVec.ofNat 64 k.val - c3Base).toNat < c3Bytes.size := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
          exact k.isLt
        have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (c3Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c3 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (c3Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c3 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
            ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24]
        exact (hloadInit.2.2.2 k).2
      let outSlot := (e.cpu.regs.get .rsp - 16#64).toNat
      let c2Args : Lantern.Reference.HasCompoundingWithdrawalCredential.Args := ⟨a.validator, outSlot⟩
      have hc2Ent : Lantern.Reference.HasCompoundingWithdrawalCredential.spec.entry s4.mem.read c2Args := by
        refine ⟨hent.1, hent.2.1, ?_, val_sub_16_fits _ hrsp0_ge, ?_⟩
        · have hal := hadm.aligned
          change (e.cpu.regs.get .rsp - 16#64).toNat % 8 = 0
          bv_omega
        · apply Classical.byContradiction
          intro hna
          have hov : ∃ p, Within outSlot 8 p ∧ Within a.validator 128 p := by
            unfold Apart at hna
            have hlt : ¬(outSlot + 8 ≤ a.validator) ∧ ¬(a.validator + 128 ≤ outSlot) :=
              ⟨fun h => hna (Or.inl h), fun h => hna (Or.inr h)⟩
            have hOutLt : outSlot < 2 ^ 64 := BitVec.isLt _
            have : ∃ n, outSlot ≤ n ∧ n < outSlot + 8 ∧ a.validator ≤ n ∧ n < a.validator + 128 := by
              refine ⟨max outSlot a.validator, Nat.le_max_left _ _, ?_, Nat.le_max_right _ _, ?_⟩ <;> omega
            rcases this with ⟨n, hn1, hn2, hn3, hn4⟩
            refine ⟨addr n, ?_, ?_⟩ <;>
            · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                have := hent.2.1; unfold Fits at this; omega)]; omega
          rcases hov with ⟨p, hpOut, hpVal⟩
          have hst : stack e p := by
            unfold stack stackLow; rw [hb40, val_sub_diff_40]
            dsimp only [outSlot] at hpOut; unfold Within at hpOut
            have : (p - (e.cpu.regs.get .rsp - 32#64)).toNat < 40 := by bv_omega
            exact this
          exact hstack_no_read p hst hpVal
      let eC2 : Env :=
        { base := c2Base
          textSize := c2Bytes0.size
          fetch := c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base
          loaded := fun mem => bytesLoaded c2Bytes0 c2Base mem ∧ bytesLoaded c3Bytes c3Base mem
          valid := True
          calleeName := e.calleeName
          cpu := s4
          authority := e.authority
          bound := 8
          entryOffset := 0 }
      have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
        intro p hp
        unfold stack stackLow at hp ⊢
        dsimp only [eC2] at hp
        rw [hs4_rsp, val_sub_32_add8_sub8] at hp
        rw [hb40, val_sub_diff_40]
        omega
      have hcanonC2Ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
        rw [hs4_rsp, hs4_mem, readSize_q_writeN_self _ _ _ (val_sub_32_fits _ hrsp0_ge)]
        have hc := bytesLoaded_canonical_at hloadInit.1 18 (by rw [linkedBytes_size]; omega)
        simpa using hc
      have hc2Adm : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine.admissible
          eC2 s4.mem.read c2Args := by
        refine ⟨⟨rfl, rfl, c3Base, hC3Auth, hDisj23, Or.inl ⟨rfl, hc3_rel, rfl, rfl⟩⟩, ?_, rfl⟩
        refine
          { valid := trivial
            loaded := ⟨hC2Loaded4, hC3Loaded4⟩
            live := hlive4
            pc := by simpa [eC2] using hs4_rip
            memory := fun _ => rfl
            argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
            argFit := by
              intro x hx
              simp only [c2Args, HasCompoundingWithdrawalCredential.argsList, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · have := hent.2.1; unfold Fits at this; omega
              · exact BitVec.isLt _
            argValues := by
              intro i hi
              match i with
              | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hs4_rdi
              | 1 =>
                change s4.regs.get .rsi = addr outSlot
                rw [hs4_rsi, addr_self]
              | _ + 2 => change _ < 2 at hi; omega
            direction := by rw [hs4_df]; exact hadm.direction
            aligned := by rw [hs4_rsp]; exact val_sub_32_aligned _ hadm.aligned
            stackFits := by rw [hs4_rsp]; exact val_sub_32_stackFits _ hrsp0_ge hrsp0_le
            returnCanonical := hcanonC2Ret
            stackApart := fun p hp => by
              have hp' := hc2Stack_sub p hp
              refine ⟨hstack_no_c2 p hp', hstack_no_read p hp', ?_⟩
              intro hw
              unfold stack stackLow at hp; dsimp only [eC2] at hp
              rw [hs4_rsp, val_sub_32_add8_sub8] at hp
              change Within outSlot 8 p at hw; dsimp only [outSlot] at hw; unfold Within at hw
              bv_omega
            dataApart := fun p hp hc => (hC2Auth p hc).2.2 (hadm.stackPerm p (by
              unfold stack stackLow; rw [hb40, val_sub_diff_40]
              exact stack_of_within_sub16 _ p hrsp0_ge hrsp0_le hp)).2
            codePerm := fun p hc => ⟨(hC2Auth p hc).1, (hC2Auth p hc).2.1⟩
            stackPerm := fun p hp => hadm.stackPerm p (hc2Stack_sub p hp)
            readPerm := fun p hp => hadm.readPerm p hp
            writePerm := fun p hp => hadm.stackPerm p (by
              unfold stack stackLow; rw [hb40, val_sub_diff_40]
              exact stack_of_within_sub16 _ p hrsp0_ge hrsp0_le hp) }
      obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
        Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal eC2 s4.mem.read c2Args hc2Ent hc2Adm
      obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
      have hdisjOut3 : ∀ k < 14, ¬Within outSlot 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw
        have hst : stack e (c3Base + BitVec.ofNat 64 k) := by
          unfold stack stackLow; rw [hb40, val_sub_diff_40]
          unfold Within at hw; dsimp only [outSlot] at hw; bv_omega
        exact hstack_no_c3 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          exact hk)
      have hdisjStack2 : ∀ j < 8, ¬Within outSlot 8 (s4.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        rw [hs4_rsp] at hw
        unfold Within at hw; dsimp only [outSlot] at hw; bv_omega
      have hs4_rsi_addr : s4.regs.get .rsi = addr outSlot := by
        rw [hs4_rsi]; apply BitVec.eq_of_toNat_eq; simp [addr, outSlot]
      obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
        compounding_trace_info rfl rfl rfl (fun _ _ hi => c2InstrAt0_lt hi)
          (by rw [hc3_rel]; exact val_c2_rel _) hDisj23 hC2Loaded4 hC3Loaded4 hlive4 hs4_rip
          hs4_rsi_addr (val_sub_16_fits _ hrsp0_ge) hdisjOut3 hdisjStack2 hcanonC2Ret hrunC2 hclC2
      have hAgree2 : ∀ s ins, c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base s = some ins →
          e.fetch s = some ins := by
        intro s ins hs; rw [hFetch]
        exact fetchAt_callee_agree0 e.base c2Base c3Base disp
          (fun p hp => hDisj02 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp))
          (fun p hp => hDisj03 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp))
          s ins hs
      have hfc2_rip : fc2.rip = e.base + 18#64 := by
        have h1 := hRetC2.1
        have hr : s4.mem.readSize .q (s4.regs.get .rsp) = e.base + 18#64 := by
          rw [hs4_rsp, hs4_mem]
          exact readSize_q_writeN_self _ _ _ (val_sub_32_fits _ hrsp0_ge)
        rw [h1, hr]
      have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
        have h1 := hRetC2.2.1
        change fc2.regs.get .rsp = s4.regs.get .rsp + 8 at h1
        rw [h1, hs4_rsp, val_sub_32_add_8]
      have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
        intro g hg
        exact (hRetC2.2.2.1 g hg).trans (hs4_saved g hg)
      have hfc2_unch : ∀ p, ¬Within outSlot 8 p → ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p →
          fc2.mem.read p = s3.mem.read p := by
        intro p hnout hn32
        have h1 := hGC2.unchanged p hnout (fun h => h) (fun hst => by
          dsimp only [Lantern.X86_64.lantern_has_compounding_withdrawal_credential.machine,
            Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine,
            Lantern.Proofs.X86_64.Contract.machine] at hst
          change stack eC2 p at hst
          unfold stack stackLow at hst; dsimp only [eC2] at hst
          rw [hs4_rsp, val_sub_32_add8_sub8] at hst
          exact hn32 (within_sub32_of_stack8 _ p hrsp0_ge hst))
        dsimp only [project] at h1
        rw [h1, hs4_mem]
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64)]
        exact writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hn32
      have hload_fc2 : bytesLoaded (linkedBytes disp) e.base fc2.mem := by
        refine ⟨hloadInit.1.1, fun k => ⟨(hloadInit.1.2 k).1, ?_⟩⟩
        have hst_not : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
          hstack_no_code _ hst (by
            change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
            have hkl : k.val < 60 := by simpa [linkedBytes_size] using k.isLt
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
            exact hkl)
        have hnout : ¬Within outSlot 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub16 _ _ hrsp0_ge hrsp0_le hw)
        have hn32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub32 _ _ hrsp0_ge hrsp0_le hw)
        have hn24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub24 _ _ hrsp0_ge hrsp0_le hw)
        rw [hfc2_unch _ hnout hn32, hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64),
            writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hn24]
        exact (hloadInit.1.2 k).2
      have hcomp_eq : Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool s4.mem.read c2Args =
          Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ := by
        rw [Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
            Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
        have hm : s4.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
          have hr : spec.readable m a (addr (a.validator + 48)) := by
            change Within a.validator 128 (addr (a.validator + 48))
            rw [← addr_add_nat a.validator 48 (by have := hent.2.1; unfold Fits at this; omega)]; exact within_of_add hent.2.1 (by omega)
          have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (addr (a.validator + 48)) := fun hw =>
            hstack_no_read _ (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; unfold Within at hw; bv_omega) hr
          have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (addr (a.validator + 48)) := fun hw =>
            hstack_no_read _ (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; unfold Within at hw; bv_omega) hr
          rw [hs4_mem, ← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
              hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24,
              hadm.memory]
        simp only [c2Args]; rw [hm]
      have hHoldSlot : HoldsU64 fc2.mem.read outSlot
          (if Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩
           then 1 else 0) := by
        rw [← hcomp_eq]; exact hGC2.result.2
      exact ⟨s4, fc2, trC2, hf0, hf1, hf2, hf3, rfl, run_mono hAgree2 hrunC2, hclC2, hlenC2,
        hloadInit.1, hload_fc2, hfc2_live, hfc2_rip, hfc2_rsp, hRetC2.2.2.2, hfc2_saved,
        hHoldSlot, hfc2_unch, hreadsC2, hwritesC2, hnocallC2, hrspC2,
        hlive1, hlive2, hlive3, hs1_rsp, hs2_rsp, hs3_rsp, hpc3, hs4_rdi, hs4_rsi, hs4_rsp, hs3_mem⟩
    · -- Variant 1: Windows/macOS 9B callee (`linkedBytes1 disp3`)
      let disp3 := c3Base - (c2Base + 9#64)
      have hloadInit : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
          bytesLoaded (c2LinkedBytes1 disp3) c2Base e.cpu.mem ∧
          bytesLoaded c3Bytes c3Base e.cpu.mem := by
        simpa [hLoad] using hadm.loaded
      have hfetchCaller : ∀ s i, fetchAt (linkedBytes disp) (instrAt disp) e.base s = some i → e.fetch s = some i := by
        intro s i hf; rw [hFetch]; unfold combinedFetch; rw [hf]
      have hcanonC2 : canonical c2Base = true := by
        have hc := bytesLoaded_canonical_at hloadInit.2.1 0 (by rw [c2LinkedBytes1_size]; omega)
        simpa using hc
      obtain ⟨hf0, hf1, hf2, hf3, hlive1, hlive2, hlive3, hlive4,
        hs1_rsp, hs2_rsp, hs3_rsp, hpc3, hs4_rsp, hs4_rdi, hs4_rsi, hs4_rip, hs4_df, hs4_saved,
        hs3_mem, hs4_mem, hload4⟩ := hCallerSteps hloadInit.1 hfetchCaller hcanonC2
      let s1 := X86.step i00 e.cpu
      let s2 := X86.step i04 s1
      let s3 := X86.step i08 s2
      let s4 := X86.step (i0d disp) s3
      have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes1.size) := by
        intro p hp hc2; exact (hC2Auth p hc2).2.2 (hadm.stackPerm p hp).2
      have hC2Loaded4 : bytesLoaded (c2LinkedBytes1 disp3) c2Base s4.mem := by
        refine ⟨hloadInit.2.1.1, fun k => ⟨(hloadInit.2.1.2 k).1, ?_⟩⟩
        rw [hs4_mem, hs3_mem]
        have hkl : k.val < 9 := by simpa [c2LinkedBytes1_size] using k.isLt
        have hk : (c2Base + BitVec.ofNat 64 k.val - c2Base).toNat < c2Bytes1.size := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), c2Bytes1_size]
          exact hkl
        have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (c2Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c2 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (c2Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c2 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
            ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24]
        exact (hloadInit.2.1.2 k).2
      have hC3Loaded4 : bytesLoaded c3Bytes c3Base s4.mem := by
        refine ⟨hloadInit.2.2.1, fun k => ⟨(hloadInit.2.2.2 k).1, ?_⟩⟩
        rw [hs4_mem, hs3_mem]
        have hkl : k.val < 14 := by simpa [c3Bytes_size] using k.isLt
        have hk : (c3Base + BitVec.ofNat 64 k.val - c3Base).toNat < c3Bytes.size := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
          exact k.isLt
        have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (c3Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c3 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (c3Base + BitVec.ofNat 64 k.val) := by
          intro hw; apply hstack_no_c3 _ _ hk
          unfold Within at hw; unfold stack stackLow; rw [hb40, val_sub_diff_40]; bv_omega
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
            ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24]
        exact (hloadInit.2.2.2 k).2
      let outSlot := (e.cpu.regs.get .rsp - 16#64).toNat
      let c2Args : Lantern.Reference.HasCompoundingWithdrawalCredential.Args := ⟨a.validator, outSlot⟩
      have hc2Ent : Lantern.Reference.HasCompoundingWithdrawalCredential.spec.entry s4.mem.read c2Args := by
        refine ⟨hent.1, hent.2.1, ?_, val_sub_16_fits _ hrsp0_ge, ?_⟩
        · have hal := hadm.aligned
          change (e.cpu.regs.get .rsp - 16#64).toNat % 8 = 0
          bv_omega
        · apply Classical.byContradiction
          intro hna
          have hov : ∃ p, Within outSlot 8 p ∧ Within a.validator 128 p := by
            unfold Apart at hna
            have hlt : ¬(outSlot + 8 ≤ a.validator) ∧ ¬(a.validator + 128 ≤ outSlot) :=
              ⟨fun h => hna (Or.inl h), fun h => hna (Or.inr h)⟩
            have hOutLt : outSlot < 2 ^ 64 := BitVec.isLt _
            have : ∃ n, outSlot ≤ n ∧ n < outSlot + 8 ∧ a.validator ≤ n ∧ n < a.validator + 128 := by
              refine ⟨max outSlot a.validator, Nat.le_max_left _ _, ?_, Nat.le_max_right _ _, ?_⟩ <;> omega
            rcases this with ⟨n, hn1, hn2, hn3, hn4⟩
            refine ⟨addr n, ?_, ?_⟩ <;>
            · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                have := hent.2.1; unfold Fits at this; omega)]; omega
          rcases hov with ⟨p, hpOut, hpVal⟩
          have hst : stack e p := by
            unfold stack stackLow; rw [hb40, val_sub_diff_40]
            dsimp only [outSlot] at hpOut; unfold Within at hpOut
            have : (p - (e.cpu.regs.get .rsp - 32#64)).toNat < 40 := by bv_omega
            exact this
          exact hstack_no_read p hst hpVal
      let eC2 : Env :=
        { base := c2Base
          textSize := c2Bytes1.size
          fetch := c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base
          loaded := fun mem => bytesLoaded (c2LinkedBytes1 disp3) c2Base mem ∧ bytesLoaded c3Bytes c3Base mem
          valid := True
          calleeName := e.calleeName
          cpu := s4
          authority := e.authority
          bound := 8
          entryOffset := 0 }
      have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
        intro p hp
        unfold stack stackLow at hp ⊢
        dsimp only [eC2] at hp
        rw [hs4_rsp, val_sub_32_add8_sub8] at hp
        rw [hb40, val_sub_diff_40]
        omega
      have hcanonC2Ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
        rw [hs4_rsp, hs4_mem, readSize_q_writeN_self _ _ _ (val_sub_32_fits _ hrsp0_ge)]
        have hc := bytesLoaded_canonical_at hloadInit.1 18 (by rw [linkedBytes_size]; omega)
        simpa using hc
      have hc2Adm : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine.admissible
          eC2 s4.mem.read c2Args := by
        refine ⟨⟨rfl, rfl, c3Base, hC3Auth, hDisj23, Or.inr ⟨rfl, hdisp3, rfl, rfl⟩⟩, ?_, rfl⟩
        refine
          { valid := trivial
            loaded := ⟨hC2Loaded4, hC3Loaded4⟩
            live := hlive4
            pc := by simpa [eC2] using hs4_rip
            memory := fun _ => rfl
            argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
            argFit := by
              intro x hx
              simp only [c2Args, HasCompoundingWithdrawalCredential.argsList, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · have := hent.2.1; unfold Fits at this; omega
              · exact BitVec.isLt _
            argValues := by
              intro i hi
              match i with
              | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hs4_rdi
              | 1 =>
                change s4.regs.get .rsi = addr outSlot
                rw [hs4_rsi, addr_self]
              | _ + 2 => change _ < 2 at hi; omega
            direction := by rw [hs4_df]; exact hadm.direction
            aligned := by rw [hs4_rsp]; exact val_sub_32_aligned _ hadm.aligned
            stackFits := by rw [hs4_rsp]; exact val_sub_32_stackFits _ hrsp0_ge hrsp0_le
            returnCanonical := hcanonC2Ret
            stackApart := fun p hp => by
              have hp' := hc2Stack_sub p hp
              refine ⟨hstack_no_c2 p hp', hstack_no_read p hp', ?_⟩
              intro hw
              unfold stack stackLow at hp; dsimp only [eC2] at hp
              rw [hs4_rsp, val_sub_32_add8_sub8] at hp
              change Within outSlot 8 p at hw; dsimp only [outSlot] at hw; unfold Within at hw
              bv_omega
            dataApart := fun p hp hc => (hC2Auth p hc).2.2 (hadm.stackPerm p (by
              unfold stack stackLow; rw [hb40, val_sub_diff_40]
              exact stack_of_within_sub16 _ p hrsp0_ge hrsp0_le hp)).2
            codePerm := fun p hc => ⟨(hC2Auth p hc).1, (hC2Auth p hc).2.1⟩
            stackPerm := fun p hp => hadm.stackPerm p (hc2Stack_sub p hp)
            readPerm := fun p hp => hadm.readPerm p hp
            writePerm := fun p hp => hadm.stackPerm p (by
              unfold stack stackLow; rw [hb40, val_sub_diff_40]
              exact stack_of_within_sub16 _ p hrsp0_ge hrsp0_le hp) }
      obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
        Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal eC2 s4.mem.read c2Args hc2Ent hc2Adm
      obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
      have hdisjOut3 : ∀ k < 14, ¬Within outSlot 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw
        have hst : stack e (c3Base + BitVec.ofNat 64 k) := by
          unfold stack stackLow; rw [hb40, val_sub_diff_40]
          unfold Within at hw; dsimp only [outSlot] at hw; bv_omega
        exact hstack_no_c3 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          exact hk)
      have hdisjStack2 : ∀ j < 8, ¬Within outSlot 8 (s4.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        rw [hs4_rsp] at hw
        unfold Within at hw; dsimp only [outSlot] at hw; bv_omega
      have hs4_rsi_addr : s4.regs.get .rsi = addr outSlot := by
        rw [hs4_rsi]; apply BitVec.eq_of_toNat_eq; simp [addr, outSlot]
      obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
        compounding_trace_info (c2Bytes := c2LinkedBytes1 disp3) (c2InstrAt := c2InstrAt1 disp3)
          (c2LinkedBytes1_size disp3) rfl rfl
          (fun _ _ hi => by rw [c2LinkedBytes1_size, ← c2Bytes1_size]; exact c2InstrAt1_lt hi)
          (val_c2_disp3 c2Base c3Base)
          (fun p hp => hDisj23 p (by rw [c2Bytes1_size, ← c2LinkedBytes1_size disp3]; exact hp))
          hC2Loaded4 hC3Loaded4 hlive4 hs4_rip
          hs4_rsi_addr (val_sub_16_fits _ hrsp0_ge) hdisjOut3 hdisjStack2 hcanonC2Ret hrunC2 hclC2
      have hAgree2 : ∀ s ins, c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base s = some ins →
          e.fetch s = some ins := by
        intro s ins hs; rw [hFetch]
        exact fetchAt_callee_agree1 e.base c2Base c3Base disp disp3
          (fun p hp => hDisj02 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp))
          (fun p hp => hDisj03 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp))
          s ins hs
      have hfc2_rip : fc2.rip = e.base + 18#64 := by
        have h1 := hRetC2.1
        have hr : s4.mem.readSize .q (s4.regs.get .rsp) = e.base + 18#64 := by
          rw [hs4_rsp, hs4_mem]
          exact readSize_q_writeN_self _ _ _ (val_sub_32_fits _ hrsp0_ge)
        rw [h1, hr]
      have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
        have h1 := hRetC2.2.1
        change fc2.regs.get .rsp = s4.regs.get .rsp + 8 at h1
        rw [h1, hs4_rsp, val_sub_32_add_8]
      have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
        intro g hg
        exact (hRetC2.2.2.1 g hg).trans (hs4_saved g hg)
      have hfc2_unch : ∀ p, ¬Within outSlot 8 p → ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p →
          fc2.mem.read p = s3.mem.read p := by
        intro p hnout hn32
        have h1 := hGC2.unchanged p hnout (fun h => h) (fun hst => by
          dsimp only [Lantern.X86_64.lantern_has_compounding_withdrawal_credential.machine,
            Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine,
            Lantern.Proofs.X86_64.Contract.machine] at hst
          change stack eC2 p at hst
          unfold stack stackLow at hst; dsimp only [eC2] at hst
          rw [hs4_rsp, val_sub_32_add8_sub8] at hst
          exact hn32 (within_sub32_of_stack8 _ p hrsp0_ge hst))
        dsimp only [project] at h1
        rw [h1, hs4_mem]
        rw [← addr_self (e.cpu.regs.get .rsp - 32#64)]
        exact writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hn32
      have hload_fc2 : bytesLoaded (linkedBytes disp) e.base fc2.mem := by
        refine ⟨hloadInit.1.1, fun k => ⟨(hloadInit.1.2 k).1, ?_⟩⟩
        have hst_not : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
          hstack_no_code _ hst (by
            change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
            have hkl : k.val < 60 := by simpa [linkedBytes_size] using k.isLt
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
            exact hkl)
        have hnout : ¬Within outSlot 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub16 _ _ hrsp0_ge hrsp0_le hw)
        have hn32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub32 _ _ hrsp0_ge hrsp0_le hw)
        have hn24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (e.base + BitVec.ofNat 64 k.val) := fun hw =>
          hst_not (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub24 _ _ hrsp0_ge hrsp0_le hw)
        rw [hfc2_unch _ hnout hn32, hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64),
            writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hn24]
        exact (hloadInit.1.2 k).2
      have hcomp_eq : Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool s4.mem.read c2Args =
          Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ := by
        rw [Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
            Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
        have hm : s4.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
          have hr : spec.readable m a (addr (a.validator + 48)) := by
            change Within a.validator 128 (addr (a.validator + 48))
            rw [← addr_add_nat a.validator 48 (by have := hent.2.1; unfold Fits at this; omega)]; exact within_of_add hent.2.1 (by omega)
          have hns32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (addr (a.validator + 48)) := fun hw =>
            hstack_no_read _ (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; unfold Within at hw; bv_omega) hr
          have hns24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (addr (a.validator + 48)) := fun hw =>
            hstack_no_read _ (by unfold stack stackLow; rw [hb40, val_sub_diff_40]; unfold Within at hw; bv_omega) hr
          rw [hs4_mem, ← addr_self (e.cpu.regs.get .rsp - 32#64), writeN_read_outside_within _ _ 8 _ (val_sub_32_fits _ hrsp0_ge) _ hns32,
              hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64), writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hns24,
              hadm.memory]
        simp only [c2Args]; rw [hm]
      have hHoldSlot : HoldsU64 fc2.mem.read outSlot
          (if Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩
           then 1 else 0) := by
        rw [← hcomp_eq]; exact hGC2.result.2
      exact ⟨s4, fc2, trC2, hf0, hf1, hf2, hf3, rfl, run_mono hAgree2 hrunC2, hclC2, hlenC2,
        hloadInit.1, hload_fc2, hfc2_live, hfc2_rip, hfc2_rsp, hRetC2.2.2.2, hfc2_saved,
        hHoldSlot, hfc2_unch, hreadsC2, hwritesC2, hnocallC2, hrspC2,
        hlive1, hlive2, hlive3, hs1_rsp, hs2_rsp, hs3_rsp, hpc3, hs4_rdi, hs4_rsi, hs4_rsp, hs3_mem⟩
  -- Unpack the variant-uniform post-call state
  obtain ⟨s4, fc2, trC2, hf0, hf1, hf2, hf3, hs4_eq, hrunC2_lifted, hclC2, hlenC2,
    hloadInit, hload_fc2, hfc2_live, hfc2_rip, hfc2_rsp, hfc2_df, hfc2_saved,
    hHoldSlot, hfc2_unch, hreadsC2, hwritesC2, hnocallC2, hrspC2,
    hlive1, hlive2, hlive3, hs1_rsp, hs2_rsp, hs3_rsp, hs3_pc, hs4_rdi, hs4_rsi, hs4_rsp, hs3_mem⟩ := hPre
  let s1 := X86.step i00 e.cpu
  let s2 := X86.step i04 s1
  let s3 := X86.step i08 s2
  have hfetchCaller : ∀ s i, fetchAt (linkedBytes disp) (instrAt disp) e.base s = some i → e.fetch s = some i := by
    rcases hVar with ⟨_, _, _, _, hFetch, _⟩ | ⟨_, _, _, _, hFetch, _⟩ <;>
    · intro s i hf; rw [hFetch]; unfold combinedFetch; rw [hf]
  -- Post-call step 4 (0x12): movabsq $32000000000, %rax
  have hfc2_pc18 : fc2.rip = e.base + BitVec.ofNat 64 18 := by simpa using hfc2_rip
  have hf_fc2 : e.fetch fc2 = some i12 :=
    hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base fc2 18 i12 hload_fc2 hfc2_pc18 rfl (by rw [linkedBytes_size]; decide))
  let p1 := X86.step i12 fc2
  obtain ⟨hlive_p1, hmem_p1, hrip_p1, hdf_p1, hrax_p1, hother_p1⟩ := step_mov_rax_imm fc2 0x773594000#64 hfc2_live
  have hp1_pc : p1.rip = e.base + BitVec.ofNat 64 28 := by
    change (X86.step i12 fc2).rip = _; rw [hrip_p1, hfc2_pc18, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp1_load : bytesLoaded (linkedBytes disp) e.base p1.mem := by
    change bytesLoaded _ _ (X86.step i12 fc2).mem; rw [hmem_p1]; exact hload_fc2
  have hp1_rsp : p1.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    change (X86.step i12 fc2).regs.get .rsp = _; rw [hother_p1 .rsp (by decide), hfc2_rsp]
  -- Post-call step 5 (0x1c): cmpq $0, 0x8(%rsp)
  have hf_p1 : e.fetch p1 = some i1c :=
    hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base p1 28 i1c hp1_load hp1_pc rfl (by rw [linkedBytes_size]; decide))
  let p2 := X86.step i1c p1
  obtain ⟨hlive_p2, hmem_p2, hrip_p2, hdf_p2, hzf_p2, hregs_p2⟩ := step_cmp_rsp8_zero p1 hlive_p1
  have hp2_pc : p2.rip = e.base + BitVec.ofNat 64 34 := by
    change (X86.step i1c p1).rip = _; rw [hrip_p2, hp1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp2_load : bytesLoaded (linkedBytes disp) e.base p2.mem := by
    change bytesLoaded _ _ (X86.step i1c p1).mem; rw [hmem_p2]; exact hp1_load
  have hp2_rsp : p2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    change (X86.step i1c p1).regs.get .rsp = _; rw [hregs_p2, hp1_rsp]
  have hp2_rax : p2.regs.get .rax = 0x773594000#64 := by
    change (X86.step i1c p1).regs.get .rax = _; rw [hregs_p2]; exact hrax_p1
  have hp2_mem : p2.mem = fc2.mem := by
    change (X86.step i1c p1).mem = _; rw [hmem_p2]; exact hmem_p1
  -- Evaluate the flag read from rsp - 16
  have hslot_val : p1.mem.readSize .q (p1.regs.get .rsp + 8#64) =
      BitVec.ofNat 64 (if Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩
                       then 1 else 0) := by
    have hm1 : p1.mem = fc2.mem := hmem_p1
    rw [hm1, hp1_rsp, val_sub_24_add_8, ← addr_self (e.cpu.regs.get .rsp - 16#64)]
    exact readSize_q_of_holdsU64 fc2.mem fc2.mem.read (e.cpu.regs.get .rsp - 16#64).toNat _
      (fun _ => rfl) (val_sub_16_fits _ hrsp0_ge) hHoldSlot
  have hp2_zf : p2.flags.zf =
      !(Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩) := by
    rw [hzf_p2, hslot_val]
    cases Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ <;> decide
  -- Post-call step 6 (0x22): je +10
  have hf_p2 : e.fetch p2 = some i22 :=
    hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base p2 34 i22 hp2_load hp2_pc rfl (by rw [linkedBytes_size]; decide))
  have hcanon_46 : canonical (p2.rip + 2#64 + 10#64) = true := by
    have h46 : p2.rip + 2#64 + 10#64 = e.base + BitVec.ofNat 64 46 := by
      rw [hp2_pc]; bv_omega
    rw [h46]
    exact bytesLoaded_canonical_at hp2_load 46 (by rw [linkedBytes_size]; omega)
  let p3 := X86.step i22 p2
  obtain ⟨hlive_p3, hmem_p3, hrip_p3, hdf_p3, hregs_p3⟩ := step_jcc_e p2 hlive_p2 hcanon_46
  -- Common tail from 0x2e (pc = e.base + 46)
  have hTail : ∀ (st : Cpu) (hst_live : st.ms = none) (hst_pc : st.rip = e.base + BitVec.ofNat 64 46)
      (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp - 24#64)
      (hst_df : st.flags.df = false)
      (hst_rax : st.regs.get .rax = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator))
      (hst_saved : ∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g)
      (hst_load : bytesLoaded (linkedBytes disp) e.base st.mem)
      (hst_mem_eq : st.mem = fc2.mem),
      let tailInstrs := [i2e, i32, i35, i37, i3b]
      ∃ f trTail,
        Run e.fetch st trTail f ∧
        closes 0 trTail = true ∧
        trTail.length = 5 ∧
        HoldsU64 f.mem.read a.out (maxEffectiveBalance a.preset m a.validator) ∧
        (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
        (f.regs.get .rax).toNat = Status.OK ∧
        Returned e f ∧
        (accessList (observe st (trTail.map Prod.snd))).filter (·.write == false) =
          [⟨false, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
        (accessList (observe st (trTail.map Prod.snd))).filter (·.write == true) =
          [⟨true, addr a.out, 8⟩] ∧
        (∀ x ∈ observe st (trTail.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe st (trTail.map Prod.snd),
          (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 32 ∨
          (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) := by
    intro st hst_live hst_pc hst_rsp hst_df hst_rax hst_saved hst_load hst_mem_eq
    have hf_st : e.fetch st = some i2e :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base st 46 i2e hst_load hst_pc rfl (by rw [linkedBytes_size]; decide))
    let q1 := X86.step i2e st
    obtain ⟨hlive_q1, hmem_q1, hrip_q1, hdf_q1, hrsi_q1, hother_q1⟩ := step_mov_load_rsp0 st hst_live
    have hq1_pc : q1.rip = e.base + BitVec.ofNat 64 50 := by
      change (X86.step i2e st).rip = _; rw [hrip_q1, hst_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hq1_load : bytesLoaded (linkedBytes disp) e.base q1.mem := by
      change bytesLoaded _ _ (X86.step i2e st).mem; rw [hmem_q1]; exact hst_load
    have hq1_rsi : q1.regs.get .rsi = addr a.out := by
      change (X86.step i2e st).regs.get .rsi = _
      rw [hrsi_q1, hst_mem_eq, hst_rsp]
      have hread_eq : fc2.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
          s3.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) := by
        apply readSize_q_eq_of_bytes
        intro j hj
        have hnout : ¬Within (e.cpu.regs.get .rsp - 16#64).toNat 8 (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j) := by
          unfold Within; bv_omega
        have hn32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j) := by
          unfold Within; bv_omega
        exact hfc2_unch _ hnout hn32
      rw [hread_eq, hs3_mem]
      exact readSize_q_writeN_self _ _ _ (val_sub_24_fits _ hrsp0_ge)
    have hq1_rax : q1.regs.get .rax = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
      change (X86.step i2e st).regs.get .rax = _; rw [hother_q1 .rax (by decide), hst_rax]
    have hq1_rsp : q1.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i2e st).regs.get .rsp = _; rw [hother_q1 .rsp (by decide), hst_rsp]
    have hf_q1 : e.fetch q1 = some i32 :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base q1 50 i32 hq1_load hq1_pc rfl (by rw [linkedBytes_size]; decide))
    let q2 := X86.step i32 q1
    obtain ⟨hlive_q2, hmem_q2, hrip_q2, hdf_q2, hregs_q2⟩ := step_mov_store_rsi q1 hlive_q1
    have hq2_pc : q2.rip = e.base + BitVec.ofNat 64 53 := by
      change (X86.step i32 q1).rip = _; rw [hrip_q2, hq1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hq2_mem : q2.mem = fc2.mem.writeN (addr a.out) (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)) 8 := by
      change (X86.step i32 q1).mem = _
      rw [hmem_q2, show q1.mem = fc2.mem from hmem_q1.trans hst_mem_eq, hq1_rsi, hq1_rax]
    have hq2_load : bytesLoaded (linkedBytes disp) e.base q2.mem := by
      refine ⟨hst_load.1, fun k => ⟨(hst_load.2 k).1, ?_⟩⟩
      rw [hq2_mem]
      have hdisj : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        exact hadm.dataApart _ hw (by
          change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
          have hkl : k.val < 60 := by simpa [linkedBytes_size] using k.isLt
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
          exact hkl)
      rw [writeN_read_outside_within _ _ 8 a.out hent.2.2.2.1 _ hdisj]
      have hread := hload_fc2.2 k
      exact hread.2
    have hq2_rsp : q2.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i32 q1).regs.get .rsp = _; rw [hregs_q2, hq1_rsp]
    have hf_q2 : e.fetch q2 = some i35 :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base q2 53 i35 hq2_load hq2_pc rfl (by rw [linkedBytes_size]; decide))
    let q3 := X86.step i35 q2
    obtain ⟨hlive_q3, hmem_q3, hrip_q3, hdf_q3, hrax_q3, hother_q3⟩ := step_xor_eax q2 hlive_q2
    have hq3_pc : q3.rip = e.base + BitVec.ofNat 64 55 := by
      change (X86.step i35 q2).rip = _; rw [hrip_q3, hq2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hq3_load : bytesLoaded (linkedBytes disp) e.base q3.mem := by
      change bytesLoaded _ _ (X86.step i35 q2).mem; rw [hmem_q3]; exact hq2_load
    have hq3_rsp : q3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i35 q2).regs.get .rsp = _; rw [hother_q3 .rsp (by decide), hq2_rsp]
    have hf_q3 : e.fetch q3 = some i37 :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base q3 55 i37 hq3_load hq3_pc rfl (by rw [linkedBytes_size]; decide))
    let q4 := X86.step i37 q3
    obtain ⟨hlive_q4, hmem_q4, hrip_q4, hdf_q4, hrsp_q4, hother_q4⟩ := step_add_rsp q3 24#64 4 hlive_q3
    have hq4_pc : q4.rip = e.base + BitVec.ofNat 64 59 := by
      change (X86.step i37 q3).rip = _; rw [hrip_q4, hq3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hq4_load : bytesLoaded (linkedBytes disp) e.base q4.mem := by
      change bytesLoaded _ _ (X86.step i37 q3).mem; rw [hmem_q4]; exact hq3_load
    have hq4_rsp : q4.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (X86.step i37 q3).regs.get .rsp = _; rw [hrsp_q4, hq3_rsp, val_sub_24_add_24]
    have hq4_mem : q4.mem = q2.mem := by
      change (X86.step i37 q3).mem = _; rw [hmem_q4]; exact hmem_q3
    have hq4_ret_read : q4.mem.readSize .q (q4.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hq4_mem, hq2_mem, hq4_rsp]
      have h1 : (fc2.mem.writeN (addr a.out) (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)) 8).readSize .q
          (e.cpu.regs.get .rsp) = fc2.mem.readSize .q (e.cpu.regs.get .rsp) := by
        apply readN_writeN_outside_eq _ _ a.out hent.2.2.2.1
        intro j hj hw
        exact hstack_no_write _ (by
          rw [val_rsp_add_j]; exact hstackIn (32 + j) (by omega)) hw
      rw [h1]
      apply readSize_q_eq_of_bytes
      intro j hj
      have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        rw [val_rsp_add_j]; exact hstackIn (32 + j) (by omega)
      have hnout : ¬Within (e.cpu.regs.get .rsp - 16#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; bv_omega
      have hn32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; bv_omega
      have hn24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; bv_omega
      rw [hfc2_unch _ hnout hn32, hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64),
          writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hn24]
    have hcanon_ret : canonical (q4.mem.readSize .q (q4.regs.get .rsp)) = true := by
      rw [hq4_ret_read]; exact hadm.returnCanonical
    have hf_q4 : e.fetch q4 = some i3b :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base q4 59 i3b hq4_load hq4_pc rfl (by rw [linkedBytes_size]; decide))
    let q5 := X86.step i3b q4
    obtain ⟨hlive_q5, hmem_q5, hrip_q5, hdf_q5, hrsp_q5, hother_q5⟩ := step_ret q4 hlive_q4 hcanon_ret
    let trTail : List (Val × Instr) :=
      [(st.rip, i2e), (q1.rip, i32), (q2.rip, i35), (q3.rip, i37), (q4.rip, i3b)]
    have hrunTail : Run e.fetch st trTail q5 :=
      .step hst_live hf_st
        (.step hlive_q1 hf_q1
          (.step hlive_q2 hf_q2
            (.step hlive_q3 hf_q3
              (.step hlive_q4 hf_q4 (.nil q5)))))
    have hclTail : closes 0 trTail = true := by simp [trTail, closes, isReturn, isCall]
    have hq5_mem : q5.mem = q2.mem := by
      change (X86.step i3b q4).mem = _; rw [hmem_q5, hq4_mem]
    have hOut : HoldsU64 q5.mem.read a.out (maxEffectiveBalance a.preset m a.validator) := by
      rw [hq5_mem, hq2_mem]
      refine ⟨maxEffectiveBalance_lt a.preset m a.validator, ?_⟩
      change u64At (fc2.mem.writeN (addr a.out) (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)) 8).read a.out = _
      simp only [u64At]
      rw [readLE_write8 _ _ _ hent.2.2.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (maxEffectiveBalance_lt a.preset m a.validator)]
    have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → q5.mem.read p = m p := by
      intro p hnw hnst
      rw [hq5_mem, hq2_mem, writeN_read_outside_within _ _ 8 a.out hent.2.2.2.1 _ hnw]
      have hnout : ¬Within (e.cpu.regs.get .rsp - 16#64).toNat 8 p := fun hw => hnst (by
        unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub16 _ p hrsp0_ge hrsp0_le hw)
      have hn32 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p := fun hw => hnst (by
        unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub32 _ p hrsp0_ge hrsp0_le hw)
      have hn24 : ¬Within (e.cpu.regs.get .rsp - 24#64).toNat 8 p := fun hw => hnst (by
        unfold stack stackLow; rw [hb40, val_sub_diff_40]; exact stack_of_within_sub24 _ p hrsp0_ge hrsp0_le hw)
      rw [hfc2_unch _ hnout hn32, hs3_mem, ← addr_self (e.cpu.regs.get .rsp - 24#64),
          writeN_read_outside_within _ _ 8 _ (val_sub_24_fits _ hrsp0_ge) _ hn24,
          hadm.memory]
    have hOk : (q5.regs.get .rax).toNat = Status.OK := by
      have hne : (.rax : GPR) ≠ .rsp := by decide
      have h1 : q5.regs.get .rax = q4.regs.get .rax := by
        change (X86.step i3b q4).regs.get .rax = _; exact hother_q5 .rax hne
      have h2 : q4.regs.get .rax = q3.regs.get .rax := by
        change (X86.step i37 q3).regs.get .rax = _; exact hother_q4 .rax hne
      rw [h1, h2, hrax_q3]; rfl
    have hRet : Returned e q5 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (X86.step i3b q4).rip = _; rw [hrip_q5, hq4_ret_read]
      · change (X86.step i3b q4).regs.get .rsp = _; rw [hrsp_q5, hq4_rsp]; rfl
      · intro g hg
        have hne_rsp : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
        change (X86.step i3b q4).regs.get g = _
        rw [hother_q5 g hne_rsp]
        change (X86.step i37 q3).regs.get g = _
        rw [hother_q4 g hne_rsp]
        change (X86.step i35 q2).regs.get g = _
        rw [hother_q3 g hne_rax]
        change (X86.step i32 q1).regs.get g = _
        rw [hregs_q2]
        change (X86.step i2e st).regs.get g = _
        rw [hother_q1 g hne_rsi]
        exact hst_saved g hg
      · change (X86.step i3b q4).flags.df = false
        rw [hdf_q5, hdf_q4, hdf_q3, hdf_q2, hdf_q1, hst_df]
    have hobs_eq : observe st (trTail.map Prod.snd) =
        [(st, i2e), (q1, i32), (q2, i35), (q3, i37), (q4, i3b)] := rfl
    refine ⟨q5, trTail, hrunTail, hclTail, rfl, hOut, hUnch, hOk, hRet, ?_, ?_, ?_, ?_⟩
    · simp only [hobs_eq, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hst_rsp, hq4_rsp, BitVec.add_zero]
    · simp only [hobs_eq, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hq1_rsi]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, hobs_eq] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, hobs_eq] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · left; rw [hst_rsp]; exact val_rsp_diff_32 _ hrsp0_ge hrsp0_le
      · left; rw [hq1_rsp]; exact val_rsp_diff_32 _ hrsp0_ge hrsp0_le
      · left; rw [hq2_rsp]; exact val_rsp_diff_32 _ hrsp0_ge hrsp0_le
      · left; rw [hq3_rsp]; exact val_rsp_diff_32 _ hrsp0_ge hrsp0_le
      · right; rw [hq4_rsp]; exact val_rsp_diff_8 _ hrsp0_le
  -- Now branch on `hasCompoundingBool` for step 6 (0x22 `je +10`) and optional step (0x24 `movabsq`)
  by_cases hComp : Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ = true
  · -- Case 1: compounding (`je` not taken, executes `i24` at 0x24, 21 steps total)
    have hzfF : p2.flags.zf = false := by rw [hp2_zf, hComp]; rfl
    have hp3_pc : p3.rip = e.base + BitVec.ofNat 64 36 := by
      change (X86.step i22 p2).rip = _
      rw [hrip_p3, hzfF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp3_load : bytesLoaded (linkedBytes disp) e.base p3.mem := by
      change bytesLoaded _ _ (X86.step i22 p2).mem; rw [hmem_p3]; exact hp2_load
    have hp3_mem : p3.mem = fc2.mem := by
      change (X86.step i22 p2).mem = _; rw [hmem_p3]; exact hp2_mem
    have hp3_rsp : p3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i22 p2).regs.get .rsp = _; rw [hregs_p3]; exact hp2_rsp
    have hp3_df : p3.flags.df = false := by
      change (X86.step i22 p2).flags.df = false
      rw [hdf_p3, hdf_p2, hdf_p1, hfc2_df]
    have hp3_saved : ∀ g ∈ sysvCalleeSaved, p3.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
      change (X86.step i22 p2).regs.get g = _
      rw [hregs_p3]
      change (X86.step i1c p1).regs.get g = _
      rw [hregs_p2]
      change (X86.step i12 fc2).regs.get g = _
      rw [hother_p1 g hne_rax]
      exact hfc2_saved g hg
    have hf_p3 : e.fetch p3 = some i24 :=
      hfetchCaller _ _ (fetchAt_of_loaded _ _ e.base p3 36 i24 hp3_load hp3_pc rfl (by rw [linkedBytes_size]; decide))
    let p4 := X86.step i24 p3
    obtain ⟨hlive_p4, hmem_p4, hrip_p4, hdf_p4, hrax_p4, hother_p4⟩ := step_mov_rax_imm p3 0x1dcd6500000#64 hlive_p3
    have hp4_pc : p4.rip = e.base + BitVec.ofNat 64 46 := by
      change (X86.step i24 p3).rip = _; rw [hrip_p4, hp3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp4_load : bytesLoaded (linkedBytes disp) e.base p4.mem := by
      change bytesLoaded _ _ (X86.step i24 p3).mem; rw [hmem_p4]; exact hp3_load
    have hp4_mem : p4.mem = fc2.mem := by
      change (X86.step i24 p3).mem = _; rw [hmem_p4]; exact hp3_mem
    have hp4_rsp : p4.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i24 p3).regs.get .rsp = _; rw [hother_p4 .rsp (by decide), hp3_rsp]
    have hp4_df : p4.flags.df = false := by
      change (X86.step i24 p3).flags.df = false; rw [hdf_p4, hp3_df]
    have hp4_rax : p4.regs.get .rax = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
      rw [maxEffectiveBalance_eq a.preset m a.validator 0, hComp]
      simpa using hrax_p4
    have hp4_saved : ∀ g ∈ sysvCalleeSaved, p4.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
      change (X86.step i24 p3).regs.get g = _
      rw [hother_p4 g hne_rax]; exact hp3_saved g hg
    obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hOut, hUnch, hOk, hRet,
      hreadsTail, hwritesTail, hnocallTail, hstkTail⟩ :=
      hTail p4 hlive_p4 hp4_pc hp4_rsp hp4_df hp4_rax hp4_saved hp4_load hp4_mem
    let preTrace : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08)]
    let postTrace : List (Val × Instr) :=
      [(fc2.rip, i12), (p1.rip, i1c), (p2.rip, i22), (p3.rip, i24)] ++ trTail
    let trace : List (Val × Instr) :=
      preTrace ++ ((s3.rip, i0d disp) :: (trC2 ++ postTrace))
    have hrunPost : Run e.fetch fc2 postTrace f :=
      .step hfc2_live hf_fc2
        (.step hlive_p1 hf_p1
          (.step hlive_p2 hf_p2
            (.step hlive_p3 hf_p3 hrunTail)))
    have hclPost : closes 0 postTrace = true := by
      simp only [postTrace, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact hclTail
    have hrunMid : Run e.fetch s3 ((s3.rip, i0d disp) :: (trC2 ++ postTrace)) f :=
      .step hlive3 hf3 (hs4_eq ▸ run_append hrunC2_lifted hrunPost)
    have hrun : Run e.fetch e.cpu trace f :=
      .step hadm.live hf0
        (.step hlive1 hf1
          (.step hlive2 hf2 hrunMid))
    have hcl : closes 0 trace = true := by
      simp only [trace, preTrace, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact closes_call_append (by rfl) (by rfl) hclC2 hclPost
    have hlen : trace.length = 21 := by
      simp [trace, preTrace, postTrace, hlenC2, hlenTail]

    have hfc2_obs : List.foldl (fun st i => X86.step i st) s4 (trC2.map Prod.snd) = fc2 :=
      run_foldl_eq hrunC2_lifted
    have hobs_split : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] ++
          observe s4 (trC2.map Prod.snd) ++
          [(fc2, i12), (p1, i1c), (p2, i22), (p3, i24)] ++
          observe p4 (trTail.map Prod.snd) := by
      have h1 : trace.map Prod.snd =
          [i00, i04, i08, i0d disp] ++ (trC2.map Prod.snd ++ ([i12, i1c, i22, i24] ++ trTail.map Prod.snd)) := by
        simp [trace, preTrace, postTrace, List.map_append, List.map_cons]
      rw [h1]
      simp only [observe_append]
      have ha : observe e.cpu [i00, i04, i08, i0d disp] = [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] := rfl
      have hb : List.foldl (fun s i => X86.step i s) e.cpu [i00, i04, i08, i0d disp] = s4 := by
        simp [hs4_eq]
      have hc : observe fc2 [i12, i1c, i22, i24] = [(fc2, i12), (p1, i1c), (p2, i22), (p3, i24)] := rfl
      have hd : List.foldl (fun s i => X86.step i s) fc2 [i12, i1c, i22, i24] = p4 := rfl
      rw [ha, hb, hfc2_obs, hc, hd]; simp only [List.append_assoc]
    have hreads_pre : (accessList [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)]).filter (·.write == false) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, i00, i04, i08]
    have hwrites_pre : (accessList [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)]).filter (·.write == true) =
        [⟨true, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        i04, BitVec.add_zero]
      exact ⟨hs1_rsp, by rw [hs3_rsp, val_sub_24_sub_8]⟩
    have hreads_mid : (accessList [(fc2, i12), (p1, i1c), (p2, i22), (p3, i24)]).filter (·.write == false) =
        [⟨false, e.cpu.regs.get .rsp - 16#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        i1c, hp1_rsp, val_sub_24_add_8]
    have hwrites_mid : (accessList [(fc2, i12), (p1, i1c), (p2, i22), (p3, i24)]).filter (·.write == true) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, i12, i1c, i22, i24]
    have hReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes
      rw [hobs_split]
      have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
        fun xs ys => by simp [accessList, List.flatMap_append]
      rw [hacc, hacc, hacc]
      simp only [List.flatMap_append, List.filter_append]
      rw [hreads_pre, hreadsC2, hreads_mid, hreadsTail]
      have hnil1 : ((([⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [hs4_rsp]; exact hstackIn j (by omega)
      have hnil2 : ((([⟨false, e.cpu.regs.get .rsp - 16#64, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [val_sub_16_add_j]; exact hstackIn (16 + j) (by omega)
      have hnil3 : ((([⟨false, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] :
          List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only at hj
        · rw [val_sub_24_add_j]; exact hstackIn (8 + j) (by omega)
        · rw [val_rsp_add_j]; exact hstackIn (32 + j) (by omega)
      have hrdi48 : s4.regs.get .rdi + 48#64 = addr (a.validator + 48) := by
        rw [hs4_rdi]; apply BitVec.eq_of_toNat_eq
        have hv := hent.2.1; unfold Fits at hv
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      rw [hnil2, hnil3]
      have hcons : ([⟨false, s4.regs.get .rdi + 48#64, 1⟩, ⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess) =
          [⟨false, s4.regs.get .rdi + 48#64, 1⟩] ++ [⟨false, s4.regs.get .rsp, 8⟩] := rfl
      rw [hcons, List.flatMap_append, List.filter_append, hnil1]
      simp [DataAccess.addresses, hrdi48]
    have hWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes
      rw [hobs_split]
      have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
        fun xs ys => by simp [accessList, List.flatMap_append]
      rw [hacc, hacc, hacc]
      simp only [List.flatMap_append, List.filter_append]
      rw [hwrites_pre, hwritesC2, hwrites_mid, hwritesTail]
      have hnil1 : ((([⟨true, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32#64, 8⟩] :
          List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only at hj
        · rw [val_sub_24_add_j]; exact hstackIn (8 + j) (by omega)
        · exact hstackIn j (by omega)
      have hnil2 : ((([⟨true, s4.regs.get .rsi, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [hs4_rsi, val_sub_16_add_j]; exact hstackIn (16 + j) (by omega)
      rw [hnil1, hnil2]
      simp [DataAccess.addresses]
    have hCalls : calls e (observe e.cpu (trace.map Prod.snd)) =
        ["lantern_has_compounding_withdrawal_credential"] := by
      unfold calls
      rw [hobs_split]
      have hc_c2 : (observe s4 (trC2.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        exact callName_none_of_not_call e x.1 x.2 (hnocallC2 x hx)
      have hc_tail : (observe p4 (trTail.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        exact callName_none_of_not_call e x.1 x.2 (hnocallTail x hx)
      have hc_s3 : callName e s3 (i0d disp) = some "lantern_has_compounding_withdrawal_credential" := by
        unfold callName; dsimp only
        have ht : s3.rip + BitVec.ofNat 64 5 + disp = c2Base := by
          rw [hs3_pc, BitVec.add_assoc e.base,
            show BitVec.ofNat 64 13 + BitVec.ofNat 64 5 = 18#64 from rfl]
          dsimp only [disp]; rw [BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
        rw [ht, hC2Name]
      have hc_pre : ([(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] : List (Cpu × Instr)).filterMap
          (fun x => callName e x.1 x.2) = ["lantern_has_compounding_withdrawal_credential"] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          show callName e e.cpu i00 = none from rfl,
          show callName e s1 i04 = none from rfl,
          show callName e s2 i08 = none from rfl, hc_s3]
      have hc_mid : ([(fc2, i12), (p1, i1c), (p2, i22), (p3, i24)] : List (Cpu × Instr)).filterMap
          (fun x => callName e x.1 x.2) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          show callName e fc2 i12 = none from rfl,
          show callName e p1 i1c = none from rfl,
          show callName e p2 i22 = none from rfl,
          show callName e p3 i24 = none from rfl]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, hc_pre, hc_c2, hc_mid, hc_tail]
      rfl
    have hStack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 40 := by
      apply stackUse_le_of_all
      intro x hx
      rw [hobs_split] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · rcases h1 with rfl | rfl | rfl | rfl
        · rw [val_rsp_diff_8 _ hrsp0_le]; omega
        · rw [hs1_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hs2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hs3_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
      · rw [hrspC2 x h2, hs4_rsp, val_rsp_diff_40 _ hrsp0_ge hrsp0_le]; omega
      · rcases h3 with rfl | rfl | rfl | rfl
        · rw [hfc2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hp1_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hp2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hp3_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
      · rcases hstkTail x h4 with h32 | h8 <;> omega
    refine ⟨f, trace, hrun, hcl, ?_, hRet, hReads, hWrites, hCalls, ?_⟩
    · refine
        { result := ⟨hOk, hOut⟩
          writes := fun p hp => by
            dsimp only [project] at hp
            rw [hWrites, List.mem_filter, List.mem_map] at hp
            rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
            rw [List.mem_range] at hk
            exact Or.inl (within_of_add hent.2.2.2.1 hk)
          reads := fun p hp => by
            dsimp only [project] at hp
            rw [hReads, List.mem_filter, List.mem_singleton] at hp
            rcases hp with ⟨rfl, _⟩
            rw [← addr_add_nat a.validator 48 (by have := hent.2.1; unfold Fits at this; omega)]
            exact Or.inl (within_of_add hent.2.1 (by omega))
          unchanged := fun p hnw _ hnst => hUnch p hnw hnst
          rollback := fun hnz => absurd hOk hnz
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [project] at hc; rw [hCalls] at hc; simp at hc; subst hc
            simp [spec, Lantern.Reference.GetMaxEffectiveBalance.spec]
          stack := by simpa [project, ← hbound, hb40] using hStack
          steps := by simp [project, hlen, stepBound]
          effects := rfl }
    · simp [project, hlen, hComp]
  · -- Case 2: not compounding (`je` taken at 0x22 -> 0x2e, 20 steps total)
    have hCompF : Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ = false :=
      Bool.eq_false_iff.mpr hComp
    have hzfT : p2.flags.zf = true := by rw [hp2_zf, hCompF]; rfl
    have hp3_pc : p3.rip = e.base + BitVec.ofNat 64 46 := by
      change (X86.step i22 p2).rip = _
      rw [hrip_p3, hzfT]; simp only [↓reduceIte]
      rw [hp2_pc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp3_load : bytesLoaded (linkedBytes disp) e.base p3.mem := by
      change bytesLoaded _ _ (X86.step i22 p2).mem; rw [hmem_p3]; exact hp2_load
    have hp3_mem : p3.mem = fc2.mem := by
      change (X86.step i22 p2).mem = _; rw [hmem_p3]; exact hp2_mem
    have hp3_rsp : p3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
      change (X86.step i22 p2).regs.get .rsp = _; rw [hregs_p3]; exact hp2_rsp
    have hp3_df : p3.flags.df = false := by
      change (X86.step i22 p2).flags.df = false
      rw [hdf_p3, hdf_p2, hdf_p1, hfc2_df]
    have hp3_rax : p3.regs.get .rax = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
      rw [maxEffectiveBalance_eq a.preset m a.validator 0, hCompF]
      change (X86.step i22 p2).regs.get .rax = _
      rw [hregs_p3]; simpa using hp2_rax
    have hp3_saved : ∀ g ∈ sysvCalleeSaved, p3.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
      change (X86.step i22 p2).regs.get g = _
      rw [hregs_p3]
      change (X86.step i1c p1).regs.get g = _
      rw [hregs_p2]
      change (X86.step i12 fc2).regs.get g = _
      rw [hother_p1 g hne_rax]
      exact hfc2_saved g hg
    obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hOut, hUnch, hOk, hRet,
      hreadsTail, hwritesTail, hnocallTail, hstkTail⟩ :=
      hTail p3 hlive_p3 hp3_pc hp3_rsp hp3_df hp3_rax hp3_saved hp3_load hp3_mem
    let preTrace : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08)]
    let postTrace : List (Val × Instr) :=
      [(fc2.rip, i12), (p1.rip, i1c), (p2.rip, i22)] ++ trTail
    let trace : List (Val × Instr) :=
      preTrace ++ ((s3.rip, i0d disp) :: (trC2 ++ postTrace))
    have hrunPost : Run e.fetch fc2 postTrace f :=
      .step hfc2_live hf_fc2
        (.step hlive_p1 hf_p1
          (.step hlive_p2 hf_p2 hrunTail))
    have hclPost : closes 0 postTrace = true := by
      simp only [postTrace, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact hclTail
    have hrunMid : Run e.fetch s3 ((s3.rip, i0d disp) :: (trC2 ++ postTrace)) f :=
      .step hlive3 hf3 (hs4_eq ▸ run_append hrunC2_lifted hrunPost)
    have hrun : Run e.fetch e.cpu trace f :=
      .step hadm.live hf0
        (.step hlive1 hf1
          (.step hlive2 hf2 hrunMid))
    have hcl : closes 0 trace = true := by
      simp only [trace, preTrace, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl),
          closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact closes_call_append (by rfl) (by rfl) hclC2 hclPost
    have hlen : trace.length = 20 := by
      simp [trace, preTrace, postTrace, hlenC2, hlenTail]
    have hfc2_obs : List.foldl (fun st i => X86.step i st) s4 (trC2.map Prod.snd) = fc2 :=
      run_foldl_eq hrunC2_lifted
    have hobs_split : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] ++
          observe s4 (trC2.map Prod.snd) ++
          [(fc2, i12), (p1, i1c), (p2, i22)] ++
          observe p3 (trTail.map Prod.snd) := by
      have h1 : trace.map Prod.snd =
          [i00, i04, i08, i0d disp] ++ (trC2.map Prod.snd ++ ([i12, i1c, i22] ++ trTail.map Prod.snd)) := by
        simp [trace, preTrace, postTrace, List.map_append, List.map_cons]
      rw [h1]
      simp only [observe_append]
      have ha : observe e.cpu [i00, i04, i08, i0d disp] = [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] := rfl
      have hb : List.foldl (fun s i => X86.step i s) e.cpu [i00, i04, i08, i0d disp] = s4 := by
        simp [hs4_eq]
      have hc : observe fc2 [i12, i1c, i22] = [(fc2, i12), (p1, i1c), (p2, i22)] := rfl
      have hd : List.foldl (fun s i => X86.step i s) fc2 [i12, i1c, i22] = p3 := rfl
      rw [ha, hb, hfc2_obs, hc, hd]; simp only [List.append_assoc]
    have hreads_pre : (accessList [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)]).filter (·.write == false) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, i00, i04, i08]
    have hwrites_pre : (accessList [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)]).filter (·.write == true) =
        [⟨true, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        i04, BitVec.add_zero]
      exact ⟨hs1_rsp, by rw [hs3_rsp, val_sub_24_sub_8]⟩
    have hreads_mid : (accessList [(fc2, i12), (p1, i1c), (p2, i22)]).filter (·.write == false) =
        [⟨false, e.cpu.regs.get .rsp - 16#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        i1c, hp1_rsp, val_sub_24_add_8]
    have hwrites_mid : (accessList [(fc2, i12), (p1, i1c), (p2, i22)]).filter (·.write == true) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, i12, i1c, i22]
    have hReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes
      rw [hobs_split]
      have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
        fun xs ys => by simp [accessList, List.flatMap_append]
      rw [hacc, hacc, hacc]
      simp only [List.flatMap_append, List.filter_append]
      rw [hreads_pre, hreadsC2, hreads_mid, hreadsTail]
      have hnil1 : ((([⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [hs4_rsp]; exact hstackIn j (by omega)
      have hnil2 : ((([⟨false, e.cpu.regs.get .rsp - 16#64, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [val_sub_16_add_j]; exact hstackIn (16 + j) (by omega)
      have hnil3 : ((([⟨false, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] :
          List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only at hj
        · rw [val_sub_24_add_j]; exact hstackIn (8 + j) (by omega)
        · rw [val_rsp_add_j]; exact hstackIn (32 + j) (by omega)
      have hrdi48 : s4.regs.get .rdi + 48#64 = addr (a.validator + 48) := by
        rw [hs4_rdi]; apply BitVec.eq_of_toNat_eq
        have hv := hent.2.1; unfold Fits at hv
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      rw [hnil2, hnil3]
      have hcons : ([⟨false, s4.regs.get .rdi + 48#64, 1⟩, ⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess) =
          [⟨false, s4.regs.get .rdi + 48#64, 1⟩] ++ [⟨false, s4.regs.get .rsp, 8⟩] := rfl
      rw [hcons, List.flatMap_append, List.filter_append, hnil1]
      simp [DataAccess.addresses, hrdi48]
    have hWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes
      rw [hobs_split]
      have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
        fun xs ys => by simp [accessList, List.flatMap_append]
      rw [hacc, hacc, hacc]
      simp only [List.flatMap_append, List.filter_append]
      rw [hwrites_pre, hwritesC2, hwrites_mid, hwritesTail]
      have hnil1 : ((([⟨true, e.cpu.regs.get .rsp - 24#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32#64, 8⟩] :
          List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> dsimp only at hj
        · rw [val_sub_24_add_j]; exact hstackIn (8 + j) (by omega)
        · exact hstackIn j (by omega)
      have hnil2 : ((([⟨true, s4.regs.get .rsi, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd; subst hd; dsimp only at hj
        rw [hs4_rsi, val_sub_16_add_j]; exact hstackIn (16 + j) (by omega)
      rw [hnil1, hnil2]
      simp [DataAccess.addresses]
    have hCalls : calls e (observe e.cpu (trace.map Prod.snd)) =
        ["lantern_has_compounding_withdrawal_credential"] := by
      unfold calls
      rw [hobs_split]
      have hc_c2 : (observe s4 (trC2.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        exact callName_none_of_not_call e x.1 x.2 (hnocallC2 x hx)
      have hc_tail : (observe p3 (trTail.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        exact callName_none_of_not_call e x.1 x.2 (hnocallTail x hx)
      have hc_s3 : callName e s3 (i0d disp) = some "lantern_has_compounding_withdrawal_credential" := by
        unfold callName; dsimp only
        have ht : s3.rip + BitVec.ofNat 64 5 + disp = c2Base := by
          rw [hs3_pc, BitVec.add_assoc e.base,
            show BitVec.ofNat 64 13 + BitVec.ofNat 64 5 = 18#64 from rfl]
          dsimp only [disp]; rw [BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
        rw [ht, hC2Name]
      have hc_pre : ([(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d disp)] : List (Cpu × Instr)).filterMap
          (fun x => callName e x.1 x.2) = ["lantern_has_compounding_withdrawal_credential"] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          show callName e e.cpu i00 = none from rfl,
          show callName e s1 i04 = none from rfl,
          show callName e s2 i08 = none from rfl, hc_s3]
      have hc_mid : ([(fc2, i12), (p1, i1c), (p2, i22)] : List (Cpu × Instr)).filterMap
          (fun x => callName e x.1 x.2) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          show callName e fc2 i12 = none from rfl,
          show callName e p1 i1c = none from rfl,
          show callName e p2 i22 = none from rfl]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, hc_pre, hc_c2, hc_mid, hc_tail]
      rfl
    have hStack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 40 := by
      apply stackUse_le_of_all
      intro x hx
      rw [hobs_split] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · rcases h1 with rfl | rfl | rfl | rfl
        · rw [val_rsp_diff_8 _ hrsp0_le]; omega
        · rw [hs1_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hs2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hs3_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
      · rw [hrspC2 x h2, hs4_rsp, val_rsp_diff_40 _ hrsp0_ge hrsp0_le]; omega
      · rcases h3 with rfl | rfl | rfl
        · rw [hfc2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hp1_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
        · rw [hp2_rsp, val_rsp_diff_32 _ hrsp0_ge hrsp0_le]; omega
      · rcases hstkTail x h4 with h32 | h8 <;> omega
    refine ⟨f, trace, hrun, hcl, ?_, hRet, hReads, hWrites, hCalls, ?_⟩
    · refine
        { result := ⟨hOk, hOut⟩
          writes := fun p hp => by
            dsimp only [project] at hp
            rw [hWrites, List.mem_filter, List.mem_map] at hp
            rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
            rw [List.mem_range] at hk
            exact Or.inl (within_of_add hent.2.2.2.1 hk)
          reads := fun p hp => by
            dsimp only [project] at hp
            rw [hReads, List.mem_filter, List.mem_singleton] at hp
            rcases hp with ⟨rfl, _⟩
            rw [← addr_add_nat a.validator 48 (by have := hent.2.1; unfold Fits at this; omega)]
            exact Or.inl (within_of_add hent.2.1 (by omega))
          unchanged := fun p hnw _ hnst => hUnch p hnw hnst
          rollback := fun hnz => absurd hOk hnz
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [project] at hc; rw [hCalls] at hc; simp at hc; subst hc
            simp [spec, Lantern.Reference.GetMaxEffectiveBalance.spec]
          stack := by simpa [project, ← hbound, hb40] using hStack
          steps := by simp [project, hlen, stepBound]
          effects := rfl }
    · simp [project, hlen, hCompF]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁, hrun₁, hcl₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂, hrun₂, hcl₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr₁', hr₁', hc₁', rfl⟩
  rcases hex2 with ⟨tr₂', hr₂', hc₂', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hr₁' hc₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hr₂' hc₂'
  rcases hpub with ⟨hbase, hts, heo, hbd, hrip, hrsp, _, _⟩
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  have hstack_eq : ∀ p, decide (stack e₁' p) = decide (stack e₂' p) := by
    intro p; congr 1; exact propext (by simp only [stack, stackLow, e₁', e₂', hrsp, hbd])
  have hcode_eq : ∀ p, decide (code e₁' p) = decide (code e₂' p) := by
    intro p; congr 1; exact propext (by simp only [code, e₁', e₂', hbase, hts])
  have hm_eq : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) :=
    hnonsec (addr (a.validator + 48)) (by rw [← addr_add_nat a.validator 48 (by have := hent1.2.1; unfold Fits at this; omega)]; exact within_of_add hent1.2.1 (by omega)) not_false
  have hcomp_eq :
      Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m₁ ⟨a.validator, 0⟩ =
      Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool m₂ ⟨a.validator, 0⟩ := by
    rw [Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
        Lantern.Reference.HasCompoundingWithdrawalCredential.hasCompoundingBool_eq, hm_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (project e₁' f₁' tr₁).reads = (project e₂' f₂' tr₂).reads
    rw [hreads₁, hreads₂]
    exact List.filter_congr fun p _ => by rw [hstack_eq p, hcode_eq p]
  · change (project e₁' f₁' tr₁).writes = (project e₂' f₂' tr₂).writes
    rw [hwrites₁, hwrites₂]
    exact List.filter_congr fun p _ => by rw [hstack_eq p, hcode_eq p]
  · rw [hcalls₁, hcalls₂]
  · simp [project]
  · rw [hsteps₁, hsteps₂, hcomp_eq]

section Witness

def wBase : Val := 0x1000#64
def wC2Base : Val := 0x2000#64
def wC3Base : Val := 0x3000#64
def wDisp : Val := wC2Base - (wBase + 18#64)
def wDisp3 : Val := wC3Base - (wC2Base + 9#64)
def wRsp : Val := 0x10008#64
def wArgs : Args := ⟨.mainnet, 0x20000, 0x21000⟩

def wMem : Mem :=
  let m0 : Mem :=
    { bytes :=
        (mkCodeMem wBase (linkedBytes wDisp)).bytes ++
        (mkCodeMem wC2Base (c2LinkedBytes1 wDisp3)).bytes ++
        (mkCodeMem wC3Base c3Bytes).bytes }
  m0.writeN wRsp 0x4000#64 8

def wCpu : Cpu :=
  let r0 : Regs := default
  let r1 := r0.set .rdi (BitVec.ofNat 64 wArgs.validator)
  let r2 := r1.set .rsi (BitVec.ofNat 64 wArgs.out)
  let r3 := r2.set .rsp wRsp
  { (default : Cpu) with rip := wBase, regs := r3, mem := wMem }

def wAuth : Authority :=
  { readable := fun _ => True
    writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp - 32#64)).toNat < 40
    executable := fun p =>
      (p - wBase).toNat < bytes0.size ∨
      (p - wC2Base).toNat < c2Bytes1.size ∨
      (p - wC3Base).toNat < c3Bytes.size }

def wEnv : Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch (linkedBytes wDisp) (instrAt wDisp) wBase
      (c2CombinedFetch (c2LinkedBytes1 wDisp3) (c2InstrAt1 wDisp3) wC2Base wC3Base)
    loaded := fun mem =>
      bytesLoaded (linkedBytes wDisp) wBase mem ∧
      bytesLoaded (c2LinkedBytes1 wDisp3) wC2Base mem ∧
      bytesLoaded c3Bytes wC3Base mem
    valid := True
    calleeName := fun p =>
      if p == wC2Base then "lantern_has_compounding_withdrawal_credential"
      else if p == wC3Base then "lantern_is_compounding_withdrawal_credential"
      else ""
    cpu := wCpu
    authority := wAuth
    bound := 40
    entryOffset := 0 }

theorem wLoad0 : bytesLoaded (linkedBytes wDisp) wBase wMem := by
  refine ⟨by decide, fun k => ⟨?_, ?_⟩⟩
  · have hDec : ∀ j : Fin (linkedBytes wDisp).size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin (linkedBytes wDisp).size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 ((linkedBytes wDisp)[j.val]).toNat := by decide
    exact hDec k

theorem wLoad2 : bytesLoaded (c2LinkedBytes1 wDisp3) wC2Base wMem := by
  refine ⟨by decide, fun k => ⟨?_, ?_⟩⟩
  · have hDec : ∀ j : Fin (c2LinkedBytes1 wDisp3).size, canonical (wC2Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin (c2LinkedBytes1 wDisp3).size,
        wMem.read (wC2Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 ((c2LinkedBytes1 wDisp3)[j.val]).toNat := by decide
    exact hDec k

theorem wLoad3 : bytesLoaded c3Bytes wC3Base wMem := by
  refine ⟨by decide, fun k => ⟨?_, ?_⟩⟩
  · have hDec : ∀ j : Fin c3Bytes.size, canonical (wC3Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c3Bytes.size,
        wMem.read (wC3Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c3Bytes[j.val]).toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read, wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide, ?_⟩
    right; decide
  · refine ⟨⟨rfl, rfl, rfl, wC2Base, wC3Base, by decide, rfl, ?_, ?_, Or.inr ⟨by decide, ?_, ?_, ?_, rfl, rfl⟩⟩, ?_, rfl⟩
    · intro p hp
      refine ⟨trivial, Or.inr (Or.inr hp), ?_⟩
      rw [c3Bytes_size] at hp
      intro hw
      rcases hw with hw | hw
      · unfold Within wArgs at hw; dsimp only at hw; dsimp only [wC3Base] at hp; bv_omega
      · dsimp only [wRsp, wC3Base] at hw hp; bv_omega
    · intro p hc hp
      change (p - wBase).toNat < bytes0.size at hc
      rw [bytes0_size] at hc; rw [c3Bytes_size] at hp
      dsimp only [wBase, wC3Base] at hc hp; bv_omega
    · intro p hp
      refine ⟨trivial, Or.inr (Or.inl hp), ?_⟩
      rw [c2Bytes1_size] at hp
      intro hw
      rcases hw with hw | hw
      · unfold Within wArgs at hw; dsimp only at hw; dsimp only [wC2Base] at hp; bv_omega
      · dsimp only [wRsp, wC2Base] at hw hp; bv_omega
    · intro p hc hp
      change (p - wBase).toNat < bytes0.size at hc
      rw [bytes0_size] at hc; rw [c2Bytes1_size] at hp
      dsimp only [wBase, wC2Base] at hc hp; bv_omega
    · intro p hp2 hp3
      rw [c2Bytes1_size] at hp2; rw [c3Bytes_size] at hp3
      dsimp only [wC2Base, wC3Base] at hp2 hp3; bv_omega
    · refine
        { valid := trivial
          loaded := ⟨wLoad0, wLoad2, wLoad3⟩
          live := rfl
          pc := rfl
          memory := fun _ => rfl
          argCount := by decide
          argFit := by
            intro x hx
            simp only [argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList, wArgs,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> omega
          argValues := by
            intro i hi
            match i with
            | 0 => decide +revert
            | 1 => decide +revert
            | _ + 2 => change _ < 2 at hi; omega
          direction := rfl
          aligned := by decide
          stackFits := by decide
          returnCanonical := by decide
          stackApart := ?_
          dataApart := ?_
          codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
          stackPerm := fun p hs => ⟨trivial, Or.inr hs⟩
          readPerm := fun _ _ => trivial
          writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
      · intro p hstk
        change (p - (wRsp + 8 - BitVec.ofNat 64 40)).toNat < 40 at hstk
        rw [val_sub_diff_40] at hstk
        unfold wRsp at hstk
        refine ⟨?_, ?_, ?_⟩
        · intro hc; change (p - wBase).toNat < bytes0.size at hc; rw [bytes0_size] at hc; unfold wBase at hc; bv_omega
        · change ¬Within wArgs.validator 128 p; unfold Within wArgs; dsimp only; bv_omega
        · change ¬Within wArgs.out 8 p; unfold Within wArgs; dsimp only; bv_omega
      · intro p hw hc
        change Within wArgs.out 8 p at hw
        change (p - wBase).toNat < bytes0.size at hc
        rw [bytes0_size] at hc
        unfold Within wArgs at hw; dsimp only at hw
        unfold wBase at hc
        bv_omega

end Witness

end Lantern.X86_64.lantern_get_max_effective_balance
