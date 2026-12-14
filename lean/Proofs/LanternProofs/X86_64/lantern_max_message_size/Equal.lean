import LanternReference.CompressedLen
import LanternReference.MaxMessageSize
import LanternModels.X86_64.lantern_compressed_lenImage
import LanternModels.X86_64.lantern_max_message_sizeImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_compressed_len.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_max_message_size` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`,
all 3 OSes `linux`/`windows`/`macos`), calling `lantern_compressed_len` at `+0xa`.
-/
namespace Lantern.X86_64.lantern_max_message_size

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_max_message_size
open Lantern.Reference
open Lantern.Reference.MaxMessageSize
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.MaxMessageSize.spec
abbrev argsList := Lantern.Reference.MaxMessageSize.argsList

def stepBound : Memory → Args → Nat := fun _ _ => 20

private abbrev i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0x150#64 }), 7⟩
private abbrev i7  : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩
private abbrev i10 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i15 : Instr := ⟨.jcc .b 0x1a#64, 2⟩
private abbrev i17 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 0x400#64), 6⟩
private abbrev i23 : Instr := ⟨.jcc .b 0x12#64, 2⟩
private abbrev i25 : Instr := ⟨.mov .d (.reg .rcx) (.imm 0x100000#64), 5⟩
private abbrev i30 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private abbrev i33 : Instr := ⟨.cmov .b .q .rax (.reg .rcx), 4⟩
private abbrev i37 : Instr := ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩
private abbrev i40 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i42 : Instr := ⟨.ret, 1⟩
private abbrev i43 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev i48 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 7  => some i7
  | 10 => some (i10 disp)
  | 15 => some i15
  | 17 => some i17
  | 23 => some i23
  | 25 => some i25
  | 30 => some i30
  | 33 => some i33
  | 37 => some i37
  | 40 => some i40
  | 42 => some i42
  | 43 => some i43
  | 48 => some i48
  | _  => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[
    (0x48 : UInt8), (0x8b : UInt8), (0x87 : UInt8), (0x50 : UInt8), (0x01 : UInt8), (0x00 : UInt8), (0x00 : UInt8),
    (0x48 : UInt8), (0x89 : UInt8), (0xf7 : UInt8),
    (0xe8 : UInt8),
    UInt8.ofNat disp.toNat,
    UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16),
    UInt8.ofNat (disp.toNat >>> 24),
    (0x72 : UInt8), (0x1a : UInt8),
    (0x48 : UInt8), (0x05 : UInt8), (0x00 : UInt8), (0x04 : UInt8), (0x00 : UInt8), (0x00 : UInt8),
    (0x72 : UInt8), (0x12 : UInt8),
    (0xb9 : UInt8), (0x00 : UInt8), (0x00 : UInt8), (0x10 : UInt8), (0x00 : UInt8),
    (0x48 : UInt8), (0x39 : UInt8), (0xc8 : UInt8),
    (0x48 : UInt8), (0x0f : UInt8), (0x42 : UInt8), (0xc1 : UInt8),
    (0x48 : UInt8), (0x89 : UInt8), (0x07 : UInt8),
    (0x31 : UInt8), (0xc0 : UInt8),
    (0xc3 : UInt8),
    (0xb8 : UInt8), (0x04 : UInt8), (0x00 : UInt8), (0x00 : UInt8), (0x00 : UInt8),
    (0xc3 : UInt8)
  ]

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 49 := rfl
private theorem bytes0_size : bytes0.size = 49 := rfl

private abbrev cBytes : ByteArray := Lantern.Models.X86_64.lantern_compressed_len.bytes0
private abbrev cInstrAt : Nat → Option Instr := Lantern.Proofs.X86_64.lantern_compressed_len.instrAt
private theorem cBytes_size : cBytes.size = 23 := rfl

def combinedFetch (disp callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp) (instrAt disp) callerBase s with
  | some i => some i
  | none => fetchAt cBytes cInstrAt calleeBase s

def HasCallee (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 15#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    canonical calleeBase = true ∧
    calleeBase.toNat + cBytes.size ≤ 2 ^ 64 ∧
    e.calleeName calleeBase = "lantern_compressed_len" ∧
    (∀ q, (q - calleeBase).toNat < cBytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < cBytes.size)) ∧
    e.fetch = combinedFetch disp e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      bytesLoaded cBytes calleeBase mem)

def fixEnv (e : Env) : Prop :=
  HasCallee e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    n < (linkedBytes disp).size := by
  by_cases hlt : n < 49
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem cInstrAt_lt {n : Nat} {i : Instr} (h : cInstrAt n = some i) :
    n < cBytes.size := by
  by_cases hlt : n < 23
  · rw [cBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cInstrAt, Lantern.Proofs.X86_64.lantern_compressed_len.instrAt] at h

private theorem fetchAt_callee_lift (disp base calleeBase : Val)
    (hdisj : ∀ q, (q - base).toNat < bytes0.size → ¬((q - calleeBase).toNat < cBytes.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt cBytes cInstrAt calleeBase s = some i) :
    combinedFetch disp base calleeBase s = some i := by
  have hmemC : (s.rip - calleeBase).toNat < cBytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact cInstrAt_lt hi
  have hnone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins =>
      have hlt : (s.rip - base).toNat < bytes0.size := by
        rw [bytes0_size, ← linkedBytes_size disp]; exact instrAt_lt hi
      exact absurd hmemC (hdisj s.rip hlt)
  simp [combinedFetch, hnone, hf]

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem combinedFetch_of_callee {disp callerBase calleeBase : Val}
    (hdisj : ∀ s, fetchAt (linkedBytes disp) (instrAt disp) callerBase s = none)
    {s : Cpu} {i : Instr} (hc : fetchAt cBytes cInstrAt calleeBase s = some i) :
    combinedFetch disp callerBase calleeBase s = some i := by
  simp only [combinedFetch, hdisj s, hc]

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

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 0x150#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 0x150#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rsi ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      (s.setReg .q .rdi (s.getReg .q .rsi)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i10 (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i10 disp) s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i10 disp) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_jcc_b_taken (s : Cpu) (disp : Val) (len : Nat)
    (hlive : s.ms = none) (hcf : s.flags.cf = true)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jcc .b disp, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jcc .b disp, len⟩ s = { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
    simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcanon]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_b_fall (s : Cpu) (disp : Val) (len : Nat)
    (hlive : s.ms = none) (hcf : s.flags.cf = false) :
    let s' := X86.step ⟨.jcc .b disp, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jcc .b disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i17 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 6#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + 1024) ∧
    s'.regs.get .rax = s.regs.get .rax + 0x400#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) 0x400#64 s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) 0x400#64)).setRip (s.rip + 6#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, hlive]
  · simp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags]
  · rfl
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.fromResult]
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      Size.bits, getReg_q, uval_q, BitVec.toNat_ofNat]
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]
    simp only [Cpu.setFlags_regs]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 0x100000#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i25 s =
      (s.setReg .d .rcx (Value.trunc .d 0x100000#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i30 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i30 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < (s.regs.get .rcx).toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i30 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rcx) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_i33 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i33 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if Cc.eval .b s.flags then s.regs.get .rcx else s.regs.get .rax) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i33 s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.get .rcx else s.regs.get .rax)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i37 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i37 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rdi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i37 s =
      (s.writeMem .q (s.regs.get .rdi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i40 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i40 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr0 : Value.trunc .d 0#64 = 0#64 := by decide
  have heq : X86.step i40 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0#64 s.undefBit.1 s.flags)).setReg .d .rax 0#64).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr0]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i43 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i43 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i43 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_ret (s : Cpu) (i : Instr) (hi : i.op = .ret) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    cases i with | mk op len =>
      cases hi
      simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp (s.regs.get .rsp + 8#64)
  · intro g hg; exact setReg_q_ne s .rsp g (s.regs.get .rsp + 8#64) hg

/-! ### Callee Execution (`lantern_compressed_len`) -/

private theorem undefBit_ms (s : Cpu) : s.undefBit.2.ms = s.ms := rfl
private theorem undefBit_mem (s : Cpu) : s.undefBit.2.mem = s.mem := rfl
private theorem undefBit_regs (s : Cpu) : s.undefBit.2.regs = s.regs := rfl
private theorem setFlags_ms (s : Cpu) (f : Flags) : (s.setFlags f).ms = s.ms := rfl
private theorem setFlags_mem (s : Cpu) (f : Flags) : (s.setFlags f).mem = s.mem := rfl
private theorem setFlags_regs (s : Cpu) (f : Flags) : (s.setFlags f).regs = s.regs := rfl
private theorem setRip_ms (s : Cpu) (v : BitVec 64) : (s.setRip v).ms = s.ms := rfl
private theorem setMdPair_q_ms (s : Cpu) (q r : Val) : (s.setMdPair .q q r).ms = s.ms := rfl
private theorem setMdPair_q_mem (s : Cpu) (q r : Val) : (s.setMdPair .q q r).mem = s.mem := rfl
private theorem setMdPair_q_flags (s : Cpu) (q r : Val) : (s.setMdPair .q q r).flags = s.flags := rfl
private theorem setMdPair_q_eq (s : Cpu) (q r : Val) :
    s.setMdPair .q q r = (s.setReg .q .rax q).setReg .q .rdx r := rfl

private theorem stackUse_le_16_of_eq (e : Env) (obs : List (Cpu × Instr))
    (h : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp ∨
      x.1.regs.get .rsp = e.cpu.regs.get .rsp - 8#64) :
    stackUse e obs ≤ 16 := by
  refine stackUse_le_of_all e obs 16 ?_
  intro x hx
  rcases h x hx with h0 | h8
  · rw [h0]; bv_omega
  · rw [h8]; bv_omega

private theorem eval_callee (calleeBase : Val) (s : Cpu) (nVal : Nat)
    (hload : bytesLoaded cBytes calleeBase s.mem)
    (hrip : s.rip = calleeBase)
    (hlive : s.ms = none)
    (hrax : s.regs.get .rax = BitVec.ofNat 64 nVal)
    (hn_lt : nVal < 2 ^ 64)
    (hcan_ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run (fetchAt cBytes cInstrAt calleeBase) s tr f ∧
      closes 0 tr = true ∧
      tr.length = (if 2 ^ 64 ≤ nVal + 32 then 7 else 8) ∧
      f.ms = none ∧
      f.mem = s.mem ∧
      f.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      f.flags.df = s.flags.df ∧
      f.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      f.regs.get .rdi = s.regs.get .rdi ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
      f.flags.cf = decide (2 ^ 64 ≤ boundNat nVal) ∧
      (boundNat nVal < 2 ^ 64 → f.regs.get .rax = BitVec.ofNat 64 (boundNat nVal)) ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        x.1.regs.get .rsp = s.regs.get .rsp ∧
        isCall x.2 = false ∧
        (x.2.op = .ret → x.1.regs.get .rsp = s.regs.get .rsp) ∧
        (x.2.op ≠ .ret → ∀ a ∈ accessOf x.2 x.1, a.addresses = [])) := by
  let ci0  : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  let ci3  : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  let ci5  : Instr := ⟨.mov .d (.reg .rcx) (.imm 6#64), 5⟩
  let ci10 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
  let ci13 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 32#64), 4⟩
  let ci17 : Instr := ⟨.jcc .b 3#64, 2⟩
  let ci19 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  let ci22 : Instr := ⟨.ret, 1⟩
  have hf0 : fetchAt cBytes cInstrAt calleeBase s = some ci0 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s 0 ci0 hload (by simpa using hrip) rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step ci0 s := ⟨_, rfl⟩
  have hs1_stop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1_eq : s1 = (s.setReg .q .r8 (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    rw [hs1_def]; simp [X86.step, hs1_stop, ci0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hlive
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq]; rfl
  have hs1_rip : s1.rip = calleeBase + BitVec.ofNat 64 3 := by rw [hs1_eq, hrip]; rfl
  have hs1_df : s1.flags.df = s.flags.df := by rw [hs1_eq]; rfl
  have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 nVal := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_same, getReg_q, hrax]
  have hs1_keep : ∀ g, g ≠ .r8 → s1.regs.get g = s.regs.get g := by
    intro g hg; rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]
  have hs1_load : bytesLoaded cBytes calleeBase s1.mem := hs1_mem ▸ hload
  have hf3 : fetchAt cBytes cInstrAt calleeBase s1 = some ci3 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s1 3 ci3 hs1_load hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step ci3 s1 := ⟨_, rfl⟩
  have hs2_stop : s1.stopped = false := by simp [Cpu.stopped, hs1_live]
  have hs2_tr0 : Value.trunc .d 0#64 = 0#64 := by decide
  have hs2_eq : s2 =
      ((s1.undefBit.2.setFlags (Flags.logic .d 0#64 s1.undefBit.1 s1.flags)).setReg .d .rdx 0#64).setRip
        (s1.rip + 2#64) := by
    rw [hs2_def]; simp [X86.step, hs2_stop, ci3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hs2_tr0]
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_rip : s2.rip = calleeBase + BitVec.ofNat 64 5 := by
    rw [hs2_eq, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_df : s2.flags.df = s1.flags.df := by rw [hs2_eq]; rfl
  have hs2_rdx : s2.regs.get .rdx = 0#64 := by rw [hs2_eq, Cpu.setRip_regs, setReg_d_val]; decide
  have hs2_keep : ∀ g, g ≠ .rdx → s2.regs.get g = s1.regs.get g := by
    intro g hg; rw [hs2_eq, Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl
  have hs2_load : bytesLoaded cBytes calleeBase s2.mem := hs2_mem ▸ hs1_load
  have hf5 : fetchAt cBytes cInstrAt calleeBase s2 = some ci5 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s2 5 ci5 hs2_load hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step ci5 s2 := ⟨_, rfl⟩
  have hs3_stop : s2.stopped = false := by simp [Cpu.stopped, hs2_live]
  have hs3_eq : s3 = (s2.setReg .d .rcx (Value.trunc .d 6#64)).setRip (s2.rip + 5#64) := by
    rw [hs3_def]; simp [X86.step, hs3_stop, ci5, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq]; rfl
  have hs3_rip : s3.rip = calleeBase + BitVec.ofNat 64 10 := by
    rw [hs3_eq, hs2_rip, BitVec.add_assoc]; rfl
  have hs3_df : s3.flags.df = s2.flags.df := by rw [hs3_eq]; rfl
  have hs3_rcx : s3.regs.get .rcx = 6#64 := by rw [hs3_eq, Cpu.setRip_regs, setReg_d_val]; decide
  have hs3_keep : ∀ g, g ≠ .rcx → s3.regs.get g = s2.regs.get g := by
    intro g hg; rw [hs3_eq, Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]
  have hs3_rdx : s3.regs.get .rdx = 0#64 := by rw [hs3_keep .rdx (by decide), hs2_rdx]
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 nVal := by
    rw [hs3_keep .rax (by decide), hs2_keep .rax (by decide), hs1_keep .rax (by decide), hrax]
  have hs3_r8 : s3.regs.get .r8 = BitVec.ofNat 64 nVal := by
    rw [hs3_keep .r8 (by decide), hs2_keep .r8 (by decide), hs1_r8]
  have hs3_load : bytesLoaded cBytes calleeBase s3.mem := hs3_mem ▸ hs2_load
  have hf10 : fetchAt cBytes cInstrAt calleeBase s3 = some ci10 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s3 10 ci10 hs3_load hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step ci10 s3 := ⟨_, rfl⟩
  have hs4_stop : s3.stopped = false := by simp [Cpu.stopped, hs3_live]
  have hhi : s3.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hs3_rdx]
  have ha : s3.readOperand .q (s3.rip + 3#64) (.reg .rcx) = 6#64 := by
    simp [Cpu.readOperand, getReg_q, hs3_rcx]
  have hdiv : Value.divPairU .q (s3.mdHi .q) (s3.getReg .q .rax)
      (s3.readOperand .q (s3.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s3.regs.get .rax).toNat / 6),
        BitVec.ofNat 64 ((s3.regs.get .rax).toNat % 6)) := by
    rw [hhi, ha]; unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h6 : (6#64 : Val).toNat = 6 := rfl
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h6, h0, hbits]
    have hge : ¬ ((s3.regs.get .rax).toNat / 6 ≥ 2 ^ 64) := by
      have := (s3.regs.get .rax).isLt; omega
    simp [hge]
  have hs4_eq : s4 =
      let st1 := s3.undefBit.2
      let st2 := st1.undefBit.2
      let st3 := st2.undefBit.2
      let st4 := st3.undefBit.2
      let st5 := st4.undefBit.2
      let st6 := st5.undefBit.2
      ((st6.setFlags (Flags.divFlags s3.undefBit.1 st1.undefBit.1 st2.undefBit.1
          st3.undefBit.1 st4.undefBit.1 st5.undefBit.1 st6.flags)).setMdPair
        .q (BitVec.ofNat 64 ((s3.regs.get .rax).toNat / 6))
        (BitVec.ofNat 64 ((s3.regs.get .rax).toNat % 6))).setRip (s3.rip + 3#64) := by
    rw [hs4_def]
    simp only [X86.step, hs4_stop, Bool.false_eq_true, ↓reduceIte, ci10, Op.lockIllegal,
      ↓reduceIte]
    rw [hdiv]; rfl
  have hs4_live : s4.ms = none := by
    rw [hs4_eq, setRip_ms, setMdPair_q_ms, setFlags_ms, undefBit_ms, undefBit_ms, undefBit_ms,
      undefBit_ms, undefBit_ms, undefBit_ms]; exact hs3_live
  have hs4_mem : s4.mem = s3.mem := by
    rw [hs4_eq, Cpu.setRip_mem, setMdPair_q_mem, setFlags_mem, undefBit_mem, undefBit_mem, undefBit_mem,
      undefBit_mem, undefBit_mem, undefBit_mem]
  have hs4_rip : s4.rip = calleeBase + BitVec.ofNat 64 13 := by
    rw [hs4_eq, Cpu.setRip_rip, hs3_rip, BitVec.add_assoc]; rfl
  have hs4_df : s4.flags.df = s3.flags.df := by
    rw [hs4_eq, Cpu.setRip_flags, setMdPair_q_flags]; rfl
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (nVal / 6) := by
    rw [hs4_eq, Cpu.setRip_regs, setMdPair_q_eq, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
    rw [hs3_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  have hs4_keep : ∀ g, g ≠ .rax → g ≠ .rdx → s4.regs.get g = s3.regs.get g := by
    intro g hg1 hg2
    rw [hs4_eq, Cpu.setRip_regs, setMdPair_q_eq, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]
    rw [setFlags_regs, undefBit_regs, undefBit_regs, undefBit_regs, undefBit_regs, undefBit_regs, undefBit_regs]
  have hs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 nVal := by
    rw [hs4_keep .r8 (by decide) (by decide), hs3_r8]
  have hs4_load : bytesLoaded cBytes calleeBase s4.mem := hs4_mem ▸ hs3_load
  have hf13 : fetchAt cBytes cInstrAt calleeBase s4 = some ci13 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s4 13 ci13 hs4_load hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step ci13 s4 := ⟨_, rfl⟩
  have hs5_stop : s4.stopped = false := by simp [Cpu.stopped, hs4_live]
  have hs5_eq : s5 = ((s4.setFlags (Flags.add .q (s4.getReg .q .r8) 32#64 s4.flags)).setReg .q .r8
      (Flags.addResult .q (s4.getReg .q .r8) 32#64)).setRip (s4.rip + 4#64) := by
    rw [hs5_def]; simp [X86.step, hs5_stop, ci13, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_live
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_rip : s5.rip = calleeBase + BitVec.ofNat 64 17 := by
    rw [hs5_eq, hs4_rip, BitVec.add_assoc]; rfl
  have hs5_df : s5.flags.df = s4.flags.df := by rw [hs5_eq]; rfl
  have hs5_cf : s5.flags.cf = decide (2 ^ 64 ≤ nVal + 32) := by
    rw [hs5_eq]
    simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q, hs4_r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
    rfl
  have hs5_r8 : s5.regs.get .r8 = BitVec.ofNat 64 (nVal + 32) := by
    rw [hs5_eq, Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q, hs4_r8]
    apply BitVec.eq_of_toNat_eq
    have h32 : (32#64 : Val).toNat = 32 := rfl
    rw [BitVec.toNat_add, h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt, BitVec.toNat_ofNat]
  have hs5_keep : ∀ g, g ≠ .r8 → s5.regs.get g = s4.regs.get g := by
    intro g hg; rw [hs5_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (nVal / 6) := by
    rw [hs5_keep .rax (by decide), hs4_rax]
  have hs5_load : bytesLoaded cBytes calleeBase s5.mem := hs5_mem ▸ hs4_load
  have hs1_rsp : s1.regs.get .rsp = s.regs.get .rsp := hs1_keep .rsp (by decide)
  have hs2_rsp : s2.regs.get .rsp = s.regs.get .rsp := by rw [hs2_keep .rsp (by decide), hs1_rsp]
  have hs3_rsp : s3.regs.get .rsp = s.regs.get .rsp := by rw [hs3_keep .rsp (by decide), hs2_rsp]
  have hs4_rsp : s4.regs.get .rsp = s.regs.get .rsp := by rw [hs4_keep .rsp (by decide) (by decide), hs3_rsp]
  have hs5_rsp : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5_keep .rsp (by decide), hs4_rsp]
  have hs1_rdi : s1.regs.get .rdi = s.regs.get .rdi := hs1_keep .rdi (by decide)
  have hs2_rdi : s2.regs.get .rdi = s.regs.get .rdi := by rw [hs2_keep .rdi (by decide), hs1_rdi]
  have hs3_rdi : s3.regs.get .rdi = s.regs.get .rdi := by rw [hs3_keep .rdi (by decide), hs2_rdi]
  have hs4_rdi : s4.regs.get .rdi = s.regs.get .rdi := by rw [hs4_keep .rdi (by decide) (by decide), hs3_rdi]
  have hs5_rdi : s5.regs.get .rdi = s.regs.get .rdi := by rw [hs5_keep .rdi (by decide), hs4_rdi]
  have hs5_saved : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = s.regs.get g := by
    intro g hg
    have hg1 : g ≠ .r8 := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hg2 : g ≠ .rdx := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hg3 : g ≠ .rcx := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hg4 : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
    rw [hs5_keep g hg1, hs4_keep g hg4 hg2, hs3_keep g hg3, hs2_keep g hg2, hs1_keep g hg1]
  have hs5_mem_eq : s5.mem = s.mem := by rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
  have hs5_df_eq : s5.flags.df = s.flags.df := by rw [hs5_df, hs4_df, hs3_df, hs2_df, hs1_df]
  have hpreRun : Run (fetchAt cBytes cInstrAt calleeBase) s
      [(s.rip, ci0), (s1.rip, ci3), (s2.rip, ci5), (s3.rip, ci10), (s4.rip, ci13)] s5 :=
    .step hlive hf0 (hs1_def ▸ .step hs1_live hf3 (hs2_def ▸ .step hs2_live hf5
      (hs3_def ▸ .step hs3_live hf10 (hs4_def ▸ .step hs4_live hf13 (hs5_def ▸ .nil s5)))))
  have hf17 : fetchAt cBytes cInstrAt calleeBase s5 = some ci17 :=
    fetchAt_of_loaded cBytes cInstrAt calleeBase s5 17 ci17 hs5_load hs5_rip rfl (by decide)
  by_cases hov1 : 2 ^ 64 ≤ nVal + 32
  · have hcf_t : s5.flags.cf = true := by rw [hs5_cf]; exact decide_eq_true hov1
    have hcan22 : canonical (s5.rip + 2#64 + 3#64) = true := by
      have h22 : s5.rip + 2#64 + 3#64 = calleeBase + BitVec.ofNat 64 22 := by
        rw [hs5_rip]; bv_omega
      rw [h22]; exact bytesLoaded_canonical_at hs5_load 22 (by decide)
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step ci17 s5 := ⟨_, rfl⟩
    have hs6_stop : s5.stopped = false := by simp [Cpu.stopped, hs5_live]
    have hs6_eq : s6 = { s5 with rip := s5.rip + 2#64 + 3#64 } := by
      rw [hs6_def]; simp [X86.step, hs6_stop, ci17, Op.lockIllegal, Cc.eval, hcf_t,
        Cpu.setRipChecked, hcan22]
    have hs6_live : s6.ms = none := by rw [hs6_eq]; exact hs5_live
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]
    have hs6_rip : s6.rip = calleeBase + BitVec.ofNat 64 22 := by
      rw [hs6_eq, hs5_rip]; bv_omega
    have hs6_rsp : s6.regs.get .rsp = s.regs.get .rsp := by rw [hs6_eq]; exact hs5_rsp
    have hs6_rdi : s6.regs.get .rdi = s.regs.get .rdi := by rw [hs6_eq]; exact hs5_rdi
    have hs6_df : s6.flags.df = s.flags.df := by rw [hs6_eq]; exact hs5_df_eq
    have hs6_cf : s6.flags.cf = true := by rw [hs6_eq]; exact hcf_t
    have hs6_load : bytesLoaded cBytes calleeBase s6.mem := hs6_mem ▸ hs5_load
    have hf22 : fetchAt cBytes cInstrAt calleeBase s6 = some ci22 :=
      fetchAt_of_loaded cBytes cInstrAt calleeBase s6 22 ci22 hs6_load hs6_rip rfl (by decide)
    obtain ⟨f, hf_def⟩ : ∃ f, f = X86.step ci22 s6 := ⟨_, rfl⟩
    have hcan_ret6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hs6_mem, hs5_mem_eq, hs6_rsp]; exact hcan_ret
    obtain ⟨hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_other⟩ := step_ret s6 ci22 rfl hs6_live hcan_ret6
    rw [← hf_def] at hf_live hf_mem hf_rip hf_df hf_rsp hf_other
    let tr : List (Val × Instr) :=
      [(s.rip, ci0), (s1.rip, ci3), (s2.rip, ci5), (s3.rip, ci10), (s4.rip, ci13),
       (s5.rip, ci17), (s6.rip, ci22)]
    have hrun : Run (fetchAt cBytes cInstrAt calleeBase) s tr f :=
      hpreRun.append (.step hs5_live hf17 (hs6_def ▸ .step hs6_live hf22 (hf_def ▸ .nil f)))
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, ci0, ci3, ci5, ci10, ci13, ci17, ci22]
    have hobs : observe s (tr.map Prod.snd) =
        [(s, ci0), (s1, ci3), (s2, ci5), (s3, ci10), (s4, ci13), (s5, ci17), (s6, ci22)] := by
      simp [tr, observe, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hs6_def]
    have hb_ge : 2 ^ 64 ≤ boundNat nVal := by unfold boundNat CompressedLen.boundNat; omega
    refine ⟨f, tr, hrun, hcl, by simp [tr, hov1], hf_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf_mem, hs6_mem, hs5_mem_eq]
    · rw [hf_rip, hs6_mem, hs5_mem_eq, hs6_rsp]
    · rw [hf_df, hs6_df]
    · rw [hf_rsp, hs6_rsp]
    · rw [hf_other .rdi (by decide), hs6_rdi]
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_other g hgrsp, show s6.regs.get g = s5.regs.get g from by rw [hs6_eq], hs5_saved g hg]
    · have hcf_f : f.flags.cf = s6.flags.cf := by
        rw [hf_def]
        simp [ci22, X86.step, show s6.stopped = false from by simp [Cpu.stopped, hs6_live],
          Op.lockIllegal, Cpu.readMem, hcan_ret6, Cpu.setReg]
      rw [hcf_f, hs6_cf, decide_eq_true hb_ge]
    · intro hlt; omega
    · intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl, fun h => by simp [ci0] at h, fun _ a ha => by simp [ci0, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs1_rsp, rfl, fun h => by simp [ci3] at h, fun _ a ha => by simp [ci3, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs2_rsp, rfl, fun h => by simp [ci5] at h, fun _ a ha => by simp [ci5, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs3_rsp, rfl, fun h => by simp [ci10] at h, fun _ a ha => by simp [ci10, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs4_rsp, rfl, fun h => by simp [ci13] at h, fun _ a ha => by simp [ci13, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs5_rsp, rfl, fun h => by simp [ci17] at h, fun _ a ha => by simp [ci17, accessOf, dataAccesses] at ha⟩
      · exact ⟨hs6_rsp, rfl, fun _ => hs6_rsp, fun h => absurd rfl h⟩
  · have hcf_f : s5.flags.cf = false := by rw [hs5_cf]; exact decide_eq_false hov1
    have hlt1 : nVal + 32 < 2 ^ 64 := by omega
    obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step ci17 s5 := ⟨_, rfl⟩
    have hs6_stop : s5.stopped = false := by simp [Cpu.stopped, hs5_live]
    have hs6_eq : s6 = s5.setRip (s5.rip + 2#64) := by
      rw [hs6_def]; simp [X86.step, hs6_stop, ci17, Op.lockIllegal, Cc.eval, hcf_f]
    have hs6_live : s6.ms = none := by rw [hs6_eq]; exact hs5_live
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]; rfl
    have hs6_rip : s6.rip = calleeBase + BitVec.ofNat 64 19 := by
      rw [hs6_eq, hs5_rip, BitVec.add_assoc]; rfl
    have hs6_rsp : s6.regs.get .rsp = s.regs.get .rsp := by rw [hs6_eq]; exact hs5_rsp
    have hs6_rdi : s6.regs.get .rdi = s.regs.get .rdi := by rw [hs6_eq]; exact hs5_rdi
    have hs6_df : s6.flags.df = s.flags.df := by rw [hs6_eq]; exact hs5_df_eq
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (nVal / 6) := by rw [hs6_eq]; exact hs5_rax
    have hs6_r8 : s6.regs.get .r8 = BitVec.ofNat 64 (nVal + 32) := by rw [hs6_eq]; exact hs5_r8
    have hs6_load : bytesLoaded cBytes calleeBase s6.mem := hs6_mem ▸ hs5_load
    have hf19 : fetchAt cBytes cInstrAt calleeBase s6 = some ci19 :=
      fetchAt_of_loaded cBytes cInstrAt calleeBase s6 19 ci19 hs6_load hs6_rip rfl (by decide)
    obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step ci19 s6 := ⟨_, rfl⟩
    have hs7_stop : s6.stopped = false := by simp [Cpu.stopped, hs6_live]
    have hs7_eq : s7 = ((s6.setFlags (Flags.add .q (s6.getReg .q .rax) (s6.getReg .q .r8) s6.flags)).setReg .q .rax
        (Flags.addResult .q (s6.getReg .q .rax) (s6.getReg .q .r8))).setRip (s6.rip + 3#64) := by
      rw [hs7_def]; simp [X86.step, hs7_stop, ci19, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand]
    have hs7_live : s7.ms = none := by rw [hs7_eq]; exact hs6_live
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq]; rfl
    have hs7_rip : s7.rip = calleeBase + BitVec.ofNat 64 22 := by
      rw [hs7_eq, hs6_rip, BitVec.add_assoc]; rfl
    have hs7_df : s7.flags.df = s6.flags.df := by rw [hs7_eq]; rfl
    have hs7_keep : ∀ g, g ≠ .rax → s7.regs.get g = s6.regs.get g := by
      intro g hg; rw [hs7_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
    have hs7_rsp : s7.regs.get .rsp = s.regs.get .rsp := by rw [hs7_keep .rsp (by decide), hs6_rsp]
    have hs7_rdi : s7.regs.get .rdi = s.regs.get .rdi := by rw [hs7_keep .rdi (by decide), hs6_rdi]
    have hs6_rax_nat : (s6.regs.get .rax).toNat = nVal / 6 := by
      rw [hs6_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs6_r8_nat : (s6.regs.get .r8).toNat = nVal + 32 := by
      rw [hs6_r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
    have hs7_cf : s7.flags.cf = decide (2 ^ 64 ≤ boundNat nVal) := by
      rw [hs7_eq]
      simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
        getReg_q, uval_q, hs6_rax_nat, hs6_r8_nat]
      rw [show Size.q.bits = 64 from rfl,
        show nVal / 6 + (nVal + 32) = boundNat nVal from by
        unfold boundNat CompressedLen.boundNat; omega]
    have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (boundNat nVal) := by
      rw [hs7_eq, Cpu.setRip_regs, setReg_q_same]
      simp only [Flags.addResult, getReg_q, trunc_q]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hs6_rax_nat, hs6_r8_nat, BitVec.toNat_ofNat]
      unfold boundNat CompressedLen.boundNat
      apply congrArg (· % 2 ^ 64)
      omega
    have hs7_load : bytesLoaded cBytes calleeBase s7.mem := hs7_mem ▸ hs6_load
    have hf22 : fetchAt cBytes cInstrAt calleeBase s7 = some ci22 :=
      fetchAt_of_loaded cBytes cInstrAt calleeBase s7 22 ci22 hs7_load hs7_rip rfl (by decide)
    obtain ⟨f, hf_def⟩ : ∃ f, f = X86.step ci22 s7 := ⟨_, rfl⟩
    have hcan_ret7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
      rw [hs7_mem, hs6_mem, hs5_mem_eq, hs7_rsp]; exact hcan_ret
    obtain ⟨hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_other⟩ := step_ret s7 ci22 rfl hs7_live hcan_ret7
    rw [← hf_def] at hf_live hf_mem hf_rip hf_df hf_rsp hf_other
    let tr : List (Val × Instr) :=
      [(s.rip, ci0), (s1.rip, ci3), (s2.rip, ci5), (s3.rip, ci10), (s4.rip, ci13),
       (s5.rip, ci17), (s6.rip, ci19), (s7.rip, ci22)]
    have hrun : Run (fetchAt cBytes cInstrAt calleeBase) s tr f :=
      hpreRun.append (.step hs5_live hf17 (hs6_def ▸ .step hs6_live hf19
        (hs7_def ▸ .step hs7_live hf22 (hf_def ▸ .nil f))))
    have hcl : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, ci0, ci3, ci5, ci10, ci13, ci17, ci19, ci22]
    have hobs : observe s (tr.map Prod.snd) =
        [(s, ci0), (s1, ci3), (s2, ci5), (s3, ci10), (s4, ci13), (s5, ci17), (s6, ci19), (s7, ci22)] := by
      simp [tr, observe, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hs6_def, hs7_def]
    refine ⟨f, tr, hrun, hcl, by simp [tr, hov1], hf_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf_mem, hs7_mem, hs6_mem, hs5_mem_eq]
    · rw [hf_rip, hs7_mem, hs6_mem, hs5_mem_eq, hs7_rsp]
    · rw [hf_df, hs7_df, hs6_df]
    · rw [hf_rsp, hs7_rsp]
    · rw [hf_other .rdi (by decide), hs7_rdi]
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_other g hgrsp, hs7_keep g (by intro h; subst h; simp [sysvCalleeSaved] at hg),
        show s6.regs.get g = s5.regs.get g from by rw [hs6_eq, Cpu.setRip_regs], hs5_saved g hg]
    · have hcf_f : f.flags.cf = s7.flags.cf := by
        rw [hf_def]
        simp [ci22, X86.step, show s7.stopped = false from by simp [Cpu.stopped, hs7_live],
          Op.lockIllegal, Cpu.readMem, hcan_ret7, Cpu.setReg]
      rw [hcf_f, hs7_cf]
    · intro hlt
      have hrax_f : f.regs.get .rax = s7.regs.get .rax := hf_other .rax (by decide)
      rw [hrax_f, hs7_rax]
    · intro x hx
      rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl, fun h => by simp [ci0] at h, fun _ a ha => by simp [ci0, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs1_rsp, rfl, fun h => by simp [ci3] at h, fun _ a ha => by simp [ci3, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs2_rsp, rfl, fun h => by simp [ci5] at h, fun _ a ha => by simp [ci5, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs3_rsp, rfl, fun h => by simp [ci10] at h, fun _ a ha => by simp [ci10, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs4_rsp, rfl, fun h => by simp [ci13] at h, fun _ a ha => by simp [ci13, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs5_rsp, rfl, fun h => by simp [ci17] at h, fun _ a ha => by simp [ci17, accessOf, dataAccesses] at ha⟩
      · exact ⟨hs6_rsp, rfl, fun h => by simp [ci19] at h, fun _ a ha => by simp [ci19, accessOf, dataAccesses, operandAccess] at ha⟩
      · exact ⟨hs7_rsp, rfl, fun _ => hs7_rsp, fun h => absurd rfl h⟩

/-! ### Main Evaluation Helpers -/

private theorem readLE_eq_of_pointwise (m₁ m₂ : Lantern.Reference.Memory) (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) →
      readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    simp only [readLE]
    have h0 : byteAt m₁ a = byteAt m₂ a := by
      simp only [byteAt]; rw [show a = a + 0 from (Nat.add_zero a).symm, h 0 (Nat.zero_lt_succ w)]
    have hrest := readLE_eq_of_pointwise m₁ m₂ (a + 1) w fun j hj => by
      rw [Nat.add_assoc, Nat.add_comm 1 j]; exact h (j + 1) (by omega)
    rw [h0, hrest]

private theorem readSize_q_eq_of_mem_agree (m₁ m₂ : Mem) (p : Val) (hp : Fits p.toNat 8)
    (h : ∀ j < 8, m₁.read (p + BitVec.ofNat 64 j) = m₂.read (p + BitVec.ofNat 64 j)) :
    m₁.readSize .q p = m₂.readSize .q p := by
  have ha : addr p.toNat = p := by simp [addr]
  have h1 : m₁.readSize .q p = BitVec.ofNat 64 (u64At m₁.read p.toNat) := by
    simpa [ha] using readSize_q_eq_ofNat_u64At m₁ m₁.read p.toNat (fun _ => rfl) hp
  have h2 : m₂.readSize .q p = BitVec.ofNat 64 (u64At m₂.read p.toNat) := by
    simpa [ha] using readSize_q_eq_ofNat_u64At m₂ m₂.read p.toNat (fun _ => rfl) hp
  rw [h1, h2]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_eq_of_pointwise
  intro j hj
  have had : addr (p.toNat + j) = p + BitVec.ofNat 64 j := by
    have h1' := addr_add_nat p.toNat j (by unfold Fits at hp; omega)
    rw [ha] at h1'
    exact h1'.symm
  rw [had]
  exact h j hj

private theorem project_status (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).status = (f.regs.get .rax).toNat := rfl

private theorem project_after (e : Env) (f : Cpu) (tr : List (Val × Instr)) :
    (project e f tr).after = f.mem.read := rfl

private theorem mk_guarantees (sb : Lantern.Reference.Memory → Args → Nat)
    (stk : Lantern.Reference.Address → Prop) (m : Lantern.Reference.Memory) (a : Args) (r : Lantern.Contract.Run)
    (h1 : spec.result m a r.status r.after)
    (h2 : ∀ p ∈ r.writes, spec.writable m a p)
    (h3 : ∀ p ∈ r.reads, spec.readable m a p)
    (h4 : ∀ p, ¬spec.writable m a p → ¬stk p → r.after p = m p)
    (h7 : ∀ c ∈ r.calls, c ∈ spec.callees)
    (h8 : r.stack ≤ spec.stackBound .x86_64 m a)
    (h9 : r.steps ≤ sb m a)
    (h10 : r.effects = []) :
    spec.Guarantees .x86_64 sb stk m a r :=
  Lantern.Contract.Spec.Guarantees.mk
    h1
    (fun p hp => Or.inl (h2 p hp))
    (fun p hp => Or.inl (h3 p hp))
    (fun p hnw _ hnstk => h4 p hnw hnstk)
    (fun _ _ hst => by cases hst)
    (fun _ => h10)
    h7
    h8
    h9
    h10

private structure PreExec (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  calleeBase : Val
  s1 : Cpu
  s2 : Cpu
  s3 : Cpu
  fc : Cpu
  trC : List (Val × Instr)
  hrsp0_fits : 16 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
  hfit_stk8 : Fits (e.cpu.regs.get .rsp - 8#64).toNat 8
  hs1_mem : s1.mem = e.cpu.mem
  hs2_mem : s2.mem = s1.mem
  hs3_mem_eq : s3.mem = s2.mem.writeN (addr (e.cpu.regs.get .rsp - 8#64).toNat) (e.base + BitVec.ofNat 64 15) 8
  hfc_mem : fc.mem = s3.mem
  htext : e.textSize = bytes0.size
  hfit_cfg : Fits a.config configSize
  hfit_out : Fits a.out 8
  hrdi0 : e.cpu.regs.get .rdi = addr a.config
  hcname : e.calleeName calleeBase = "lantern_compressed_len"
  hfetch' : e.fetch = combinedFetch (calleeBase - (e.base + 15#64)) e.base calleeBase
  hf0 : e.fetch e.cpu = some i0
  hs1_def : s1 = X86.step i0 e.cpu
  hs1_live : s1.ms = none
  hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp
  hf7 : e.fetch s1 = some i7
  hs2_def : s2 = X86.step i7 s1
  hs2_live : s2.ms = none
  hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp
  hf10 : e.fetch s2 = some (i10 (calleeBase - (e.base + 15#64)))
  hrip_cb : s2.rip + 5#64 + (calleeBase - (e.base + 15#64)) = calleeBase
  hs3_def : s3 = X86.step (i10 (calleeBase - (e.base + 15#64))) s2
  hs3_live : s3.ms = none
  hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 8#64
  hrunC : Run (fetchAt cBytes cInstrAt calleeBase) s3 trC fc
  hclC : closes 0 trC = true
  hlenC : trC.length = (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 7 else 8)
  hfc_live : fc.ms = none
  hfc_rip : fc.rip = e.base + BitVec.ofNat 64 15
  hfc_rsp : fc.regs.get .rsp = e.cpu.regs.get .rsp
  hfc_rdi : fc.regs.get .rdi = addr a.out
  hfc_df_eq : fc.flags.df = false
  hfc_saved_eq : ∀ g ∈ sysvCalleeSaved, fc.regs.get g = e.cpu.regs.get g
  hfc_cf : fc.flags.cf = decide (2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config))
  hfc_rax : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 →
    fc.regs.get .rax = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config))
  hobsC : ∀ x ∈ observe s3 (trC.map Prod.snd),
    x.1.regs.get .rsp = s3.regs.get .rsp ∧ isCall x.2 = false ∧
    (x.2.op = .ret → x.1.regs.get .rsp = s3.regs.get .rsp) ∧
    (x.2.op ≠ .ret → ∀ acc ∈ accessOf x.2 x.1, acc.addresses = [])
  hrunC_lifted : Run e.fetch s3 trC fc
  hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read p = m p
  hfc_loadCaller : bytesLoaded (linkedBytes (calleeBase - (e.base + 15#64))) e.base fc.mem
  hret_fc_eq : fc.mem.readSize .q (fc.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  hcan_ret_fc : canonical (fc.mem.readSize .q (fc.regs.get .rsp)) = true
  hobsPre : observe e.cpu ([(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i10 (calleeBase - (e.base + 15#64)))].map Prod.snd) =
    [(e.cpu, i0), (s1, i7), (s2, i10 (calleeBase - (e.base + 15#64)))]
  hf15 : e.fetch fc = some i15

private def eval_fn_goal (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
    Returned e f ∧
    (project e f trace).reads =
      (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    (project e f trace).writes =
      (if framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 then
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p)))
       else []) ∧
    (project e f trace).calls = ["lantern_compressed_len"] ∧
    (project e f trace).steps =
      3 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 7 else 8) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 3
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 5
         else 9)

private theorem eval_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    Nonempty (PreExec e m a) := by
  rcases hent with ⟨_hcfg_al, _hout_al, hfit_cfg, hfit_out, _hapart⟩
  rcases hfix with ⟨htext, hentry, _hvalid, calleeBase, _hdisp_se, hcan_cb, _hfit_cb,
    hcname, hcauth, hdisjCode, hfetch, hloaded⟩
  let disp : Val := calleeBase - (e.base + 15#64)
  have hfetch' : e.fetch = combinedFetch disp e.base calleeBase := hfetch
  have hloadPair : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
      bytesLoaded cBytes calleeBase e.cpu.mem := by
    have hl := hadm.loaded
    rw [hloaded] at hl
    exact hl
  have hloadCaller0 : bytesLoaded (linkedBytes disp) e.base e.cpu.mem := hloadPair.1
  have hloadCallee0 : bytesLoaded cBytes calleeBase e.cpu.mem := hloadPair.2
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have hrdi0 : e.cpu.regs.get .rdi = addr a.config := by
    simpa [argsList, MaxMessageSize.argsList, sysvArgRegs, addr] using
      hadm.argValues 0 (by simp [argsList, MaxMessageSize.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, MaxMessageSize.argsList, sysvArgRegs, addr] using
      hadm.argValues 1 (by simp [argsList, MaxMessageSize.argsList])
  have hrsp0_fits := hadm.stackFits
  rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl] at hrsp0_fits
  have hmem0 := hadm.memory
  have hfit_payload : Fits (a.config + maxPayloadSizeOffset) 8 := by
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
    omega
  have haddr_payload : addr a.config + 0x150#64 = addr (a.config + maxPayloadSizeOffset) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : a.config < 2 ^ 64 := by omega
    have h2 : a.config + 336 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hval_n : (e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x150#64)) =
      BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hrdi0, haddr_payload]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + maxPayloadSizeOffset) hmem0 hfit_payload
  -- Step 0: mov 0x150(%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base e.cpu 0 i0
      hloadCaller0 hrip0 rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hstep1 := step_i0 e.cpu hadm.live
  rw [← hs1_def] at hstep1
  obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_rax', hs1_other⟩ := hstep1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 7 := by
    rw [hs1_rip', hrip0]; bv_omega
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hs1_rax', hval_n]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by
    rw [hs1_other .rsi (by decide), hrsi0]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_other .rsp (by decide)
  have hs1_loadCaller : bytesLoaded (linkedBytes disp) e.base s1.mem := hs1_mem ▸ hloadCaller0
  have hs1_loadCallee : bytesLoaded cBytes calleeBase s1.mem := hs1_mem ▸ hloadCallee0
  -- Step 1: mov %rsi, %rdi
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s1 7 i7
      hs1_loadCaller hs1_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hstep2 := step_i7 s1 hs1_live
  rw [← hs2_def] at hstep2
  obtain ⟨hs2_live, hs2_mem, hs2_rip', hs2_df, hs2_rdi', hs2_other⟩ := hstep2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 10 := by
    rw [hs2_rip', hs1_rip]; bv_omega
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hs2_other .rax (by decide), hs1_rax]
  have hs2_rdi : s2.regs.get .rdi = addr a.out := by rw [hs2_rdi', hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_other .rsp (by decide), hs1_rsp]
  have hs2_loadCaller : bytesLoaded (linkedBytes disp) e.base s2.mem := hs2_mem ▸ hs1_loadCaller
  have hs2_loadCallee : bytesLoaded cBytes calleeBase s2.mem := hs2_mem ▸ hs1_loadCallee
  -- Step 2: call lantern_compressed_len
  have hf10 : e.fetch s2 = some (i10 disp) := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s2 10 (i10 disp)
      hs2_loadCaller hs2_rip rfl (by rw [linkedBytes_size]; simp)]
  have hrip_cb : s2.rip + 5#64 + disp = calleeBase := by
    rw [hs2_rip]; dsimp only [disp]
    change e.base + BitVec.ofNat 64 10 + 5#64 + (calleeBase - (e.base + 15#64)) = calleeBase
    bv_omega
  have hcan_cb_call : canonical (s2.rip + 5#64 + disp) = true := by rw [hrip_cb]; exact hcan_cb
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step (i10 disp) s2 := ⟨_, rfl⟩
  have hstep3 := step_i10 s2 disp hs2_live hcan_cb_call
  rw [← hs3_def] at hstep3
  obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df, hs3_rsp', hs3_other⟩ := hstep3
  have hs3_rip : s3.rip = calleeBase := hs3_rip'.trans hrip_cb
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by rw [hs3_rsp', hs2_rsp]
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hs3_other .rax (by decide), hs2_rax]
  have hs3_rdi : s3.regs.get .rdi = addr a.out := by
    rw [hs3_other .rdi (by decide), hs2_rdi]
  have hs3_retaddr : s2.rip + 5#64 = e.base + BitVec.ofNat 64 15 := by
    rw [hs2_rip]; bv_omega
  have hstk8_addr : e.cpu.regs.get .rsp - 8#64 = addr (e.cpu.regs.get .rsp - 8#64).toNat := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have hs3_mem_eq : s3.mem = s2.mem.writeN (addr (e.cpu.regs.get .rsp - 8#64).toNat) (e.base + BitVec.ofNat 64 15) 8 := by
    rw [hs3_mem, hs2_rsp, hs3_retaddr, ← hstk8_addr]
  have hfit_stk8 : Fits (e.cpu.regs.get .rsp - 8#64).toNat 8 := by
    unfold Fits; bv_omega
  have hdisj_stk8_caller : ∀ k < 49,
      ¬Within (e.cpu.regs.get .rsp - 8#64).toNat 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hstk : stack e (e.base + BitVec.ofNat 64 k) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
      unfold Within at hw; bv_omega
    have hcode : code e (e.base + BitVec.ofNat 64 k) := by
      unfold code; rw [htext, bytes0_size]; bv_omega
    exact (hadm.stackApart _ hstk).1 hcode
  have hdisj_stk8_callee : ∀ k < cBytes.size,
      ¬Within (e.cpu.regs.get .rsp - 8#64).toNat 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hstk : stack e (calleeBase + BitVec.ofNat 64 k) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
      unfold Within at hw; bv_omega
    have hk' : (calleeBase + BitVec.ofNat 64 k - calleeBase).toNat < cBytes.size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact hk
    exact (hcauth _ hk').2.2 (hadm.stackPerm _ hstk).2
  have hs3_loadCaller : bytesLoaded (linkedBytes disp) e.base s3.mem := by
    refine ⟨hs2_loadCaller.1, fun k => ⟨(hs2_loadCaller.2 k).1, ?_⟩⟩
    rw [hs3_mem_eq]
    rw [writeN_read_outside_within _ _ 8 (e.cpu.regs.get .rsp - 8#64).toNat hfit_stk8 _
      (hdisj_stk8_caller k.val (by simpa [linkedBytes_size] using k.isLt))]
    exact (hs2_loadCaller.2 k).2
  have hs3_loadCallee : bytesLoaded cBytes calleeBase s3.mem := by
    refine ⟨hs2_loadCallee.1, fun k => ⟨(hs2_loadCallee.2 k).1, ?_⟩⟩
    rw [hs3_mem_eq]
    rw [writeN_read_outside_within _ _ 8 (e.cpu.regs.get .rsp - 8#64).toNat hfit_stk8 _
      (hdisj_stk8_callee k.val k.isLt)]
    exact (hs2_loadCallee.2 k).2
  have hs3_ret_slot : s3.mem.readSize .q (s3.regs.get .rsp) = e.base + BitVec.ofNat 64 15 := by
    rw [hs3_rsp, hstk8_addr]
    have h1 := readSize_q_eq_ofNat_u64At s3.mem s3.mem.read (e.cpu.regs.get .rsp - 8#64).toNat (fun _ => rfl) hfit_stk8
    rw [h1, hs3_mem_eq]
    have hu64 : u64At (s2.mem.writeN (addr (e.cpu.regs.get .rsp - 8#64).toNat) (e.base + BitVec.ofNat 64 15) 8).read
        (e.cpu.regs.get .rsp - 8#64).toNat = (e.base + BitVec.ofNat 64 15).toNat := by
      have hr := readLE_writeN s2.mem (e.cpu.regs.get .rsp - 8#64).toNat 8 (e.base + BitVec.ofNat 64 15) hfit_stk8 (by omega)
      rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide, Nat.mod_eq_of_lt (e.base + BitVec.ofNat 64 15).isLt] at hr
      exact hr
    rw [hu64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e.base + BitVec.ofNat 64 15).isLt]
  have hcan_ret_slot : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hs3_ret_slot]
    exact bytesLoaded_canonical_at hs3_loadCaller 15 (by rw [linkedBytes_size]; simp)
  -- Execute callee lantern_compressed_len
  obtain ⟨fc, trC, hrunC, hclC, hlenC, hfc_live, hfc_mem, hfc_rip', hfc_df, hfc_rsp', hfc_rdi',
      hfc_saved, hfc_cf, hfc_rax, hobsC⟩ :=
    eval_callee calleeBase s3 (maxPayloadSizeAt m a.config) hs3_loadCallee hs3_rip hs3_live
      hs3_rax (maxPayloadSizeAt_lt m a.config) hcan_ret_slot
  have hfc_rip : fc.rip = e.base + BitVec.ofNat 64 15 := by rw [hfc_rip', hs3_ret_slot]
  have hfc_rsp : fc.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hfc_rsp', hs3_rsp]; bv_omega
  have hfc_rdi : fc.regs.get .rdi = addr a.out := hfc_rdi'.trans hs3_rdi
  have hfc_df_eq : fc.flags.df = false := by rw [hfc_df, hs3_df, hs2_df, hs1_df, hadm.direction]
  have hfc_saved_eq : ∀ g ∈ sysvCalleeSaved, fc.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hgrdi : g ≠ .rdi := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hfc_saved g hg, hs3_other g hgrsp, hs2_other g hgrdi, hs1_other g hgrax]
  have hAgree : ∀ s i, fetchAt cBytes cInstrAt calleeBase s = some i → e.fetch s = some i := by
    intro s i hf; rw [hfetch']
    exact fetchAt_callee_lift disp e.base calleeBase
      (fun p hp => hdisjCode p (by unfold code; rwa [htext, bytes0_size])) s i hf
  have hrunC_lifted : Run e.fetch s3 trC fc := run_mono hAgree hrunC
  have hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read p = m p := by
    intro p hp
    rw [hfc_mem, hs3_mem_eq]
    have hnw : ¬Within (e.cpu.regs.get .rsp - 8#64).toNat 8 p := by
      intro hw; apply hp; unfold stack stackLow
      rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
      unfold Within at hw; bv_omega
    rw [writeN_read_outside_within _ _ 8 _ hfit_stk8 p hnw, hs2_mem, hs1_mem, hadm.memory]
  have hfc_loadCaller : bytesLoaded (linkedBytes disp) e.base fc.mem := hfc_mem ▸ hs3_loadCaller
  have hret_fc_eq : fc.mem.readSize .q (fc.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hfc_rsp]
    have hfit_rsp : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
    refine readSize_q_eq_of_mem_agree fc.mem e.cpu.mem (e.cpu.regs.get .rsp) hfit_rsp ?_
    intro j hj
    rw [hfc_mem, hs3_mem_eq]
    have hnw : ¬Within (e.cpu.regs.get .rsp - 8#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw; bv_omega
    rw [writeN_read_outside_within _ _ 8 (e.cpu.regs.get .rsp - 8#64).toNat hfit_stk8 _ hnw,
      hs2_mem, hs1_mem]
  have hcan_ret_fc : canonical (fc.mem.readSize .q (fc.regs.get .rsp)) = true := by
    rw [hret_fc_eq]; exact hadm.returnCanonical
  have hobsPre : observe e.cpu ([(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i10 disp)].map Prod.snd) =
      [(e.cpu, i0), (s1, i7), (s2, i10 disp)] := by
    simp [observe, hs1_def, hs2_def]
  have hf15 : e.fetch fc = some i15 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base fc 15 i15
      hfc_loadCaller hfc_rip rfl (by rw [linkedBytes_size]; simp)]
  exact ⟨⟨calleeBase, s1, s2, s3, fc, trC, hrsp0_fits, hfit_stk8, hs1_mem, hs2_mem, hs3_mem_eq,
    hfc_mem, htext, hfit_cfg, hfit_out, hrdi0, hcname, hfetch', hf0, hs1_def, hs1_live, hs1_rsp,
    hf7, hs2_def, hs2_live, hs2_rsp, hf10, hrip_cb, hs3_def, hs3_live, hs3_rsp, hrunC, hclC,
    hlenC, hfc_live, hfc_rip, hfc_rsp, hfc_rdi, hfc_df_eq, hfc_saved_eq, hfc_cf, hfc_rax, hobsC,
    hrunC_lifted, hfc_mem_nonstack, hfc_loadCaller, hret_fc_eq, hcan_ret_fc, hobsPre, hf15⟩⟩

private theorem reads_C_nil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (s3 : Cpu) (trC : List (Val × Instr))
    (hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 8#64)
    (hobsC : ∀ x ∈ observe s3 (trC.map Prod.snd),
      x.1.regs.get .rsp = s3.regs.get .rsp ∧ isCall x.2 = false ∧
      (x.2.op = .ret → x.1.regs.get .rsp = s3.regs.get .rsp) ∧
      (x.2.op ≠ .ret → ∀ acc ∈ accessOf x.2 x.1, acc.addresses = [])) :
    Lantern.Proofs.X86_64.Contract.dataBytes e false (observe s3 (trC.map Prod.snd)) = [] := by
  unfold Lantern.Proofs.X86_64.Contract.dataBytes; rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [accessList, List.mem_flatMap, List.mem_filter] at hp
  rcases hp with ⟨acc, ⟨⟨x, hx, hacc⟩, hwr⟩, hpa⟩
  obtain ⟨_, _, hret_rsp, hnonret⟩ := hobsC x hx
  by_cases hr : x.2.op = .ret
  · have hx_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := (hret_rsp hr).trans hs3_rsp
    have hacc' : accessOf x.2 x.1 = [⟨false, x.1.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hr]
    rw [hacc'] at hacc; simp only [List.mem_singleton] at hacc; subst hacc
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
    rcases hpa with ⟨j, hj, rfl⟩
    have hstk : stack e (x.1.regs.get .rsp + BitVec.ofNat 64 j) := by
      rw [hx_rsp]; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
      bv_omega
    simp [hstk]
  · rw [hnonret hr acc hacc] at hpa; simp at hpa

private theorem writes_C_nil (e : Env) (s3 : Cpu) (trC : List (Val × Instr))
    (hobsC : ∀ x ∈ observe s3 (trC.map Prod.snd),
      x.1.regs.get .rsp = s3.regs.get .rsp ∧ isCall x.2 = false ∧
      (x.2.op = .ret → x.1.regs.get .rsp = s3.regs.get .rsp) ∧
      (x.2.op ≠ .ret → ∀ acc ∈ accessOf x.2 x.1, acc.addresses = [])) :
    Lantern.Proofs.X86_64.Contract.dataBytes e true (observe s3 (trC.map Prod.snd)) = [] := by
  unfold Lantern.Proofs.X86_64.Contract.dataBytes; rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [accessList, List.mem_flatMap, List.mem_filter] at hp
  rcases hp with ⟨acc, ⟨⟨x, hx, hacc⟩, hwr⟩, hpa⟩
  obtain ⟨_, _, _, hnonret⟩ := hobsC x hx
  by_cases hr : x.2.op = .ret
  · have hacc' : accessOf x.2 x.1 = [⟨false, x.1.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hr]
    rw [hacc'] at hacc; simp only [List.mem_singleton] at hacc; subst hacc
    simp at hwr
  · rw [hnonret hr acc hacc] at hpa; simp at hpa

private theorem stack_write_i10_nil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (disp : Val) (s2 : Cpu) (hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp) :
    (((accessOf (i10 disp) s2).filter (·.write == true)).flatMap DataAccess.addresses).filter
      (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
  have hacc : accessOf (i10 disp) s2 = [⟨true, s2.regs.get .rsp - 8#64, 8⟩] := by
    simp [accessOf, dataAccesses]
  rw [hacc]; simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
    List.filter_eq_nil_iff, List.mem_map, List.mem_range]
  rintro p ⟨j, hj, rfl⟩
  have hstk : stack e (s2.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [hs2_rsp]; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
    bv_omega
  simp [hstk]

private theorem stack_read_i10_nil (e : Env) (disp : Val) (s2 : Cpu) :
    (((accessOf (i10 disp) s2).filter (·.write == false)).flatMap DataAccess.addresses).filter
      (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
  have hacc : accessOf (i10 disp) s2 = [⟨true, s2.regs.get .rsp - 8#64, 8⟩] := by
    simp [accessOf, dataAccesses]
  rw [hacc]; simp

private theorem calls_Pre_eq (e : Env) (disp : Val) (calleeBase : Val) (s1 s2 : Cpu)
    (hrip_cb : s2.rip + 5#64 + disp = calleeBase)
    (hcname : e.calleeName calleeBase = "lantern_compressed_len") :
    Lantern.Proofs.X86_64.Contract.calls e [(e.cpu, i0), (s1, i7), (s2, i10 disp)] =
      ["lantern_compressed_len"] := by
  have hc01 : Lantern.Proofs.X86_64.Contract.calls e [(e.cpu, i0), (s1, i7)] = [] :=
    calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl)
  change Lantern.Proofs.X86_64.Contract.calls e ([(e.cpu, i0), (s1, i7)] ++ [(s2, i10 disp)]) = _
  rw [calls_append, hc01, List.nil_append]
  unfold Lantern.Proofs.X86_64.Contract.calls Lantern.Proofs.X86_64.Contract.callName
  simp only [List.filterMap_cons, List.filterMap_nil, i10]
  rw [hrip_cb, hcname]

private theorem reads_Pre_eq (e : Env) (disp : Val) (s1 s2 : Cpu) :
    Lantern.Proofs.X86_64.Contract.dataBytes e false [(e.cpu, i0), (s1, i7), (s2, i10 disp)] =
      (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
  change Lantern.Proofs.X86_64.Contract.dataBytes e false ([(e.cpu, i0)] ++ ([(s1, i7)] ++ [(s2, i10 disp)])) = _
  rw [dataBytes_append, dataBytes_append]
  have h1_nil : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s1, i7)] = [] :=
    dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
      simp [accessList, accessOf, dataAccesses, operandAccess, i7] at hx)
  have h2_nil : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s2, i10 disp)] = [] := by
    unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact stack_read_i10_nil e disp s2
  rw [h1_nil, h2_nil, List.append_nil, List.append_nil]
  unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem writes_Pre_nil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (disp : Val) (s1 s2 : Cpu) (hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp) :
    Lantern.Proofs.X86_64.Contract.dataBytes e true [(e.cpu, i0), (s1, i7), (s2, i10 disp)] = [] := by
  change Lantern.Proofs.X86_64.Contract.dataBytes e true ([(e.cpu, i0)] ++ ([(s1, i7)] ++ [(s2, i10 disp)])) = []
  rw [dataBytes_append, dataBytes_append]
  have h0_nil : Lantern.Proofs.X86_64.Contract.dataBytes e true [(e.cpu, i0)] = [] := by
    unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hacc : accessOf i0 e.cpu = [⟨false, e.cpu.regs.get .rdi + 0x150#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
    rw [hacc]; simp
  have h1_nil : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s1, i7)] = [] :=
    dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
      simp [accessList, accessOf, dataAccesses, operandAccess, i7] at hx)
  have h2_nil : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s2, i10 disp)] = [] := by
    unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact stack_write_i10_nil e m a hbound disp s2 hs2_rsp
  rw [h0_nil, h1_nil, h2_nil]; rfl

private theorem reads_pre_in_readable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_cfg : Fits a.config configSize) (hrdi0 : e.cpu.regs.get .rdi = addr a.config) :
    ∀ p ∈ (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))),
      spec.readable m a p := by
  intro p hp
  simp only [List.mem_filter] at hp
  have hp_acc : p ∈ ((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses := hp.1
  have hacc : accessOf i0 e.cpu = [⟨false, addr a.config + 0x150#64, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi0]
  rw [hacc] at hp_acc
  simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
    List.mem_map, List.mem_range] at hp_acc
  rcases hp_acc with ⟨j, hj, rfl⟩
  dsimp only [Fits, configSize] at hfit_cfg
  dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, configSize]
  have h1 : a.config < 2 ^ 64 := by omega
  have h2 : j < 2 ^ 64 := by omega
  have h3 : a.config + 336 + j < 2 ^ 64 := by omega
  have htonat : (addr a.config + 0x150#64 + BitVec.ofNat 64 j).toNat = a.config + 336 + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h1, show (336 : Nat) % 2 ^ 64 = 336 from by decide,
      Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64),
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  rw [htonat]; omega

private theorem writes_out_in_writable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_out : Fits a.out 8) :
    ∀ p ∈ (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))),
      spec.writable m a p := by
  intro p hp
  simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp.1 with ⟨j, hj, rfl⟩
  exact within_of_add hfit_out hj

private structure OvTail (e : Env) (disp : Val) (start : Cpu) where
  s4 : Cpu
  f : Cpu
  trTail : List (Val × Instr)
  hs4_def : s4 = X86.step i43 start
  hf_def : f = X86.step i48 s4
  hs4_mem : s4.mem = start.mem
  hf_mem : f.mem = s4.mem
  hs4_df : s4.flags.df = start.flags.df
  hf_df : f.flags.df = s4.flags.df
  hs4_rax : s4.regs.get .rax = 4#64
  hs4_other : ∀ g, g ≠ .rax → s4.regs.get g = start.regs.get g
  hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp
  hf_rip : f.rip = s4.mem.readSize .q (s4.regs.get .rsp)
  hf_rsp : f.regs.get .rsp = s4.regs.get .rsp + 8#64
  hf_other : ∀ r, r ≠ .rsp → f.regs.get r = s4.regs.get r
  htrTail_eq : trTail = [(start.rip, i43), (s4.rip, i48)]
  hrunTail : Run e.fetch start trTail f
  hclTail : closes 0 trTail = true

private theorem eval_tail_ov_at43 (e : Env) (disp : Val) (calleeBase : Val) (start : Cpu)
    (hfetch' : e.fetch = combinedFetch disp e.base calleeBase)
    (hstart_live : start.ms = none)
    (hstart_rip : start.rip = e.base + BitVec.ofNat 64 43)
    (hstart_rsp : start.regs.get .rsp = e.cpu.regs.get .rsp)
    (hstart_load : bytesLoaded (linkedBytes disp) e.base start.mem)
    (hcan_ret_start : canonical (start.mem.readSize .q (start.regs.get .rsp)) = true) :
    Nonempty (OvTail e disp start) := by
  have hf43 : e.fetch start = some i43 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base start 43 i43
      hstart_load hstart_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i43 start := ⟨_, rfl⟩
  have hstep4 := step_i43 start hstart_live
  rw [← hs4_def] at hstep4
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_rax, hs4_other⟩ := hstep4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 48 := by
    rw [hs4_rip', hstart_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_other .rsp (by decide), hstart_rsp]
  have hs4_load : bytesLoaded (linkedBytes disp) e.base s4.mem := hs4_mem ▸ hstart_load
  have hf48 : e.fetch s4 = some i48 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s4 48 i48
      hs4_load hs4_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨f, hf_def⟩ : ∃ f, f = X86.step i48 s4 := ⟨_, rfl⟩
  have hcan_ret4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hs4_mem, hs4_rsp, ← hstart_rsp]; exact hcan_ret_start
  obtain ⟨_hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_other⟩ := step_ret s4 i48 rfl hs4_live hcan_ret4
  rw [← hf_def] at hf_mem hf_rip hf_df hf_rsp hf_other
  let trTail : List (Val × Instr) := [(start.rip, i43), (s4.rip, i48)]
  have hrunTail : Run e.fetch start trTail f :=
    .step hstart_live hf43 (hs4_def ▸ .step hs4_live hf48 (hf_def ▸ .nil f))
  have hclTail : closes 0 trTail = true := by simp [trTail, closes, isReturn, isCall]
  exact ⟨⟨s4, f, trTail, hs4_def, hf_def, hs4_mem, hf_mem,
    hs4_df, hf_df, hs4_rax, hs4_other, hs4_rsp, hf_rip, hf_rsp, hf_other,
    rfl, hrunTail, hclTail⟩⟩

private theorem eval_fn_overflow1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hpre : PreExec e m a) (hov : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨calleeBase, s1, s2, s3, fc, trC, _hrsp0_fits, _hfit_stk8, _hs1_mem, _hs2_mem, _hs3_mem_eq,
    _hfc_mem, _htext, hfit_cfg, hfit_out, hrdi0, hcname, hfetch', hf0, hs1_def, hs1_live, hs1_rsp, hf7,
    hs2_def, hs2_live, hs2_rsp, hf10, hrip_cb, hs3_def, hs3_live, hs3_rsp, hrunC, hclC, hlenC,
    hfc_live, hfc_rip, hfc_rsp, _hfc_rdi, hfc_df_eq, hfc_saved_eq, hfc_cf, _hfc_rax, hobsC,
    hrunC_lifted, hfc_mem_nonstack, hfc_loadCaller, hret_fc_eq, hcan_ret_fc, hobsPre, hf15⟩
  obtain ⟨disp, hdisp_eq⟩ : ∃ d : Val, d = calleeBase - (e.base + 15#64) := ⟨_, rfl⟩
  obtain ⟨trPre, htrPre_eq⟩ : ∃ tp : List (Val × Instr), tp = [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i10 disp)] := ⟨_, rfl⟩
  rw [← hdisp_eq] at hfetch' hf10 hrip_cb hs3_def hfc_loadCaller hobsPre
  have hcf_t : fc.flags.cf = true := by rw [hfc_cf]; exact decide_eq_true hov
  have hcan43 : canonical (fc.rip + 2#64 + 0x1a#64) = true := by
    have h43 : fc.rip + 2#64 + 0x1a#64 = e.base + BitVec.ofNat 64 43 := by
      rw [hfc_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h43]; exact bytesLoaded_canonical_at hfc_loadCaller 43 (by rw [linkedBytes_size]; simp)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i15 fc := ⟨_, rfl⟩
  have hstep15 := step_jcc_b_taken fc 0x1a#64 2 hfc_live hcf_t hcan43
  rw [← hs4_def] at hstep15
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_regs⟩ := hstep15
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 43 := by
    rw [hs4_rip', hfc_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hfc_rsp]
  have hs4_load : bytesLoaded (linkedBytes disp) e.base s4.mem := hs4_mem ▸ hfc_loadCaller
  have hcan_ret4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hs4_mem, hs4_rsp, ← hfc_rsp]; exact hcan_ret_fc
  obtain ⟨⟨s5, f, trTail, hs5_def, hf_def, hs5_mem, hf_mem, hs5_df, hf_df, hs5_rax,
      hs5_other, hs5_rsp, hf_rip, hf_rsp, hf_other, htrTail_eq, hrunTail, hclTail⟩⟩ :=
    eval_tail_ov_at43 e disp calleeBase s4 hfetch' hs4_live hs4_rip hs4_rsp hs4_load hcan_ret4
  let trace : List (Val × Instr) := trPre ++ trC ++ ((fc.rip, i15) :: trTail)
  have hrun_full : Run e.fetch e.cpu trace f := by
    dsimp only [trace]; rw [htrPre_eq, List.append_assoc]
    refine .step hadm.live hf0 (hs1_def ▸ .step hs1_live hf7 (hs2_def ▸ .step hs2_live hf10 (hs3_def ▸ ?_)))
    exact hrunC_lifted.append (.step hfc_live hf15 (hs4_def ▸ hrunTail))
  have hcl_full : closes 0 trace = true := by
    have hcl_post : closes 0 ((fc.rip, i15) :: trTail) = true := by
      rw [htrTail_eq]; simp [closes, isReturn, isCall]
    dsimp only [trace]; rw [List.append_assoc, htrPre_eq]
    change closes 0 ((e.cpu.rip, i0) :: ((s1.rip, i7) :: ((s2.rip, i10 disp) :: (trC ++ ((fc.rip, i15) :: trTail))))) = true
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) hclC hcl_post
  have hobs_post : observe fc (((fc.rip, i15) :: trTail).map Prod.snd) =
      [(fc, i15), (s4, i43), (s5, i48)] := by
    rw [htrTail_eq]; simp [observe, hs4_def, hs5_def]
  have hobs_full : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i7), (s2, i10 disp)] ++
        observe s3 (trC.map Prod.snd) ++ [(fc, i15), (s4, i43), (s5, i48)] := by
    have hrun_C : (trC.map Prod.snd).foldl (fun st i => X86.step i st) s3 = fc :=
      run_foldl_eq hrunC
    have hobs_split : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s3 ((trC ++ ((fc.rip, i15) :: trTail)).map Prod.snd) := by
      have hs3_fold : List.foldl (fun st i => X86.step i st) e.cpu (trPre.map Prod.snd) = s3 := by
        rw [htrPre_eq]; simp [hs1_def, hs2_def, hs3_def]
      dsimp only [trace]; rw [List.append_assoc, List.map_append, observe_append, hs3_fold]
    have hobsPre' : observe e.cpu (trPre.map Prod.snd) = [(e.cpu, i0), (s1, i7), (s2, i10 disp)] := by
      rw [htrPre_eq]; exact hobsPre
    rw [hobs_split, hobsPre', List.map_append, observe_append, hrun_C, hobs_post, ← List.append_assoc]
  have hret_filt := ret_accesses_filtered e s5 i48 rfl
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide)
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide) hs5_rsp
  have hreads_C := reads_C_nil e m a hbound s3 trC hs3_rsp hobsC
  have hwrites_C := writes_C_nil e s3 trC hobsC
  have hreads_exact : (project e f trace).reads =
      (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, hreads_C, reads_Pre_eq]
    have hT : Lantern.Proofs.X86_64.Contract.dataBytes e false [(fc, i15), (s4, i43), (s5, i48)] = [] := by
      change Lantern.Proofs.X86_64.Contract.dataBytes e false (([(fc, i15)] ++ [(s4, i43)]) ++ [(s5, i48)]) = []
      rw [dataBytes_append, dataBytes_append]
      have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
      have h43 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s4, i43)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i43 s4 = [] := rfl
        simp [accessList, hnil] at hx)
      have h48 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s5, i48)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hret_filt.1
      rw [h15, h43, h48]; rfl
    rw [hT, List.append_nil, List.append_nil]
  have hwrites_nil : (project e f trace).writes = [] := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = []
    rw [hobs_full, dataBytes_append, dataBytes_append, writes_Pre_nil e m a hbound disp s1 s2 hs2_rsp, hwrites_C]
    have hT : Lantern.Proofs.X86_64.Contract.dataBytes e true [(fc, i15), (s4, i43), (s5, i48)] = [] := by
      change Lantern.Proofs.X86_64.Contract.dataBytes e true (([(fc, i15)] ++ [(s4, i43)]) ++ [(s5, i48)]) = []
      rw [dataBytes_append, dataBytes_append]
      have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
      have h43 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s4, i43)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i43 s4 = [] := rfl
        simp [accessList, hnil] at hx)
      have h48 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s5, i48)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hret_filt.2
      rw [h15, h43, h48]; rfl
    rw [hT]; rfl
  have hcalls_exact : (project e f trace).calls = ["lantern_compressed_len"] := by
    change Lantern.Proofs.X86_64.Contract.calls e (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, calls_append, calls_append]
    have hcalls_C : Lantern.Proofs.X86_64.Contract.calls e (observe s3 (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => (hobsC x hx).2.1)
    have hcalls_T : Lantern.Proofs.X86_64.Contract.calls e [(fc, i15), (s4, i43), (s5, i48)] = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl)
    rw [hcalls_C, hcalls_T, List.append_nil, List.append_nil]
    exact calls_Pre_eq e disp calleeBase s1 s2 hrip_cb hcname
  have hstack : (project e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hstk_def : (project e f trace).stack = stackUse e (observe e.cpu (trace.map Prod.snd)) := rfl
    rw [hstk_def]; dsimp only [spec, Spec.stackBound]; rw [hobs_full]
    refine stackUse_le_16_of_eq e _ fun x hx => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hxC) | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl hs1_rsp
    · exact Or.inl hs2_rsp
    · exact Or.inr ((hobsC x hxC).1.trans hs3_rsp)
    · exact Or.inl hfc_rsp
    · exact Or.inl hs4_rsp
    · exact Or.inl hs5_rsp
  have hsteps_exact : (project e f trace).steps =
      3 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 7 else 8) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 3
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 5
         else 9) := by
    have hlen_def : (project e f trace).steps = trace.length := rfl
    rw [hlen_def]; dsimp only [trace]; rw [htrPre_eq, htrTail_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenC, hov, ↓reduceIte]
  have hsteps : (project e f trace).steps ≤ stepBound m a := by
    rw [hsteps_exact]; dsimp only [stepBound]; simp only [hov, ↓reduceIte]; split <;> omega
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
    intro p _ hnstk; rw [hf_mem, hs5_mem, hs4_mem]; exact hfc_mem_nonstack p hnstk
  have hres_out : SameBytes m f.mem.read a.out 8 := by
    intro j hj
    have haddr_eq : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := by
      simpa [addr] using (addr_add_nat a.out j (by unfold Fits at hfit_out; omega)).symm
    have hnstk : ¬stack e (addr (a.out + j)) := by
      intro hst
      have hw : Within a.out 8 (addr (a.out + j)) := by rw [haddr_eq]; exact within_of_add hfit_out hj
      exact (hadm.stackApart _ hst).2.2 hw
    have hread : f.mem.read (addr (a.out + j)) = m (addr (a.out + j)) := by
      rw [hf_mem, hs5_mem, hs4_mem]; exact hfc_mem_nonstack _ hnstk
    simp [hread]
  have hstatus : f.regs.get .rax = 4#64 := by rw [hf_other .rax (by decide), hs5_rax]
  have hf_ge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by
    unfold framedNat framingOverhead; omega
  have hres : spec.result m a (project e f trace).status (project e f trace).after := by
    rw [project_status, project_after]
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_overflow hf_ge]
    exact ⟨by rw [hstatus]; rfl, hres_out⟩
  have hret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs5_mem, hs4_mem, hs5_rsp]
      exact (congrArg (fc.mem.readSize .q) hfc_rsp.symm).trans hret_fc_eq
    · rw [hf_rsp, hs5_rsp]; rfl
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_other g hgrsp, hs5_other g hgrax, hs4_regs, hfc_saved_eq g hg]
    · rw [hf_df, hs5_df, hs4_df, hfc_df_eq]
  have hguar := mk_guarantees stepBound (stack e) m a (project e f trace) hres
    (fun p hp => by rw [hwrites_nil] at hp; cases hp)
    (fun p hp => by rw [hreads_exact] at hp; exact reads_pre_in_readable e m a hfit_cfg hrdi0 p hp)
    hunch
    (fun c hc => by rw [hcalls_exact] at hc; simp only [List.mem_singleton] at hc; subst hc; decide)
    hstack hsteps rfl
  refine ⟨f, trace, hrun_full, hcl_full, hguar, hret, hreads_exact, ?_, hcalls_exact, hsteps_exact⟩
  rw [hwrites_nil]; simp [show ¬(framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) by omega]

private theorem eval_fn_overflow2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hpre : PreExec e m a)
    (hb_lt : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64)
    (hf_ge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨calleeBase, s1, s2, s3, fc, trC, _hrsp0_fits, _hfit_stk8, _hs1_mem, _hs2_mem, _hs3_mem_eq,
    _hfc_mem, _htext, hfit_cfg, hfit_out, hrdi0, hcname, hfetch', hf0, hs1_def, hs1_live, hs1_rsp, hf7,
    hs2_def, hs2_live, hs2_rsp, hf10, hrip_cb, hs3_def, hs3_live, hs3_rsp, hrunC, hclC, hlenC,
    hfc_live, hfc_rip, hfc_rsp, _hfc_rdi, hfc_df_eq, hfc_saved_eq, hfc_cf, hfc_rax, hobsC,
    hrunC_lifted, hfc_mem_nonstack, hfc_loadCaller, hret_fc_eq, hcan_ret_fc, hobsPre, hf15⟩
  obtain ⟨disp, hdisp_eq⟩ : ∃ d : Val, d = calleeBase - (e.base + 15#64) := ⟨_, rfl⟩
  obtain ⟨trPre, htrPre_eq⟩ : ∃ tp : List (Val × Instr), tp = [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i10 disp)] := ⟨_, rfl⟩
  rw [← hdisp_eq] at hfetch' hf10 hrip_cb hs3_def hfc_loadCaller hobsPre
  have hcf_f1 : fc.flags.cf = false := by rw [hfc_cf]; exact decide_eq_false (by omega)
  have hfc_rax_val := hfc_rax hb_lt
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i15 fc := ⟨_, rfl⟩
  have hstep15 := step_jcc_b_fall fc 0x1a#64 2 hfc_live hcf_f1
  rw [← hs4_def] at hstep15
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_regs⟩ := hstep15
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 17 := by
    rw [hs4_rip', hfc_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hfc_rsp]
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
    rw [hs4_regs, hfc_rax_val]
  have hs4_load : bytesLoaded (linkedBytes disp) e.base s4.mem := hs4_mem ▸ hfc_loadCaller
  have hf17 : e.fetch s4 = some i17 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s4 17 i17
      hs4_load hs4_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
  have hstep17 := step_i17 s4 hs4_live
  rw [← hs5_def] at hstep17
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_cf', _hs5_rax, hs5_other⟩ := hstep17
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 23 := by
    rw [hs5_rip', hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_other .rsp (by decide), hs4_rsp]
  have hs4_rax_nat : (s4.regs.get .rax).toNat = boundNat (maxPayloadSizeAt m a.config) := by
    rw [hs4_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
  have hs5_cf : s5.flags.cf = true := by
    rw [hs5_cf', hs4_rax_nat]
    exact decide_eq_true (by unfold framedNat framingOverhead at hf_ge; exact hf_ge)
  have hs5_load : bytesLoaded (linkedBytes disp) e.base s5.mem := hs5_mem ▸ hs4_load
  have hf23 : e.fetch s5 = some i23 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s5 23 i23
      hs5_load hs5_rip rfl (by rw [linkedBytes_size]; simp)]
  have hcan43 : canonical (s5.rip + 2#64 + 0x12#64) = true := by
    have h43 : s5.rip + 2#64 + 0x12#64 = e.base + BitVec.ofNat 64 43 := by
      rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h43]; exact bytesLoaded_canonical_at hs5_load 43 (by rw [linkedBytes_size]; simp)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
  have hstep23 := step_jcc_b_taken s5 0x12#64 2 hs5_live hs5_cf hcan43
  rw [← hs6_def] at hstep23
  obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df, hs6_regs⟩ := hstep23
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 43 := by
    rw [hs6_rip', hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
  have hs6_load : bytesLoaded (linkedBytes disp) e.base s6.mem := hs6_mem ▸ hs5_load
  have hcan_ret6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
    rw [hs6_mem, hs5_mem, hs4_mem, hs6_rsp, ← hfc_rsp]; exact hcan_ret_fc
  obtain ⟨⟨s7, f, trTail, hs7_def, hf_def, hs7_mem, hf_mem, hs7_df, hf_df, hs7_rax,
      hs7_other, hs7_rsp, hf_rip, hf_rsp, hf_other, htrTail_eq, hrunTail, hclTail⟩⟩ :=
    eval_tail_ov_at43 e disp calleeBase s6 hfetch' hs6_live hs6_rip hs6_rsp hs6_load hcan_ret6
  let postTail : List (Val × Instr) := [(fc.rip, i15), (s4.rip, i17), (s5.rip, i23)] ++ trTail
  let trace : List (Val × Instr) := trPre ++ trC ++ postTail
  have hrun_full : Run e.fetch e.cpu trace f := by
    dsimp only [trace, postTail]; rw [htrPre_eq, List.append_assoc]
    refine .step hadm.live hf0 (hs1_def ▸ .step hs1_live hf7 (hs2_def ▸ .step hs2_live hf10 (hs3_def ▸ ?_)))
    exact hrunC_lifted.append (.step hfc_live hf15 (hs4_def ▸ .step hs4_live hf17 (hs5_def ▸ .step hs5_live hf23 (hs6_def ▸ hrunTail))))
  have hcl_full : closes 0 trace = true := by
    have hcl_post : closes 0 postTail = true := by
      dsimp only [postTail]; rw [htrTail_eq]; simp [closes, isReturn, isCall]
    dsimp only [trace]; rw [List.append_assoc, htrPre_eq]
    change closes 0 ((e.cpu.rip, i0) :: ((s1.rip, i7) :: ((s2.rip, i10 disp) :: (trC ++ postTail)))) = true
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) hclC hcl_post
  have hobs_post : observe fc (postTail.map Prod.snd) =
      [(fc, i15), (s4, i17), (s5, i23), (s6, i43), (s7, i48)] := by
    dsimp only [postTail]; rw [htrTail_eq]; simp [observe, hs4_def, hs5_def, hs6_def, hs7_def]
  have hobs_full : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i7), (s2, i10 disp)] ++
        observe s3 (trC.map Prod.snd) ++ [(fc, i15), (s4, i17), (s5, i23), (s6, i43), (s7, i48)] := by
    have hrun_C : (trC.map Prod.snd).foldl (fun st i => X86.step i st) s3 = fc :=
      run_foldl_eq hrunC
    have hobs_split : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s3 ((trC ++ postTail).map Prod.snd) := by
      have hs3_fold : List.foldl (fun st i => X86.step i st) e.cpu (trPre.map Prod.snd) = s3 := by
        rw [htrPre_eq]; simp [hs1_def, hs2_def, hs3_def]
      dsimp only [trace]; rw [List.append_assoc, List.map_append, observe_append, hs3_fold]
    have hobsPre' : observe e.cpu (trPre.map Prod.snd) = [(e.cpu, i0), (s1, i7), (s2, i10 disp)] := by
      rw [htrPre_eq]; exact hobsPre
    rw [hobs_split, hobsPre', List.map_append, observe_append, hrun_C, hobs_post, ← List.append_assoc]
  have hret_filt := ret_accesses_filtered e s7 i48 rfl
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide)
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide) hs7_rsp
  have hreads_C := reads_C_nil e m a hbound s3 trC hs3_rsp hobsC
  have hwrites_C := writes_C_nil e s3 trC hobsC
  have hreads_exact : (project e f trace).reads =
      (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, hreads_C, reads_Pre_eq]
    have hT : Lantern.Proofs.X86_64.Contract.dataBytes e false [(fc, i15), (s4, i17), (s5, i23), (s6, i43), (s7, i48)] = [] := by
      change Lantern.Proofs.X86_64.Contract.dataBytes e false
        (([(fc, i15)] ++ [(s4, i17)] ++ [(s5, i23)] ++ [(s6, i43)]) ++ [(s7, i48)]) = []
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
      have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
      have h17 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s4, i17)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i17 s4 = [] := rfl
        simp [accessList, hnil] at hx)
      have h23 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s5, i23)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i23 s5 = [] := rfl
        simp [accessList, hnil] at hx)
      have h43 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s6, i43)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i43 s6 = [] := rfl
        simp [accessList, hnil] at hx)
      have h48 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s7, i48)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hret_filt.1
      rw [h15, h17, h23, h43, h48]; rfl
    rw [hT, List.append_nil, List.append_nil]
  have hwrites_nil : (project e f trace).writes = [] := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = []
    rw [hobs_full, dataBytes_append, dataBytes_append, writes_Pre_nil e m a hbound disp s1 s2 hs2_rsp, hwrites_C]
    have hT : Lantern.Proofs.X86_64.Contract.dataBytes e true [(fc, i15), (s4, i17), (s5, i23), (s6, i43), (s7, i48)] = [] := by
      change Lantern.Proofs.X86_64.Contract.dataBytes e true
        (([(fc, i15)] ++ [(s4, i17)] ++ [(s5, i23)] ++ [(s6, i43)]) ++ [(s7, i48)]) = []
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
      have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
      have h17 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s4, i17)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i17 s4 = [] := rfl
        simp [accessList, hnil] at hx)
      have h23 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s5, i23)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i23 s5 = [] := rfl
        simp [accessList, hnil] at hx)
      have h43 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s6, i43)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i43 s6 = [] := rfl
        simp [accessList, hnil] at hx)
      have h48 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s7, i48)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hret_filt.2
      rw [h15, h17, h23, h43, h48]; rfl
    rw [hT]; rfl
  have hcalls_exact : (project e f trace).calls = ["lantern_compressed_len"] := by
    change Lantern.Proofs.X86_64.Contract.calls e (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, calls_append, calls_append]
    have hcalls_C : Lantern.Proofs.X86_64.Contract.calls e (observe s3 (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => (hobsC x hx).2.1)
    have hcalls_T : Lantern.Proofs.X86_64.Contract.calls e [(fc, i15), (s4, i17), (s5, i23), (s6, i43), (s7, i48)] = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
    rw [hcalls_C, hcalls_T, List.append_nil, List.append_nil]
    exact calls_Pre_eq e disp calleeBase s1 s2 hrip_cb hcname
  have hstack : (project e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hstk_def : (project e f trace).stack = stackUse e (observe e.cpu (trace.map Prod.snd)) := rfl
    rw [hstk_def]; dsimp only [spec, Spec.stackBound]; rw [hobs_full]
    refine stackUse_le_16_of_eq e _ fun x hx => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hxC) | (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl hs1_rsp
    · exact Or.inl hs2_rsp
    · exact Or.inr ((hobsC x hxC).1.trans hs3_rsp)
    · exact Or.inl hfc_rsp
    · exact Or.inl hs4_rsp
    · exact Or.inl hs5_rsp
    · exact Or.inl hs6_rsp
    · exact Or.inl hs7_rsp
  have hnot_bov : ¬ (2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)) := by omega
  have hsteps_exact : (project e f trace).steps =
      3 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 7 else 8) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 3
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 5
         else 9) := by
    have hlen_def : (project e f trace).steps = trace.length := rfl
    rw [hlen_def]; dsimp only [trace, postTail]; rw [htrPre_eq, htrTail_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenC, hnot_bov, hf_ge, ↓reduceIte]
  have hsteps : (project e f trace).steps ≤ stepBound m a := by
    rw [hsteps_exact]; dsimp only [stepBound]; simp only [hnot_bov, hf_ge, ↓reduceIte]; split <;> omega
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
    intro p _ hnstk; rw [hf_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hfc_mem_nonstack p hnstk
  have hres_out : SameBytes m f.mem.read a.out 8 := by
    intro j hj
    have haddr_eq : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := by
      simpa [addr] using (addr_add_nat a.out j (by unfold Fits at hfit_out; omega)).symm
    have hnstk : ¬stack e (addr (a.out + j)) := by
      intro hst
      have hw : Within a.out 8 (addr (a.out + j)) := by rw [haddr_eq]; exact within_of_add hfit_out hj
      exact (hadm.stackApart _ hst).2.2 hw
    have hread : f.mem.read (addr (a.out + j)) = m (addr (a.out + j)) := by
      rw [hf_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem]; exact hfc_mem_nonstack _ hnstk
    simp [hread]
  have hstatus : f.regs.get .rax = 4#64 := by rw [hf_other .rax (by decide), hs7_rax]
  have hres : spec.result m a (project e f trace).status (project e f trace).after := by
    rw [project_status, project_after]
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_overflow hf_ge]
    exact ⟨by rw [hstatus]; rfl, hres_out⟩
  have hret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs7_rsp]
      exact (congrArg (fc.mem.readSize .q) hfc_rsp.symm).trans hret_fc_eq
    · rw [hf_rsp, hs7_rsp]; rfl
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_other g hgrsp, hs7_other g hgrax, hs6_regs, hs5_other g hgrax, hs4_regs, hfc_saved_eq g hg]
    · rw [hf_df, hs7_df, hs6_df, hs5_df, hs4_df, hfc_df_eq]
  have hguar := mk_guarantees stepBound (stack e) m a (project e f trace) hres
    (fun p hp => by rw [hwrites_nil] at hp; cases hp)
    (fun p hp => by rw [hreads_exact] at hp; exact reads_pre_in_readable e m a hfit_cfg hrdi0 p hp)
    hunch
    (fun c hc => by rw [hcalls_exact] at hc; simp only [List.mem_singleton] at hc; subst hc; decide)
    hstack hsteps rfl
  refine ⟨f, trace, hrun_full, hcl_full, hguar, hret, hreads_exact, ?_, hcalls_exact, hsteps_exact⟩
  rw [hwrites_nil]; simp [show ¬(framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) by omega]

private theorem stack_of_rsp_add_lt8 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (_hrsp_fits : 16 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]
  bv_omega

private theorem eval_fn_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hpre : PreExec e m a) (hf_lt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨calleeBase, s1, s2, s3, fc, trC, hrsp0_fits, _hfit_stk8, _hs1_mem, _hs2_mem, _hs3_mem_eq,
    _hfc_mem, htext, hfit_cfg, hfit_out, hrdi0, hcname, hfetch', hf0, hs1_def, hs1_live, hs1_rsp, hf7,
    hs2_def, hs2_live, hs2_rsp, hf10, hrip_cb, hs3_def, hs3_live, hs3_rsp, hrunC, hclC, hlenC,
    hfc_live, hfc_rip, hfc_rsp, hfc_rdi, hfc_df_eq, hfc_saved_eq, hfc_cf, hfc_rax, hobsC,
    hrunC_lifted, hfc_mem_nonstack, hfc_loadCaller, hret_fc_eq, _hcan_ret_fc, hobsPre, hf15⟩
  obtain ⟨disp, hdisp_eq⟩ : ∃ d : Val, d = calleeBase - (e.base + 15#64) := ⟨_, rfl⟩
  obtain ⟨trPre, htrPre_eq⟩ : ∃ tp : List (Val × Instr), tp = [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i10 disp)] := ⟨_, rfl⟩
  rw [← hdisp_eq] at hfetch' hf10 hrip_cb hs3_def hfc_loadCaller hobsPre
  have hb_lt : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by
    unfold framedNat framingOverhead at hf_lt; omega
  have hcf_f1 : fc.flags.cf = false := by rw [hfc_cf]; exact decide_eq_false (by omega)
  have hfc_rax_val := hfc_rax hb_lt
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i15 fc := ⟨_, rfl⟩
  have hstep15 := step_jcc_b_fall fc 0x1a#64 2 hfc_live hcf_f1
  rw [← hs4_def] at hstep15
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_regs⟩ := hstep15
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 17 := by
    rw [hs4_rip', hfc_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hfc_rsp]
  have hs4_rdi : s4.regs.get .rdi = addr a.out := by rw [hs4_regs, hfc_rdi]
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
    rw [hs4_regs, hfc_rax_val]
  have hs4_load : bytesLoaded (linkedBytes disp) e.base s4.mem := hs4_mem ▸ hfc_loadCaller
  have hf17 : e.fetch s4 = some i17 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s4 17 i17
      hs4_load hs4_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
  have hstep17 := step_i17 s4 hs4_live
  rw [← hs5_def] at hstep17
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_cf', hs5_rax', hs5_other⟩ := hstep17
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 23 := by
    rw [hs5_rip', hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_other .rsp (by decide), hs4_rsp]
  have hs5_rdi : s5.regs.get .rdi = addr a.out := by
    rw [hs5_other .rdi (by decide), hs4_rdi]
  have hs4_rax_nat : (s4.regs.get .rax).toNat = boundNat (maxPayloadSizeAt m a.config) := by
    rw [hs4_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
  have hs5_cf : s5.flags.cf = false := by
    rw [hs5_cf', hs4_rax_nat]
    exact decide_eq_false (by unfold framedNat framingOverhead at hf_lt; omega)
  have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs5_rax', hs4_rax]
    apply BitVec.eq_of_toNat_eq
    have hlt_f : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := hf_lt
    unfold framedNat framingOverhead at hlt_f ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt,
      show (0x400#64 : Val).toNat = 1024 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_f]
  have hs5_load : bytesLoaded (linkedBytes disp) e.base s5.mem := hs5_mem ▸ hs4_load
  have hf23 : e.fetch s5 = some i23 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s5 23 i23
      hs5_load hs5_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
  have hstep23 := step_jcc_b_fall s5 0x12#64 2 hs5_live hs5_cf
  rw [← hs6_def] at hstep23
  obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df, hs6_regs⟩ := hstep23
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 25 := by
    rw [hs6_rip', hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
  have hs6_rdi : s6.regs.get .rdi = addr a.out := by rw [hs6_regs, hs5_rdi]
  have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs6_regs, hs5_rax]
  have hs6_load : bytesLoaded (linkedBytes disp) e.base s6.mem := hs6_mem ▸ hs5_load
  have hf25 : e.fetch s6 = some i25 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s6 25 i25
      hs6_load hs6_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step i25 s6 := ⟨_, rfl⟩
  have hstep25 := step_i25 s6 hs6_live
  rw [← hs7_def] at hstep25
  obtain ⟨hs7_live, hs7_mem, hs7_rip', hs7_df, hs7_rcx, hs7_other⟩ := hstep25
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 30 := by
    rw [hs7_rip', hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_other .rsp (by decide), hs6_rsp]
  have hs7_rdi : s7.regs.get .rdi = addr a.out := by rw [hs7_other .rdi (by decide), hs6_rdi]
  have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs7_other .rax (by decide), hs6_rax]
  have hs7_load : bytesLoaded (linkedBytes disp) e.base s7.mem := hs7_mem ▸ hs6_load
  have hf30 : e.fetch s7 = some i30 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s7 30 i30
      hs7_load hs7_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step i30 s7 := ⟨_, rfl⟩
  have hstep30 := step_i30 s7 hs7_live
  rw [← hs8_def] at hstep30
  obtain ⟨hs8_live, hs8_mem, hs8_rip', hs8_df, hs8_cf, hs8_regs⟩ := hstep30
  have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 33 := by
    rw [hs8_rip', hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs, hs7_rsp]
  have hs8_rdi : s8.regs.get .rdi = addr a.out := by rw [hs8_regs, hs7_rdi]
  have hs8_rax : s8.regs.get .rax = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs8_regs, hs7_rax]
  have hs8_rcx : s8.regs.get .rcx = 0x100000#64 := by rw [hs8_regs, hs7_rcx]
  have hs8_cc : Cc.eval .b s8.flags = decide (framedNat (maxPayloadSizeAt m a.config) < 1048576) := by
    change Cc.eval .b s8.flags = _
    have hcc : Cc.eval .b s8.flags = s8.flags.cf := rfl
    rw [hcc, hs8_cf, hs7_rax, hs7_rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt]
    rfl
  have hs8_load : bytesLoaded (linkedBytes disp) e.base s8.mem := hs8_mem ▸ hs7_load
  have hf33 : e.fetch s8 = some i33 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s8 33 i33
      hs8_load hs8_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = X86.step i33 s8 := ⟨_, rfl⟩
  have hstep33 := step_i33 s8 hs8_live
  rw [← hs9_def] at hstep33
  obtain ⟨hs9_live, hs9_mem, hs9_rip', hs9_df, hs9_rax', hs9_other⟩ := hstep33
  have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 37 := by
    rw [hs9_rip', hs8_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_other .rsp (by decide), hs8_rsp]
  have hs9_rdi : s9.regs.get .rdi = addr a.out := by rw [hs9_other .rdi (by decide), hs8_rdi]
  have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
    rw [hs9_rax', hs8_cc, hs8_rcx, hs8_rax]
    unfold sizeNat minMessageSize
    by_cases hlt : framedNat (maxPayloadSizeAt m a.config) < 1048576
    · have hmax : max (framedNat (maxPayloadSizeAt m a.config)) 1048576 = 1048576 :=
        Nat.max_eq_right (Nat.le_of_lt hlt)
      have hcond : decide (framedNat (maxPayloadSizeAt m a.config) < 1048576) = true :=
        decide_eq_true hlt
      simp only [hcond, ↓reduceIte, hmax]
    · have hmax : max (framedNat (maxPayloadSizeAt m a.config)) 1048576 =
          framedNat (maxPayloadSizeAt m a.config) :=
        Nat.max_eq_left (Nat.le_of_not_gt hlt)
      have hcond : decide (framedNat (maxPayloadSizeAt m a.config) < 1048576) = false :=
        decide_eq_false hlt
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hmax]
  have hs9_load : bytesLoaded (linkedBytes disp) e.base s9.mem := hs9_mem ▸ hs8_load
  have hf37 : e.fetch s9 = some i37 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s9 37 i37
      hs9_load hs9_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step i37 s9 := ⟨_, rfl⟩
  have hstep37 := step_i37 s9 hs9_live
  rw [← hs10_def] at hstep37
  obtain ⟨hs10_live, hs10_mem, hs10_rip', hs10_df, hs10_regs⟩ := hstep37
  have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 40 := by
    rw [hs10_rip', hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs10_regs, hs9_rsp]
  have hs10_mem_eq : s10.mem = fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config))) 8 := by
    rw [hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs9_rdi, hs9_rax]
  have hdisj_out_caller : ∀ k < 49, ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hcode : code e (e.base + BitVec.ofNat 64 k) := by
      unfold code; rw [htext, bytes0_size]; bv_omega
    exact hadm.dataApart _ hw hcode
  have hs10_load : bytesLoaded (linkedBytes disp) e.base s10.mem := by
    refine ⟨hs9_load.1, fun k => ⟨(hs9_load.2 k).1, ?_⟩⟩
    rw [hs10_mem_eq]
    rw [writeN_read_outside_within _ _ 8 a.out hfit_out _
      (hdisj_out_caller k.val (by simpa [linkedBytes_size] using k.isLt))]
    have h9 : s9.mem.read (e.base + BitVec.ofNat 64 k.val) = fc.mem.read (e.base + BitVec.ofNat 64 k.val) := by
      rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem]
    rw [← h9]; exact (hs9_load.2 k).2
  have hf40 : e.fetch s10 = some i40 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s10 40 i40
      hs10_load hs10_rip rfl (by rw [linkedBytes_size]; simp)]
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = X86.step i40 s10 := ⟨_, rfl⟩
  have hstep40 := step_i40 s10 hs10_live
  rw [← hs11_def] at hstep40
  obtain ⟨hs11_live, hs11_mem, hs11_rip', hs11_df, hs11_rax, hs11_other⟩ := hstep40
  have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 42 := by
    rw [hs11_rip', hs10_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11_other .rsp (by decide), hs10_rsp]
  have hs11_load : bytesLoaded (linkedBytes disp) e.base s11.mem := hs11_mem ▸ hs10_load
  have hf42 : e.fetch s11 = some i42 := by
    rw [hfetch']; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s11 42 i42
      hs11_load hs11_rip rfl (by rw [linkedBytes_size]; simp)]
  have hret_s11_eq : s11.mem.readSize .q (s11.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hfit_rsp : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
    have hagree : (fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config))) 8).readSize .q
        (e.cpu.regs.get .rsp) = fc.mem.readSize .q (e.cpu.regs.get .rsp) := by
      refine readSize_q_eq_of_mem_agree _ fc.mem (e.cpu.regs.get .rsp) hfit_rsp ?_
      intro j hj
      have hout : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun hw => (hadm.stackApart _ (stack_of_rsp_add_lt8 e m a hbound hrsp0_fits j hj)).2.2 hw
      exact writeN_read_outside_within fc.mem _ 8 a.out hfit_out _ hout
    rw [hs11_mem, hs10_mem_eq, hs11_rsp, hagree]
    exact (congrArg (fc.mem.readSize .q) hfc_rsp.symm).trans hret_fc_eq
  have hcan_ret11 : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
    rw [hret_s11_eq]; exact hadm.returnCanonical
  obtain ⟨f, hf_def⟩ : ∃ f, f = X86.step i42 s11 := ⟨_, rfl⟩
  obtain ⟨_hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_other⟩ := step_ret s11 i42 rfl hs11_live hcan_ret11
  rw [← hf_def] at hf_mem hf_rip hf_df hf_rsp hf_other
  let trTail : List (Val × Instr) :=
    [(fc.rip, i15), (s4.rip, i17), (s5.rip, i23), (s6.rip, i25), (s7.rip, i30),
     (s8.rip, i33), (s9.rip, i37), (s10.rip, i40), (s11.rip, i42)]
  let trace : List (Val × Instr) := trPre ++ trC ++ trTail
  have hrun_full : Run e.fetch e.cpu trace f := by
    dsimp only [trace, trTail]; rw [htrPre_eq, List.append_assoc]
    refine .step hadm.live hf0 (hs1_def ▸ .step hs1_live hf7 (hs2_def ▸ .step hs2_live hf10 (hs3_def ▸ ?_)))
    exact hrunC_lifted.append (.step hfc_live hf15 (hs4_def ▸ .step hs4_live hf17 (hs5_def ▸
      .step hs5_live hf23 (hs6_def ▸ .step hs6_live hf25 (hs7_def ▸ .step hs7_live hf30 (hs8_def ▸
      .step hs8_live hf33 (hs9_def ▸ .step hs9_live hf37 (hs10_def ▸ .step hs10_live hf40 (hs11_def ▸
      .step hs11_live hf42 (hf_def ▸ .nil f))))))))))
  have hcl_full : closes 0 trace = true := by
    have hcl_post : closes 0 trTail = true := by
      dsimp only [trTail]; simp [closes, isReturn, isCall]
    dsimp only [trace]; rw [List.append_assoc, htrPre_eq]
    change closes 0 ((e.cpu.rip, i0) :: ((s1.rip, i7) :: ((s2.rip, i10 disp) :: (trC ++ trTail)))) = true
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) hclC hcl_post
  have hobs_post : observe fc (trTail.map Prod.snd) =
      [(fc, i15), (s4, i17), (s5, i23), (s6, i25), (s7, i30), (s8, i33), (s9, i37), (s10, i40), (s11, i42)] := by
    dsimp only [trTail]
    simp [observe, hs4_def, hs5_def, hs6_def, hs7_def, hs8_def, hs9_def, hs10_def, hs11_def]
  have hobs_full : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i7), (s2, i10 disp)] ++
        observe s3 (trC.map Prod.snd) ++
        [(fc, i15), (s4, i17), (s5, i23), (s6, i25), (s7, i30), (s8, i33), (s9, i37), (s10, i40), (s11, i42)] := by
    have hrun_C : (trC.map Prod.snd).foldl (fun st i => X86.step i st) s3 = fc :=
      run_foldl_eq hrunC
    have hobs_split : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s3 ((trC ++ trTail).map Prod.snd) := by
      have hs3_fold : List.foldl (fun st i => X86.step i st) e.cpu (trPre.map Prod.snd) = s3 := by
        rw [htrPre_eq]; simp [hs1_def, hs2_def, hs3_def]
      dsimp only [trace]; rw [List.append_assoc, List.map_append, observe_append, hs3_fold]
    have hobsPre' : observe e.cpu (trPre.map Prod.snd) = [(e.cpu, i0), (s1, i7), (s2, i10 disp)] := by
      rw [htrPre_eq]; exact hobsPre
    rw [hobs_split, hobsPre', List.map_append, observe_append, hrun_C, hobs_post, ← List.append_assoc]
  have hret_filt := ret_accesses_filtered e s11 i42 rfl
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide)
    (by rw [hbound, show spec.stackBound .x86_64 m a = 16 from rfl]; decide) hs11_rsp
  have hreads_C := reads_C_nil e m a hbound s3 trC hs3_rsp hobsC
  have hwrites_C := writes_C_nil e s3 trC hobsC
  have hreads_exact : (project e f trace).reads =
      (((accessOf i0 e.cpu).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, hreads_C, reads_Pre_eq]
    have hT : Lantern.Proofs.X86_64.Contract.dataBytes e false
        [(fc, i15), (s4, i17), (s5, i23), (s6, i25), (s7, i30), (s8, i33), (s9, i37), (s10, i40), (s11, i42)] = [] := by
      change Lantern.Proofs.X86_64.Contract.dataBytes e false
        (([(fc, i15)] ++ [(s4, i17)] ++ [(s5, i23)] ++ [(s6, i25)] ++ [(s7, i30)] ++ [(s8, i33)] ++ [(s9, i37)] ++ [(s10, i40)]) ++ [(s11, i42)]) = []
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
      have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
      have h17 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s4, i17)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i17 s4 = [] := rfl
        simp [accessList, hnil] at hx)
      have h23 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s5, i23)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i23 s5 = [] := rfl
        simp [accessList, hnil] at hx)
      have h25 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s6, i25)] = [] :=
        dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
          have hnil : accessOf i25 s6 = [] := rfl
          simp [accessList, hnil] at hx)
      have h30 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s7, i30)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i30 s7 = [] := rfl
        simp [accessList, hnil] at hx)
      have h33 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s8, i33)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i33 s8 = [] := rfl
        simp [accessList, hnil] at hx)
      have h37 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s9, i37)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hacc : accessOf i37 s9 = [⟨true, s9.regs.get .rdi, 8⟩] := by
          simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
        rw [hacc]; simp
      have h40 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s10, i40)] = [] :=
      dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        have hnil : accessOf i40 s10 = [] := rfl
        simp [accessList, hnil] at hx)
      have h42 : Lantern.Proofs.X86_64.Contract.dataBytes e false [(s11, i42)] = [] := by
        unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hret_filt.1
      rw [h15, h17, h23, h25, h30, h33, h37, h40, h42]; rfl
    rw [hT, List.append_nil, List.append_nil]
  have hwrites_exact : (project e f trace).writes =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change Lantern.Proofs.X86_64.Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, writes_Pre_nil e m a hbound disp s1 s2 hs2_rsp, hwrites_C,
      List.nil_append, List.nil_append]
    change Lantern.Proofs.X86_64.Contract.dataBytes e true
      (([(fc, i15)] ++ [(s4, i17)] ++ [(s5, i23)] ++ [(s6, i25)] ++ [(s7, i30)] ++ [(s8, i33)]) ++ ([(s9, i37)] ++ [(s10, i40)] ++ [(s11, i42)])) = _
    rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
    have h15 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(fc, i15)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i15 fc = [] := rfl
        simp [accessList, hnil] at hx)
    have h17 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s4, i17)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i17 s4 = [] := rfl
        simp [accessList, hnil] at hx)
    have h23 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s5, i23)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i23 s5 = [] := rfl
        simp [accessList, hnil] at hx)
    have h25 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s6, i25)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i25 s6 = [] := rfl
        simp [accessList, hnil] at hx)
    have h30 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s7, i30)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i30 s7 = [] := rfl
        simp [accessList, hnil] at hx)
    have h33 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s8, i33)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i33 s8 = [] := rfl
        simp [accessList, hnil] at hx)
    have h40 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s10, i40)] = [] :=
      dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        have hnil : accessOf i40 s10 = [] := rfl
        simp [accessList, hnil] at hx)
    have h42 : Lantern.Proofs.X86_64.Contract.dataBytes e true [(s11, i42)] = [] := by
      unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_filt.2
    rw [h15, h17, h23, h25, h30, h33, h40, h42, List.nil_append, List.nil_append, List.nil_append,
        List.nil_append, List.nil_append, List.nil_append, List.append_nil, List.append_nil]
    unfold Lantern.Proofs.X86_64.Contract.dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hacc : accessOf i37 s9 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs9_rdi]
    rw [hacc]; simp
  have hcalls_exact : (project e f trace).calls = ["lantern_compressed_len"] := by
    change Lantern.Proofs.X86_64.Contract.calls e (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_full, calls_append, calls_append]
    have hcalls_C : Lantern.Proofs.X86_64.Contract.calls e (observe s3 (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => (hobsC x hx).2.1)
    have hcalls_T : Lantern.Proofs.X86_64.Contract.calls e
        [(fc, i15), (s4, i17), (s5, i23), (s6, i25), (s7, i30), (s8, i33), (s9, i37), (s10, i40), (s11, i42)] = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rw [hcalls_C, hcalls_T, List.append_nil, List.append_nil]
    exact calls_Pre_eq e disp calleeBase s1 s2 hrip_cb hcname
  have hstack : (project e f trace).stack ≤ spec.stackBound .x86_64 m a := by
    have hstk_def : (project e f trace).stack = stackUse e (observe e.cpu (trace.map Prod.snd)) := rfl
    rw [hstk_def]; dsimp only [spec, Spec.stackBound]; rw [hobs_full]
    refine stackUse_le_16_of_eq e _ fun x hx => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hxC) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl hs1_rsp
    · exact Or.inl hs2_rsp
    · exact Or.inr ((hobsC x hxC).1.trans hs3_rsp)
    · exact Or.inl hfc_rsp
    · exact Or.inl hs4_rsp
    · exact Or.inl hs5_rsp
    · exact Or.inl hs6_rsp
    · exact Or.inl hs7_rsp
    · exact Or.inl hs8_rsp
    · exact Or.inl hs9_rsp
    · exact Or.inl hs10_rsp
    · exact Or.inl hs11_rsp
  have hnot_bov : ¬ (2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)) := by omega
  have hnot_fov : ¬ (2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) := by omega
  have hsteps_exact : (project e f trace).steps =
      3 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 7 else 8) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 3
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 5
         else 9) := by
    have hlen_def : (project e f trace).steps = trace.length := rfl
    rw [hlen_def]; dsimp only [trace, trTail]; rw [htrPre_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenC, hnot_bov, hnot_fov, ↓reduceIte]
  have hsteps : (project e f trace).steps ≤ stepBound m a := by
    rw [hsteps_exact]; dsimp only [stepBound]; simp only [hnot_bov, hnot_fov, ↓reduceIte]; split <;> omega
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
    intro p hnw hnstk
    rw [hf_mem, hs11_mem, hs10_mem_eq]
    have hnw' : ¬Within a.out 8 p := hnw
    rw [writeN_read_outside_within _ _ 8 a.out hfit_out p hnw']
    exact hfc_mem_nonstack p hnstk
  have hsize_lt : sizeNat (maxPayloadSizeAt m a.config) < 2 ^ 64 :=
    Nat.max_lt.mpr ⟨hf_lt, by decide⟩
  have hholds : HoldsU64 f.mem.read a.out (sizeNat (maxPayloadSizeAt m a.config)) := by
    rw [hf_mem, hs11_mem, hs10_mem_eq]
    have hr := readLE_writeN fc.mem a.out 8 (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config))) hfit_out (by decide)
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsize_lt, Nat.mod_eq_of_lt hsize_lt] at hr
    exact ⟨hsize_lt, hr⟩
  have hstatus : f.regs.get .rax = 0#64 := by rw [hf_other .rax (by decide), hs11_rax]
  have hres : spec.result m a (project e f trace).status (project e f trace).after := by
    rw [project_status, project_after]
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_no_overflow hf_lt]
    exact ⟨by rw [hstatus]; rfl, hholds⟩
  have hret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hret_s11_eq]
    · rw [hf_rsp, hs11_rsp]; rfl
    · intro g hg
      have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
      have hgrcx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_other g hgrsp, hs11_other g hgrax, hs10_regs, hs9_other g hgrax, hs8_regs,
          hs7_other g hgrcx, hs6_regs, hs5_other g hgrax, hs4_regs, hfc_saved_eq g hg]
    · rw [hf_df, hs11_df, hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hfc_df_eq]
  have hguar := mk_guarantees stepBound (stack e) m a (project e f trace) hres
    (fun p hp => by rw [hwrites_exact] at hp; exact writes_out_in_writable e m a hfit_out p hp)
    (fun p hp => by rw [hreads_exact] at hp; exact reads_pre_in_readable e m a hfit_cfg hrdi0 p hp)
    hunch
    (fun c hc => by rw [hcalls_exact] at hc; simp only [List.mem_singleton] at hc; subst hc; decide)
    hstack hsteps rfl
  refine ⟨f, trace, hrun_full, hcl_full, hguar, hret, hreads_exact, ?_, hcalls_exact, hsteps_exact⟩
  rw [hwrites_exact]; simp [hf_lt]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    eval_fn_goal e m a := by
  obtain ⟨hpre⟩ := eval_pre e m a hent hfix hadm hbound
  by_cases hov1 : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)
  · exact eval_fn_overflow1 e m a hadm hbound hpre hov1
  · by_cases hov2 : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)
    · exact eval_fn_overflow2 e m a hadm hbound hpre (by omega) hov2
    · exact eval_fn_ok e m a hadm hbound hpre (by omega)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (hagree : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  apply readLE_eq_of_pointwise
  intro j hj
  simp [hagree j hj]

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', tr1, hrun1, hcl1, _hguar1, _hret1, hr1_eq, hw1_eq, hc1_eq, hs1_eq⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', tr2, hrun2, hcl2, _hguar2, _hret2, hr2_eq, hw2_eq, hc2_eq, hs2_eq⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rcases hpub with ⟨hbase, htext, _hentry, hbound, _hrip, hrsp, _hdf, hargs⟩
  have hrdi1 : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi :=
    hargs .rdi (by simp [sysvArgRegs])
  have hfit_cfg1 : Fits a.config configSize := hent1.2.2.1
  have hmem_n : maxPayloadSizeAt m₁ a.config = maxPayloadSizeAt m₂ a.config := by
    unfold maxPayloadSizeAt
    apply u64At_eq_of_agree
    intro j hj
    unfold Fits configSize at hfit_cfg1
    have hlt : a.config + maxPayloadSizeOffset + j < 2 ^ 64 := by
      unfold maxPayloadSizeOffset; omega
    have hread : spec.readable m₁ a (addr (a.config + maxPayloadSizeOffset + j)) := by
      dsimp only [spec, MaxMessageSize.spec]
      unfold MaxMessageSize.readable Within configSize maxPayloadSizeOffset
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold maxPayloadSizeOffset at hlt; exact hlt)]
      omega
    exact hnonsec (addr (a.config + maxPayloadSizeOffset + j)) hread (fun h => by cases h)
  have hd1 : ∀ (q1 q2 : Prop) [Decidable q1] [Decidable q2], (q1 ↔ q2) → decide q1 = decide q2 := by
    intro q1 q2 _ _ hq
    by_cases h1 : q1
    · simp [h1, hq.mp h1]
    · simp [h1, mt hq.mpr h1]
  have hfilt_fn :
      (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hrsp, hbound]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hbase, htext]
    rw [hd1 _ _ hst, hd1 _ _ hcd]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hr1_eq, hr2_eq]
    have hacc_eq : accessOf i0 e₁.cpu = accessOf i0 e₂.cpu := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi1]
    rw [hacc_eq, hfilt_fn]
  · rw [hw1_eq, hw2_eq, hmem_n]
    split
    · rw [hfilt_fn]
    · rfl
  · rw [hc1_eq, hc2_eq]
  · rw [hs1_eq, hs2_eq, hmem_n]

private theorem nv_load_caller :
    let base : Val := 0x1000#64
    let calleeBase : Val := 0x1100#64
    let disp : Val := calleeBase - (base + 15#64)
    let rsp : Val := 0x10008#64
    let mem : Mem :=
      { bytes :=
          ((List.finRange 49).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (linkedBytes disp)[i.val]!.toNat)) ++
          ((List.finRange 23).map fun i =>
            (calleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 cBytes[i.val]!.toNat)) ++
          ((List.finRange 8).map fun i =>
            (rsp + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ((0x20000#64 : Val).toNat / 256 ^ i.val))) }
    bytesLoaded (linkedBytes disp) base mem := by
  refine ⟨by decide, ?_⟩
  decide

private theorem nv_load_callee :
    let base : Val := 0x1000#64
    let calleeBase : Val := 0x1100#64
    let disp : Val := calleeBase - (base + 15#64)
    let rsp : Val := 0x10008#64
    let mem : Mem :=
      { bytes :=
          ((List.finRange 49).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (linkedBytes disp)[i.val]!.toNat)) ++
          ((List.finRange 23).map fun i =>
            (calleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 cBytes[i.val]!.toNat)) ++
          ((List.finRange 8).map fun i =>
            (rsp + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ((0x20000#64 : Val).toNat / 256 ^ i.val))) }
    bytesLoaded cBytes calleeBase mem := by
  refine ⟨by decide, ?_⟩
  decide

private theorem nv_ret_canon :
    let base : Val := 0x1000#64
    let calleeBase : Val := 0x1100#64
    let disp : Val := calleeBase - (base + 15#64)
    let rsp : Val := 0x10008#64
    let mem : Mem :=
      { bytes :=
          ((List.finRange 49).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (linkedBytes disp)[i.val]!.toNat)) ++
          ((List.finRange 23).map fun i =>
            (calleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 cBytes[i.val]!.toNat)) ++
          ((List.finRange 8).map fun i =>
            (rsp + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ((0x20000#64 : Val).toNat / 256 ^ i.val))) }
    canonical (mem.readSize .q rsp) = true := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x2000, 0x3000⟩
  let base : Val := 0x1000#64
  let calleeBase : Val := 0x1100#64
  let disp : Val := calleeBase - (base + 15#64)
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes :=
        ((List.finRange 49).map fun i =>
          (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (linkedBytes disp)[i.val]!.toNat)) ++
        ((List.finRange 23).map fun i =>
          (calleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 cBytes[i.val]!.toNat)) ++
        ((List.finRange 8).map fun i =>
          (rsp + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ((0x20000#64 : Val).toNat / 256 ^ i.val))) }
  let cpu : Cpu :=
    { regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p =>
        (p - base).toNat < 49 ∨ (p - calleeBase).toNat < 23 ∨
        (p - (rsp + 8 - BitVec.ofNat 64 16)).toNat < 16 ∨
        Within a.config configSize p ∨ Within a.out 8 p
      writable := fun p =>
        (p - (rsp + 8 - BitVec.ofNat 64 16)).toNat < 16 ∨ Within a.out 8 p
      executable := fun p =>
        (p - base).toNat < 49 ∨ (p - calleeBase).toNat < 23 }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := combinedFetch disp base calleeBase
      loaded := fun m0 => bytesLoaded (linkedBytes disp) base m0 ∧ bytesLoaded cBytes calleeBase m0
      valid := True
      calleeName := fun p => if p = calleeBase then "lantern_compressed_len" else ""
      cpu := cpu
      authority := auth
      bound := 16
      entryOffset := 0 }
  have hent : spec.entry mem.read a :=
    ⟨by decide, by decide, by unfold Fits configSize; dsimp [a]; decide,
     by unfold Fits; dsimp [a]; decide, Or.inl (by dsimp [a, configSize]; decide)⟩
  refine ⟨e, mem.read, a, hent, ?_, ?_, rfl⟩
  · refine ⟨rfl, rfl, rfl, calleeBase, by decide, by decide, by decide, rfl, ?_, ?_, rfl, rfl⟩
    · intro q hq
      exact ⟨Or.inr (Or.inl hq), Or.inr hq, fun hw => by
        change (q - 0x1100#64).toNat < 23 at hq
        rcases hw with hw | hw
        · change (q - (0x10008#64 + 8 - BitVec.ofNat 64 16)).toNat < 16 at hw; bv_omega
        · change Within 0x3000 8 q at hw; unfold Within at hw; bv_omega⟩
    · intro q hcode hq
      unfold code at hcode
      have hcode' : (q - 0x1000#64).toNat < 49 := by simpa [e, base, bytes0_size] using hcode
      change (q - 0x1100#64).toNat < 23 at hq
      bv_omega
  · refine
      { valid := trivial
        loaded := ⟨nv_load_caller, nv_load_callee⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp only [argsList, MaxMessageSize.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | n + 2 =>
            exfalso
            have : (argsList a).length = 2 := rfl
            omega
        direction := rfl
        aligned := by decide
        stackFits := ⟨by decide, by decide⟩
        returnCanonical := nv_ret_canon
        stackApart := fun p hp => by
          have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 16)).toNat < 16 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack,
              Lantern.Proofs.X86_64.Contract.stackLow, e, cpu, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x1000#64).toNat < 49; bv_omega
          · intro hr
            change Within 0x2000 configSize p at hr
            unfold Within configSize at hr; bv_omega
          · intro hw
            change Within 0x3000 8 p at hw
            unfold Within at hw; bv_omega
        dataApart := fun p hp => by
          change Within 0x3000 8 p at hp
          unfold Within at hp
          change ¬(p - 0x1000#64).toNat < 49
          bv_omega
        codePerm := fun p hp => by
          unfold code at hp
          have hp' : (p - 0x1000#64).toNat < 49 := by
            simpa [e, base, bytes0_size] using hp
          exact ⟨Or.inl (by simpa [base] using hp'), Or.inl (by simpa [base] using hp')⟩
        stackPerm := fun p hp => by
          have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 16)).toNat < 16 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack,
              Lantern.Proofs.X86_64.Contract.stackLow, e, cpu, rsp] using hp
          exact ⟨Or.inr (Or.inr (Or.inl hp')), Or.inl hp'⟩
        readPerm := fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))
        writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr (Or.inr hp))), Or.inr hp⟩ }

end Lantern.X86_64.lantern_max_message_size
