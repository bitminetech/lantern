import LanternReference.U256Lo
import LanternReference.IsValidTerminalPowBlock
import LanternModels.X86_64.lantern_u256_loImage
import LanternModels.X86_64.lantern_is_valid_terminal_pow_blockImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_u256_lo.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_valid_terminal_pow_block` (`bellatrix`, `mainnet` and `minimal`),
composing `Lantern.X86_64.lantern_u256_lo.equal` across the two `call rel32` sites at
`+0x22` and `+0x44`.
-/
namespace Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_valid_terminal_pow_block
open Lantern.Reference
open Lantern.Reference.IsValidTerminalPowBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidTerminalPowBlock.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.IsValidTerminalPowBlock.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 75

/-! ## Decoded Caller Instructions (`bytes0`, 93 bytes) -/

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi false), 4⟩
private abbrev i8  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev i13 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rdx false), 5⟩
private abbrev i18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.reg .rcx false), 5⟩
private abbrev i23 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 64#64), 4⟩
private abbrev i27 : Instr := ⟨.lea .q .rsi { base := some .rdx, disp := 0x3b8#64 }, 7⟩
private abbrev i34 (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i39 : Instr := ⟨.bin .xor .d (.reg .rax false) (.imm 1#64), 3⟩
private abbrev i42 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 32#64 }) (.reg .rax false), 5⟩
private abbrev i47 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i52 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 64#64), 4⟩
private abbrev i56 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i61 : Instr := ⟨.bin .add .q (.reg .rsi false) (.imm 0x3b8#64), 7⟩
private abbrev i68 (disp2 : Val) : Instr := ⟨.call (.rel disp2), 5⟩
private abbrev i73 : Instr := ⟨.bin .and .q (.reg .rax false) (.mem { base := some .rsp, disp := 32#64 }), 5⟩
private abbrev i78 : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsp, disp := 24#64 }), 5⟩
private abbrev i83 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax false), 3⟩
private abbrev i86 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i88 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i92 : Instr := ⟨.ret, 1⟩

def instrAt (disp1 disp2 : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some i13
  | 18 => some i18
  | 23 => some i23
  | 27 => some i27
  | 34 => some (i34 disp1)
  | 39 => some i39
  | 42 => some i42
  | 47 => some i47
  | 52 => some i52
  | 56 => some i56
  | 61 => some i61
  | 68 => some (i68 disp2)
  | 73 => some i73
  | 78 => some i78
  | 83 => some i83
  | 86 => some i86
  | 88 => some i88
  | 92 => some i92
  | _  => none

def rel32Bytes (d : Val) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat d.toNat,
    UInt8.ofNat (d.toNat >>> 8),
    UInt8.ofNat (d.toNat >>> 16),
    UInt8.ofNat (d.toNat >>> 24)
  ]

def linkedBytes (disp1 disp2 : Val) : ByteArray :=
  bytes0.extract 0 35 ++ rel32Bytes disp1 ++
  bytes0.extract 39 69 ++ rel32Bytes disp2 ++
  bytes0.extract 73 93

abbrev cBytes := Lantern.Models.X86_64.lantern_u256_lo.bytes0
abbrev cInstrAt := Lantern.Proofs.X86_64.lantern_u256_lo.instrAt

def combinedFetch (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none => fetchAt cBytes cInstrAt calleeBase s

def HasImage (e : Contract.Env) (_v : Variant) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp1 := calleeBase - (e.base + 39#64)
    let disp2 := calleeBase - (e.base + 73#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName calleeBase = "lantern_u256_lo" ∧
    (∀ p, (p - calleeBase).toNat < cBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - calleeBase).toNat < cBytes.size)) ∧
    e.fetch = combinedFetch (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base calleeBase ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧
      bytesLoaded cBytes calleeBase mem)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 93 := by decide
private theorem cBytes_size : cBytes.size = 32 := by decide

private theorem linkedBytes_size (d1 d2 : Val) : (linkedBytes d1 d2).size = 93 := by
  have hsz4 (a b c d : UInt8) : ({ data := #[a, b, c, d] } : ByteArray).size = 4 := rfl
  unfold linkedBytes rel32Bytes
  simp only [ByteArray.size_append, ByteArray.size_extract, bytes0_size, hsz4]
  decide

/-! ## Fetch & Trace Composition Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {d1 d2 : Val} {n : Nat} {i : Instr} (h : instrAt d1 d2 n = some i) :
    n < (linkedBytes d1 d2).size := by
  rw [linkedBytes_size]
  by_cases hlt : n < 93
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem cInstrAt_lt {n : Nat} {i : Instr} (h : cInstrAt n = some i) : n < cBytes.size := by
  rw [cBytes_size]
  by_cases hlt : n < 32
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cInstrAt, Lantern.Proofs.X86_64.lantern_u256_lo.instrAt] at h

private theorem fetchAt_caller_agree
    (base cBase d1 d2 : Val) (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = some i) :
    combinedFetch (linkedBytes d1 d2) (instrAt d1 d2) base cBase s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_callee_agree
    (base cBase d1 d2 : Val)
    (hdisj : ∀ p, (p - base).toNat < bytes0.size → ¬((p - cBase).toNat < cBytes.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt cBytes cInstrAt cBase s = some i) :
    combinedFetch (linkedBytes d1 d2) (instrAt d1 d2) base cBase s = some i := by
  have hloc : (s.rip - cBase).toNat < cBytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt (s.rip - cBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact cInstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj s.rip hc hloc
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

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
    (hc : isCall ins = true) (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  have hret : isReturn ins = false := by cases h : ins.op <;> simp [isCall, isReturn, h] at hc ⊢
  simp only [closes, hret, Bool.false_eq_true, ↓reduceIte, hc]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

private theorem readN_eq_of_agree {mem₁ mem₂ : Mem} :
    ∀ (n : Nat) (p : Val),
      (∀ j < n, mem₁.read (p + BitVec.ofNat 64 j) = mem₂.read (p + BitVec.ofNat 64 j)) →
      mem₁.readN p n = mem₂.readN p n
  | 0, _, _ => rfl
  | n' + 1, p, h => by
    simp only [Mem.readN]
    have h0 : mem₁.read p = mem₂.read p := by simpa using h 0 (by omega)
    have htail : mem₁.readN (p + 1) n' = mem₂.readN (p + 1) n' :=
      readN_eq_of_agree n' (p + 1) (fun j hj => by
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        exact h (1 + j) (by omega))
    rw [h0, htail]

private theorem readSize_q_eq_of_agree {mem₁ mem₂ : Mem} {p : Val}
    (h : ∀ j < 8, mem₁.read (p + BitVec.ofNat 64 j) = mem₂.read (p + BitVec.ofNat 64 j)) :
    mem₁.readSize .q p = mem₂.readSize .q p :=
  readN_eq_of_agree 8 p h

/-! ## Caller Instruction Step Lemmas -/

private theorem step_sub_rsp_56 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp_56 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i88 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step i88 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rsp (s s' : Cpu) (disp : Val) (src : GPR) (len : Nat)
    (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s) :
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [hs', heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_load_rsp (s s' : Cpu) (dst : GPR) (disp : Val) (len : Nat)
    (hlive : s.ms = none)
    (hs' : s' = X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg]
  rw [hs', heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_add_reg_imm (s s' : Cpu) (dst : GPR) (imm : Val) (len : Nat)
    (hlive : s.ms = none) (hs' : s' = X86.step ⟨.bin .add .q (.reg dst false) (.imm imm), len⟩ s) :
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + imm ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst false) (.imm imm), len⟩ s =
      let a := s.getReg .q dst
      ((s.setFlags (Flags.add .q a imm s.flags)).setReg .q dst (Flags.addResult .q a imm)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [hs', heq]; dsimp only
  simp only [Flags.addResult, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_lea_rsi_rdx_952 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i27 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rdx + 0x3b8#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q .rsi { base := some .rdx, disp := 0x3b8#64 } (len := 7) hlive rfl
  rw [show i27 = ⟨.lea .q .rsi { base := some .rdx, disp := 0x3b8#64 }, 7⟩ from rfl, h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.offset, Value.writeView_q]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_call_rel (s s' : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) (hs' : s' = X86.step ⟨.call (.rel disp), 5⟩ s) :
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [hs', heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_xor_eax_1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.writeView .d (s.regs.get .rax)
      (Value.trunc .d (s.getReg .d .rax ^^^ Value.trunc .d 1#64)) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i39 s =
      ((s.undefBit.2.setFlags (Flags.logic .d
        (Value.trunc .d (s.getReg .d .rax ^^^ Value.trunc .d 1#64))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ Value.trunc .d 1#64))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, Cpu.setReg]; simp
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem xor_d_1_of_01 (s : Cpu) (hv : s.regs.get .rax = 0#64 ∨ s.regs.get .rax = 1#64) :
    Value.writeView .d (s.regs.get .rax)
      (Value.trunc .d (s.getReg .d .rax ^^^ Value.trunc .d 1#64)) =
    (if s.regs.get .rax = 1#64 then 0#64 else 1#64) := by
  simp only [Cpu.getReg, Value.trunc, Value.writeView]
  rcases hv with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private theorem step_and_rax_rsp32 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i73 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax &&& s.mem.readSize .q (s.regs.get .rsp + 32#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i73 s =
      ((s.undefBit.2.setFlags (Flags.logic .q
        (Value.trunc .q (s.getReg .q .rax &&& s.mem.readSize .q (s.regs.get .rsp + 32#64)))
        s.undefBit.1 s.flags)).setReg .q .rax
        (Value.trunc .q (s.getReg .q .rax &&& s.mem.readSize .q (s.regs.get .rsp + 32#64)))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rcx0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i83 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rcx) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i83 s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_xor_eax_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i86 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i86 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ from rfl]
  rw [step_xor_reg_reg .d .rax .rax hL]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_ret_caller (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i92 s
    s'.ms = none ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i92 = ⟨.ret, 1⟩ from rfl]
  rw [step_ret_taken hL (by simpa [Cpu.readMem] using hcan)]
  refine ⟨hlive, rfl, setReg_q_same s .rsp _, fun g hg => setReg_q_ne s .rsp g _ hg, rfl, rfl⟩

/-! ## Callee Trace Observations (`lantern_u256_lo`) -/

private abbrev ci0  : Instr := ⟨.mov .d (.reg .rcx false) (.imm 0x18#64), 5⟩
private abbrev ci5  : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rdi, index := some .rcx }), 4⟩
private abbrev ci9  : Instr := ⟨.bin .cmp .q (.reg .rax false) (.mem { base := some .rsi, index := some .rcx }), 4⟩
private abbrev ci13 : Instr := ⟨.jcc .b 11#64, 2⟩
private abbrev ci15 : Instr := ⟨.jcc .a 6#64, 2⟩
private abbrev ci17 : Instr := ⟨.bin .sub .q (.reg .rcx false) (.imm 8#64), 4⟩
private abbrev ci21 : Instr := ⟨.jcc .ae 0xffffffffffffffee#64, 2⟩
private abbrev ci23 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev ci25 : Instr := ⟨.ret, 1⟩
private abbrev ci26 : Instr := ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩
private abbrev ci31 : Instr := ⟨.ret, 1⟩

private theorem cstep_mov_ecx_24 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ci0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 24#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci0 = ⟨.mov .d (.reg .rcx false) (.imm 0x18#64), 5⟩ from rfl]
  rw [step_mov_reg_imm .d .rcx 0x18#64 hL]
  have hv : Value.writeView .d (s.regs.get .rcx) (Value.trunc .d 0x18#64) = 24#64 := by
    simp [Value.writeView, Value.trunc]; decide
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [hv]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cstep_mov_rax_load (s : Cpu) (hlive : s.ms = none) :
    let ea := s.regs.get .rdi + s.regs.get .rcx
    let s' := X86.step ci5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q ea ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci5 = ⟨.mov .q (.reg .rax false) (.mem { base := some .rdi, index := some .rcx }), 4⟩ from rfl]
  rw [step_mov_reg_mem .q .rax { base := some .rdi, index := some .rcx } hL rfl]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Scale.toVal, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cstep_cmp_rsi_rax (s : Cpu) (hlive : s.ms = none) :
    let lhs := s.regs.get .rax
    let rhs := s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)
    let s' := X86.step ci9 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (lhs.toNat < rhs.toNat) ∧
    s'.flags.zf = decide (lhs = rhs) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ci9 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)) s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Flags.sub, Flags.subCF, uval_q]
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult,
      Flags.subResult, Value.isZero, trunc_q]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by bv_omega, fun h => by rw [h]; bv_omega⟩

private theorem cstep_jcc_b (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 11#64) = true) :
    let s' := X86.step ci13 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 11#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci13 = ⟨.jcc .b 11#64, 2⟩ from rfl]
  rw [step_jcc .b 11#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> simp [Cc.eval, hcf]

private theorem cstep_jcc_a (s : Cpu) (hlive : s.ms = none)
    (hcan : (!s.flags.cf && !s.flags.zf) = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step ci15 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf && !s.flags.zf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci15 = ⟨.jcc .a 6#64, 2⟩ from rfl]
  rw [step_jcc .a 6#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> cases hzf : s.flags.zf <;> simp [Cc.eval, hcf, hzf]

private theorem cstep_sub_rcx_8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ci17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rcx).toNat < 8) ∧
    s'.regs.get .rcx = s.regs.get .rcx - 8#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci17 = ⟨.bin .sub .q (.reg .rcx false) (.imm 8#64), 4⟩ from rfl]
  rw [step_sub_reg_imm .q .rcx 8#64 hL]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.subCF, getReg_q, uval_q]
  · simp [Flags.subResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cstep_jcc_ae (s : Cpu) (hlive : s.ms = none)
    (hcan : !s.flags.cf = true → canonical (s.rip + 2#64 + 0xffffffffffffffee#64) = true) :
    let s' := X86.step ci21 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf then s.rip + 2#64 + 0xffffffffffffffee#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci21 = ⟨.jcc .ae 0xffffffffffffffee#64, 2⟩ from rfl]
  rw [step_jcc .ae 0xffffffffffffffee#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> simp [Cc.eval, hcf]

private theorem cstep_xor_eax_0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ci23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci23 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ from rfl]
  rw [step_xor_reg_reg .d .rax .rax hL]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cstep_mov_eax_1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ci26 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci26 = ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩ from rfl]
  rw [step_mov_reg_imm .d .rax 1#64 hL]
  have hv : Value.writeView .d (s.regs.get .rax) (Value.trunc .d 1#64) = 1#64 := by
    simp [Value.writeView, Value.trunc]; decide
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [hv]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem cstep_ret25 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ci25 s
    s'.ms = none ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci25 = ⟨.ret, 1⟩ from rfl]
  rw [step_ret_taken hL (by simpa [Cpu.readMem] using hcan)]
  refine ⟨hlive, rfl, setReg_q_same s .rsp _, fun g hg => setReg_q_ne s .rsp g _ hg, rfl, rfl⟩

private theorem cstep_ret31 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ci31 s
    s'.ms = none ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hL : Live s := by simp [Live, hlive]
  rw [show ci31 = ⟨.ret, 1⟩ from rfl]
  rw [step_ret_taken hL (by simpa [Cpu.readMem] using hcan)]
  refine ⟨hlive, rfl, setReg_q_same s .rsp _, fun g hg => setReg_q_ne s .rsp g _ hg, rfl, rfl⟩

private noncomputable def limbReads (a b k : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map (fun j => addr (a + k) + BitVec.ofNat 64 j) ++
  (List.range 8).map (fun j => addr (b + k) + BitVec.ofNat 64 j)

private noncomputable def limbsReadsFrom (n : Nat) (m : Lantern.Reference.Memory) (x : U256Lo.Args) :
    List Lantern.Reference.Address :=
  match n with
  | 0 => limbReads x.a x.b 0
  | n' + 1 =>
    limbReads x.a x.b (8 * (n' + 1)) ++
      if u64At m (x.a + 8 * (n' + 1)) < u64At m (x.b + 8 * (n' + 1)) then []
      else if u64At m (x.b + 8 * (n' + 1)) < u64At m (x.a + 8 * (n' + 1)) then []
      else limbsReadsFrom n' m x

private def limbsStepsFrom (n : Nat) (m : Lantern.Reference.Memory) (x : U256Lo.Args) : Nat :=
  match n with
  | 0 =>
    if u64At m x.a < u64At m x.b then 5
    else if u64At m x.b < u64At m x.a then 6
    else 8
  | n' + 1 =>
    if u64At m (x.a + 8 * (n' + 1)) < u64At m (x.b + 8 * (n' + 1)) then 5
    else if u64At m (x.b + 8 * (n' + 1)) < u64At m (x.a + 8 * (n' + 1)) then 6
    else 6 + limbsStepsFrom n' m x

private theorem limbsStepsFrom_le (n : Nat) (m : Lantern.Reference.Memory) (x : U256Lo.Args) :
    limbsStepsFrom n m x ≤ 6 * n + 8 := by
  induction n with
  | zero =>
    simp only [limbsStepsFrom]
    split <;> first | omega | (split <;> omega)
  | succ n' ih =>
    simp only [limbsStepsFrom]
    split <;> first | omega | (split <;> omega)

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {p : Nat} (hfit : Fits p 8)
    (h : ∀ q, Within p 8 q → m₁ q = m₂ q) :
    u64At m₁ p = u64At m₂ p := by
  have hle : ∀ (w : Nat), w ≤ 8 → ∀ q, (∀ j < w, m₁ (addr (q + j)) = m₂ (addr (q + j))) →
      readLE m₁ q w = readLE m₂ q w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w' ih =>
      intro hw q hq
      simp only [readLE, byteAt]
      have h0 : m₁ (addr q) = m₂ (addr q) := by simpa using hq 0 (by omega)
      have hrest : readLE m₁ (q + 1) w' = readLE m₂ (q + 1) w' :=
        ih (by omega) (q + 1) (fun j hj => by
          rw [Nat.add_assoc]; exact hq (1 + j) (by omega))
      rw [h0, hrest]
  apply hle 8 (by omega) p
  intro j hj
  apply h
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem limbsReadsFrom_congr {n : Nat} (hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {x : U256Lo.Args} (hx : U256Lo.entry m₁ x)
    (h : ∀ p, U256Lo.readable m₁ x p → m₁ p = m₂ p) :
    limbsReadsFrom n m₁ x = limbsReadsFrom n m₂ x := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    have hfitA : Fits x.a 32 := hx.2.1
    have hfitB : Fits x.b 32 := hx.2.2.2
    unfold Fits at hfitA hfitB
    have ha : u64At m₁ (x.a + 8 * (n' + 1)) = u64At m₂ (x.a + 8 * (n' + 1)) :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inl (by unfold Within at hq ⊢; omega))
    have hb : u64At m₁ (x.b + 8 * (n' + 1)) = u64At m₂ (x.b + 8 * (n' + 1)) :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inr (by unfold Within at hq ⊢; omega))
    simp only [limbsReadsFrom, ha, hb, ih (by omega)]

private theorem limbsStepsFrom_congr {n : Nat} (hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {x : U256Lo.Args} (hx : U256Lo.entry m₁ x)
    (h : ∀ p, U256Lo.readable m₁ x p → m₁ p = m₂ p) :
    limbsStepsFrom n m₁ x = limbsStepsFrom n m₂ x := by
  induction n with
  | zero =>
    have hfitA : Fits x.a 32 := hx.2.1
    have hfitB : Fits x.b 32 := hx.2.2.2
    unfold Fits at hfitA hfitB
    have ha : u64At m₁ x.a = u64At m₂ x.a :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inl (by unfold Within at hq ⊢; omega))
    have hb : u64At m₁ x.b = u64At m₂ x.b :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inr (by unfold Within at hq ⊢; omega))
    simp only [limbsStepsFrom, ha, hb]
  | succ n' ih =>
    have hfitA : Fits x.a 32 := hx.2.1
    have hfitB : Fits x.b 32 := hx.2.2.2
    unfold Fits at hfitA hfitB
    have ha : u64At m₁ (x.a + 8 * (n' + 1)) = u64At m₂ (x.a + 8 * (n' + 1)) :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inl (by unfold Within at hq ⊢; omega))
    have hb : u64At m₁ (x.b + 8 * (n' + 1)) = u64At m₂ (x.b + 8 * (n' + 1)) :=
      u64At_congr (by unfold Fits; omega) fun q hq => h q (Or.inr (by unfold Within at hq ⊢; omega))
    simp only [limbsStepsFrom, ha, hb, ih (by omega)]

private theorem cInst_eq :
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 0 = some ci0 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 5 = some ci5 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 9 = some ci9 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 13 = some ci13 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 15 = some ci15 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 17 = some ci17 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 21 = some ci21 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 23 = some ci23 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 25 = some ci25 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 26 = some ci26 ∧
    Lantern.Proofs.X86_64.lantern_u256_lo.instrAt 31 = some ci31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ite_bool_true {α : Sort _} {c : Bool} (h : c = true) (a b : α) :
    (if c = true then a else b) = a := by subst h; rfl

private theorem ite_bool_false {α : Sort _} {c : Bool} (h : c = false) (a b : α) :
    (if c = true then a else b) = b := by subst h; rfl

private theorem add_val2 (b x y z : Val) (h : x + y = z) : b + x + y = b + z := by
  rw [BitVec.add_assoc, h]

private theorem add_val3 (b x y z w : Val) (h : x + y + z = w) : b + x + y + z = b + w := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc x y z, h]

private theorem eval_u256_obs
    (eCaller : Contract.Env) (cBase : Val) (m : Lantern.Reference.Memory) (x : U256Lo.Args)
    {s0 : Cpu}
    (hx : U256Lo.entry m x) (hload : bytesLoaded cBytes cBase s0.mem)
    (hs0_live : s0.ms = none) (hs0_rip : s0.rip = cBase) (hs0_df : s0.flags.df = false)
    (hs0_rdi : s0.regs.get .rdi = addr x.a) (hs0_rsi : s0.regs.get .rsi = addr x.b)
    (hmem_agree : ∀ p, U256Lo.readable m x p → s0.mem.read p = m p)
    (hret_can : canonical (s0.mem.readSize .q (s0.regs.get .rsp)) = true)
    (hret_stk : ∀ j < 8, Contract.stack eCaller (s0.regs.get .rsp + BitVec.ofNat 64 j)) :
    ∃ fc trC,
      Run (fetchAt cBytes cInstrAt cBase) s0 trC fc ∧ closes 0 trC = true ∧
      fc.ms = none ∧
      (∀ y ∈ observe s0 (trC.map Prod.snd), y.1.regs.get .rsp = s0.regs.get .rsp) ∧
      (∀ y ∈ observe s0 (trC.map Prod.snd), isCall y.2 = false) ∧
      dataBytes eCaller true (observe s0 (trC.map Prod.snd)) = [] ∧
      dataBytes eCaller false (observe s0 (trC.map Prod.snd)) =
        (limbsReadsFrom 3 m x).filter (fun p => !decide (stack eCaller p) && !decide (code eCaller p)) ∧
      trC.length = 1 + limbsStepsFrom 3 m x := by
  have hcsz : cBytes.size = 32 := cBytes_size
  have hf0 : fetchAt cBytes cInstrAt cBase s0 = some ci0 :=
    fetchAt_of_loaded cBytes cInstrAt cBase s0 0 ci0 hload (by simpa using hs0_rip) cInst_eq.1 (by dsimp; omega)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step ci0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_rcx, hs1_other⟩ := cstep_mov_ecx_24 s0 hs0_live
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip hs1_df hs1_rcx hs1_other
  have hs1_rdi : s1.regs.get .rdi = addr x.a := (hs1_other .rdi (by decide)).trans hs0_rdi
  have hs1_rsi : s1.regs.get .rsi = addr x.b := (hs1_other .rsi (by decide)).trans hs0_rsi
  have hs1_rsp : s1.regs.get .rsp = s0.regs.get .rsp := hs1_other .rsp (by decide)
  have hs1_rip' : s1.rip = cBase + 5#64 := by rw [hs1_rip, hs0_rip]
  have hloop : ∀ (n : Nat) (_hn : n ≤ 3) (s : Cpu),
      s.ms = none → s.mem = s0.mem → s.rip = cBase + 5#64 → s.flags.df = false →
      s.regs.get .rdi = addr x.a → s.regs.get .rsi = addr x.b →
      s.regs.get .rcx = BitVec.ofNat 64 (8 * n) → s.regs.get .rsp = s0.regs.get .rsp →
      ∃ fc tr,
        Run (fetchAt cBytes cInstrAt cBase) s tr fc ∧ closes 0 tr = true ∧
        fc.ms = none ∧
        (∀ y ∈ observe s (tr.map Prod.snd), y.1.regs.get .rsp = s0.regs.get .rsp) ∧
        (∀ y ∈ observe s (tr.map Prod.snd), isCall y.2 = false) ∧
        dataBytes eCaller true (observe s (tr.map Prod.snd)) = [] ∧
        dataBytes eCaller false (observe s (tr.map Prod.snd)) =
          (limbsReadsFrom n m x).filter (fun p => !decide (stack eCaller p) && !decide (code eCaller p)) ∧
        tr.length = limbsStepsFrom n m x := by
    intro n
    induction n with
    | zero =>
      intro _ s hsl hsm hsr hsd hsdi hssi hsc hssp
      have hf5 : fetchAt cBytes cInstrAt cBase s = some ci5 :=
        fetchAt_of_loaded cBytes cInstrAt cBase s 5 ci5 (hsm ▸ hload) hsr cInst_eq.2.1 (by dsimp; omega)
      obtain ⟨sa, hsa_eq⟩ : ∃ sa, sa = X86.step ci5 s := ⟨_, rfl⟩
      obtain ⟨hsa_l, hsa_m, hsa_r, hsa_d, hsa_rax, hsa_o⟩ := cstep_mov_rax_load s hsl
      rw [← hsa_eq] at hsa_l hsa_m hsa_r hsa_d hsa_rax hsa_o
      have hsa_rip : sa.rip = cBase + 9#64 := by rw [hsa_r, hsr]; exact add_val2 cBase _ _ _ (by decide)
      have hsa_m' : sa.mem = s0.mem := hsa_m.trans hsm
      have hsa_rdi : sa.regs.get .rdi = addr x.a := (hsa_o .rdi (by decide)).trans hsdi
      have hsa_rsi : sa.regs.get .rsi = addr x.b := (hsa_o .rsi (by decide)).trans hssi
      have hsa_rcx : sa.regs.get .rcx = 0#64 := (hsa_o .rcx (by decide)).trans (by simpa using hsc)
      have hsa_rsp : sa.regs.get .rsp = s0.regs.get .rsp := (hsa_o .rsp (by decide)).trans hssp
      have hfitA : Fits x.a 32 := hx.2.1
      have hfitB : Fits x.b 32 := hx.2.2.2
      have hfitA8 : Fits x.a 8 := by unfold Fits at hfitA ⊢; omega
      have hfitB8 : Fits x.b 8 := by unfold Fits at hfitB ⊢; omega
      have hread_a : sa.regs.get .rax = BitVec.ofNat 64 (u64At m x.a) := by
        rw [hsa_rax, hsm, hsdi, hsc, show (8 * 0 : Nat) = 0 from rfl, BitVec.add_zero]
        rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read x.a (fun _ => rfl) hfitA8]
        rw [u64At_congr hfitA8 fun q hq => hmem_agree q (Or.inl (by unfold Within at hq ⊢; omega))]
      have hf9 : fetchAt cBytes cInstrAt cBase sa = some ci9 :=
        fetchAt_of_loaded cBytes cInstrAt cBase sa 9 ci9 (hsa_m' ▸ hload) hsa_rip cInst_eq.2.2.1 (by dsimp; omega)
      obtain ⟨sb, hsb_eq⟩ : ∃ sb, sb = X86.step ci9 sa := ⟨_, rfl⟩
      obtain ⟨hsb_l, hsb_m, hsb_r, hsb_d, hsb_cf, hsb_zf, hsb_regs⟩ := cstep_cmp_rsi_rax sa hsa_l
      rw [← hsb_eq] at hsb_l hsb_m hsb_r hsb_d hsb_cf hsb_zf hsb_regs
      have hsb_rip : sb.rip = cBase + 13#64 := by rw [hsb_r, hsa_rip]; exact add_val2 cBase _ _ _ (by decide)
      have hsb_m' : sb.mem = s0.mem := hsb_m.trans hsa_m'
      have hsb_rsp : sb.regs.get .rsp = s0.regs.get .rsp := by rw [hsb_regs]; exact hsa_rsp
      have hread_b : sa.mem.readSize .q (sa.regs.get .rsi + sa.regs.get .rcx) = BitVec.ofNat 64 (u64At m x.b) := by
        rw [hsa_m', hsa_rsi, hsa_rcx, BitVec.add_zero]
        rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read x.b (fun _ => rfl) hfitB8]
        rw [u64At_congr hfitB8 fun q hq => hmem_agree q (Or.inr (by unfold Within at hq ⊢; omega))]
      have hcf_eq : sb.flags.cf = decide (u64At m x.a < u64At m x.b) := by
        rw [hsb_cf, hread_a, hread_b, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (u64At_lt m x.a), Nat.mod_eq_of_lt (u64At_lt m x.b)]
      have hzf_eq : sb.flags.zf = decide (u64At m x.a = u64At m x.b) := by
        rw [hsb_zf, hread_a, hread_b, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro h; have ht := congrArg BitVec.toNat h
          simpa [Nat.mod_eq_of_lt (u64At_lt m x.a), Nat.mod_eq_of_lt (u64At_lt m x.b)] using ht
        · intro h; rw [h]
      have hf13 : fetchAt cBytes cInstrAt cBase sb = some ci13 :=
        fetchAt_of_loaded cBytes cInstrAt cBase sb 13 ci13 (hsb_m' ▸ hload) hsb_rip cInst_eq.2.2.2.1 (by dsimp; omega)
      obtain ⟨sc, hsc_eq⟩ : ∃ sc, sc = X86.step ci13 sb := ⟨_, rfl⟩
      have hcan26 : canonical (sb.rip + 2#64 + 11#64) = true := by
        rw [hsb_rip, add_val3 cBase 13#64 2#64 11#64 (BitVec.ofNat 64 26) (by decide)]
        exact bytesLoaded_canonical_at hload 26 (by omega)
      obtain ⟨hsc_l, hsc_m, hsc_r, hsc_fl, hsc_regs⟩ := cstep_jcc_b sb hsb_l (fun _ => hcan26)
      rw [← hsc_eq] at hsc_l hsc_m hsc_r hsc_fl hsc_regs
      have hsc_m' : sc.mem = s0.mem := hsc_m.trans hsb_m'
      have hsc_rsp : sc.regs.get .rsp = s0.regs.get .rsp := by rw [hsc_regs]; exact hsb_rsp
      have hacc_i5 : accessOf ci5 s = [⟨false, addr x.a, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, Scale.toVal, hsdi, hsc]
      have hacc_i9 : accessOf ci9 sa = [⟨false, addr x.b, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, Scale.toVal, hsa_rsi, hsa_rcx]
      have hacc_i13 : accessOf ci13 sb = [] := rfl
      have hret_filt_s : ∀ s' : Cpu, s'.regs.get .rsp = s0.regs.get .rsp →
          (DataAccess.addresses ⟨false, s'.regs.get .rsp, 8⟩).filter
            (fun p => !decide (stack eCaller p) && !decide (code eCaller p)) = [] := by
        intro s' hrsp'
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hrsp']; simp [hret_stk j hj]
      by_cases hlt : u64At m x.a < u64At m x.b
      · have hcf_t : sb.flags.cf = true := by simp [hcf_eq, hlt]
        have hsc_rip : sc.rip = cBase + 26#64 := by rw [hsc_r, hcf_t, hsb_rip, ite_bool_true rfl]; exact add_val3 cBase _ _ _ _ (by decide)
        have hf26 : fetchAt cBytes cInstrAt cBase sc = some ci26 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sc 26 ci26 (hsc_m' ▸ hload) hsc_rip cInst_eq.2.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
        obtain ⟨sd, hsd_eq⟩ : ∃ sd, sd = X86.step ci26 sc := ⟨_, rfl⟩
        obtain ⟨hsd_l, hsd_m, hsd_r, _, _, hsd_o⟩ := cstep_mov_eax_1 sc hsc_l
        rw [← hsd_eq] at hsd_l hsd_m hsd_r hsd_o
        have hsd_rip : sd.rip = cBase + 31#64 := by rw [hsd_r, hsc_rip]; exact add_val2 cBase _ _ _ (by decide)
        have hsd_m' : sd.mem = s0.mem := hsd_m.trans hsc_m'
        have hsd_rsp : sd.regs.get .rsp = s0.regs.get .rsp := (hsd_o .rsp (by decide)).trans hsc_rsp
        have hf31 : fetchAt cBytes cInstrAt cBase sd = some ci31 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sd 31 ci31 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.2.2.2.2.2 (by dsimp; omega)
        obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci31 sd := ⟨_, rfl⟩
        have hcan_ret : canonical (sd.mem.readSize .q (sd.regs.get .rsp)) = true := by
          rw [hsd_m', hsd_rsp]; exact hret_can
        obtain ⟨hse_l, _, _, _, _, _⟩ := cstep_ret31 sd hsd_l hcan_ret
        rw [← hse_eq] at hse_l
        have hrun : Run (fetchAt cBytes cInstrAt cBase) s
            [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci26), (sd.rip, ci31)] se := by
          refine .step hsl hf5 ?_
          rw [← hsa_eq]; refine .step hsa_l hf9 ?_
          rw [← hsb_eq]; refine .step hsb_l hf13 ?_
          rw [← hsc_eq]; refine .step hsc_l hf26 ?_
          rw [← hsd_eq]; refine .step hsd_l hf31 ?_
          rw [← hse_eq]; exact .nil se
        refine ⟨se, _, hrun, ?_, hse_l, ?_, ?_, ?_, ?_, ?_⟩
        · simp [closes, isReturn, isCall]
        · intro y hy
          simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro y hy
          simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl
        · have hacc26 : accessOf ci26 sc = [] := rfl
          have hacc31 : accessOf ci31 sd = [⟨false, sd.regs.get .rsp, 8⟩] := by
            simp [accessOf, dataAccesses]
          simp [dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            accessList, hacc_i5, hacc_i9, hacc_i13, hacc26, hacc31]
        · have hacc26 : accessOf ci26 sc = [] := rfl
          have hacc31 : accessOf ci31 sd = [⟨false, sd.regs.get .rsp, 8⟩] := by
            simp [accessOf, dataAccesses]
          simp only [dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            accessList, hacc_i5, hacc_i9, hacc_i13, hacc26, hacc31,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
            List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
            List.flatMap_append, List.filter_append, limbsReadsFrom, limbReads, Nat.add_zero]
          rw [hret_filt_s sd hsd_rsp, List.append_nil]; rfl
        · simp [limbsStepsFrom, hlt]
      · have hcf_f : sb.flags.cf = false := by simp [hcf_eq, hlt]
        have hsc_rip : sc.rip = cBase + 15#64 := by rw [hsc_r, hcf_f, hsb_rip, ite_bool_false rfl]; exact add_val2 cBase _ _ _ (by decide)
        have hf15 : fetchAt cBytes cInstrAt cBase sc = some ci15 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sc 15 ci15 (hsc_m' ▸ hload) hsc_rip cInst_eq.2.2.2.2.1 (by dsimp; omega)
        obtain ⟨sd, hsd_eq⟩ : ∃ sd, sd = X86.step ci15 sc := ⟨_, rfl⟩
        have hcan23 : canonical (sc.rip + 2#64 + 6#64) = true := by
          rw [hsc_rip, add_val3 cBase 15#64 2#64 6#64 (BitVec.ofNat 64 23) (by decide)]
          exact bytesLoaded_canonical_at hload 23 (by omega)
        obtain ⟨hsd_l, hsd_m, hsd_r, hsd_fl, hsd_regs⟩ := cstep_jcc_a sc hsc_l (fun _ => hcan23)
        rw [← hsd_eq] at hsd_l hsd_m hsd_r hsd_fl hsd_regs
        have hsd_m' : sd.mem = s0.mem := hsd_m.trans hsc_m'
        have hsd_rsp : sd.regs.get .rsp = s0.regs.get .rsp := by rw [hsd_regs]; exact hsc_rsp
        have hacc_i15 : accessOf ci15 sc = [] := rfl
        by_cases hgt : u64At m x.b < u64At m x.a
        · have hzf_f : sc.flags.zf = false := by rw [hsc_fl, hzf_eq]; simp; omega
          have hcf_f2 : sc.flags.cf = false := hsc_fl ▸ hcf_f
          have hsd_rip : sd.rip = cBase + 23#64 := by rw [hsd_r, hcf_f2, hzf_f, hsc_rip, ite_bool_true (by decide)]; exact add_val3 cBase _ _ _ _ (by decide)
          have hf23 : fetchAt cBytes cInstrAt cBase sd = some ci23 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sd 23 ci23 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci23 sd := ⟨_, rfl⟩
          obtain ⟨hse_l, hse_m, hse_r, _, _, hse_o⟩ := cstep_xor_eax_0 sd hsd_l
          rw [← hse_eq] at hse_l hse_m hse_r hse_o
          have hse_rip : se.rip = cBase + 25#64 := by rw [hse_r, hsd_rip]; exact add_val2 cBase _ _ _ (by decide)
          have hse_m' : se.mem = s0.mem := hse_m.trans hsd_m'
          have hse_rsp : se.regs.get .rsp = s0.regs.get .rsp := (hse_o .rsp (by decide)).trans hsd_rsp
          have hf25 : fetchAt cBytes cInstrAt cBase se = some ci25 :=
            fetchAt_of_loaded cBytes cInstrAt cBase se 25 ci25 (hse_m' ▸ hload) hse_rip cInst_eq.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = X86.step ci25 se := ⟨_, rfl⟩
          have hcan_ret : canonical (se.mem.readSize .q (se.regs.get .rsp)) = true := by
            rw [hse_m', hse_rsp]; exact hret_can
          obtain ⟨hsf_l, _, _, _, _, _⟩ := cstep_ret25 se hse_l hcan_ret
          rw [← hsf_eq] at hsf_l
          have hrun : Run (fetchAt cBytes cInstrAt cBase) s
              [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci15), (sd.rip, ci23), (se.rip, ci25)] sf := by
            refine .step hsl hf5 ?_
            rw [← hsa_eq]; refine .step hsa_l hf9 ?_
            rw [← hsb_eq]; refine .step hsb_l hf13 ?_
            rw [← hsc_eq]; refine .step hsc_l hf15 ?_
            rw [← hsd_eq]; refine .step hsd_l hf23 ?_
            rw [← hse_eq]; refine .step hse_l hf25 ?_
            rw [← hsf_eq]; exact .nil sf
          refine ⟨sf, _, hrun, ?_, hsf_l, ?_, ?_, ?_, ?_, ?_⟩
          · simp [closes, isReturn, isCall]
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · have hacc23 : accessOf ci23 sd = [] := rfl
            have hacc25 : accessOf ci25 se = [⟨false, se.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp [dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc23, hacc25]
          · have hacc23 : accessOf ci23 sd = [] := rfl
            have hacc25 : accessOf ci25 se = [⟨false, se.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp only [dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc23, hacc25,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
              List.flatMap_append, List.filter_append, limbsReadsFrom, limbReads, Nat.add_zero]
            rw [hret_filt_s se hse_rsp, List.append_nil]; rfl
          · simp [limbsStepsFrom, hlt, hgt]
        · have heq_ab : u64At m x.a = u64At m x.b := by omega
          have hzf_t : sc.flags.zf = true := by rw [hsc_fl, hzf_eq]; simp [heq_ab]
          have hcf_f2 : sc.flags.cf = false := hsc_fl ▸ hcf_f
          have hsd_rip : sd.rip = cBase + 17#64 := by rw [hsd_r, hcf_f2, hzf_t, hsc_rip, ite_bool_false (by decide)]; exact add_val2 cBase _ _ _ (by decide)
          have hf17 : fetchAt cBytes cInstrAt cBase sd = some ci17 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sd 17 ci17 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci17 sd := ⟨_, rfl⟩
          obtain ⟨hse_l, hse_m, hse_r, _, hse_cf, _, hse_o⟩ := cstep_sub_rcx_8 sd hsd_l
          rw [← hse_eq] at hse_l hse_m hse_r hse_cf hse_o
          have hse_rip : se.rip = cBase + 21#64 := by rw [hse_r, hsd_rip]; exact add_val2 cBase _ _ _ (by decide)
          have hse_m' : se.mem = s0.mem := hse_m.trans hsd_m'
          have hse_rsp : se.regs.get .rsp = s0.regs.get .rsp := (hse_o .rsp (by decide)).trans hsd_rsp
          have hsd_rcx : sd.regs.get .rcx = 0#64 := by rw [hsd_regs, hsc_regs, hsb_regs]; exact hsa_rcx
          have hse_cf_t : se.flags.cf = true := by rw [hse_cf, hsd_rcx]; decide
          have hf21 : fetchAt cBytes cInstrAt cBase se = some ci21 :=
            fetchAt_of_loaded cBytes cInstrAt cBase se 21 ci21 (hse_m' ▸ hload) hse_rip cInst_eq.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = X86.step ci21 se := ⟨_, rfl⟩
          obtain ⟨hsf_l, hsf_m, hsf_r, _, hsf_regs⟩ := cstep_jcc_ae se hse_l (fun h => by simp [hse_cf_t] at h)
          rw [← hsf_eq] at hsf_l hsf_m hsf_r hsf_regs
          have hsf_rip : sf.rip = cBase + 23#64 := by rw [hsf_r, hse_cf_t, hse_rip, ite_bool_false (by decide)]; exact add_val2 cBase _ _ _ (by decide)
          have hsf_m' : sf.mem = s0.mem := hsf_m.trans hse_m'
          have hsf_rsp : sf.regs.get .rsp = s0.regs.get .rsp := by rw [hsf_regs]; exact hse_rsp
          have hf23 : fetchAt cBytes cInstrAt cBase sf = some ci23 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sf 23 ci23 (hsf_m' ▸ hload) hsf_rip cInst_eq.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sg, hsg_eq⟩ : ∃ sg, sg = X86.step ci23 sf := ⟨_, rfl⟩
          obtain ⟨hsg_l, hsg_m, hsg_r, _, _, hsg_o⟩ := cstep_xor_eax_0 sf hsf_l
          rw [← hsg_eq] at hsg_l hsg_m hsg_r hsg_o
          have hsg_rip : sg.rip = cBase + 25#64 := by rw [hsg_r, hsf_rip]; exact add_val2 cBase _ _ _ (by decide)
          have hsg_m' : sg.mem = s0.mem := hsg_m.trans hsf_m'
          have hsg_rsp : sg.regs.get .rsp = s0.regs.get .rsp := (hsg_o .rsp (by decide)).trans hsf_rsp
          have hf25 : fetchAt cBytes cInstrAt cBase sg = some ci25 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sg 25 ci25 (hsg_m' ▸ hload) hsg_rip cInst_eq.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sh, hsh_eq⟩ : ∃ sh, sh = X86.step ci25 sg := ⟨_, rfl⟩
          have hcan_ret : canonical (sg.mem.readSize .q (sg.regs.get .rsp)) = true := by
            rw [hsg_m', hsg_rsp]; exact hret_can
          obtain ⟨hsh_l, _, _, _, _, _⟩ := cstep_ret25 sg hsg_l hcan_ret
          rw [← hsh_eq] at hsh_l
          have hrun : Run (fetchAt cBytes cInstrAt cBase) s
              [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci15), (sd.rip, ci17),
               (se.rip, ci21), (sf.rip, ci23), (sg.rip, ci25)] sh := by
            refine .step hsl hf5 ?_
            rw [← hsa_eq]; refine .step hsa_l hf9 ?_
            rw [← hsb_eq]; refine .step hsb_l hf13 ?_
            rw [← hsc_eq]; refine .step hsc_l hf15 ?_
            rw [← hsd_eq]; refine .step hsd_l hf17 ?_
            rw [← hse_eq]; refine .step hse_l hf21 ?_
            rw [← hsf_eq]; refine .step hsf_l hf23 ?_
            rw [← hsg_eq]; refine .step hsg_l hf25 ?_
            rw [← hsh_eq]; exact .nil sh
          refine ⟨sh, _, hrun, ?_, hsh_l, ?_, ?_, ?_, ?_, ?_⟩
          · simp [closes, isReturn, isCall]
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq, ← hsf_eq, ← hsg_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hssp
            · exact hsa_rsp
            · exact hsb_rsp
            · exact hsc_rsp
            · exact hsd_rsp
            · exact hse_rsp
            · exact hsf_rsp
            · exact hsg_rsp
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq, ← hsf_eq, ← hsg_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · have hacc17 : accessOf ci17 sd = [] := rfl
            have hacc21 : accessOf ci21 se = [] := rfl
            have hacc23 : accessOf ci23 sf = [] := rfl
            have hacc25 : accessOf ci25 sg = [⟨false, sg.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp [dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq, ← hsf_eq, ← hsg_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc17, hacc21, hacc23, hacc25]
          · have hacc17 : accessOf ci17 sd = [] := rfl
            have hacc21 : accessOf ci21 se = [] := rfl
            have hacc23 : accessOf ci23 sf = [] := rfl
            have hacc25 : accessOf ci25 sg = [⟨false, sg.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp only [dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq, ← hsf_eq, ← hsg_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc17, hacc21, hacc23, hacc25,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
              List.flatMap_append, List.filter_append, limbsReadsFrom, limbReads, Nat.add_zero]
            rw [hret_filt_s sg hsg_rsp, List.append_nil]; rfl
          · simp [limbsStepsFrom, hlt, hgt]
    | succ n ih =>
      intro hn s hsl hsm hsr hsd hsdi hssi hsc hssp
      have hfitA : Fits x.a 32 := hx.2.1
      have hfitB : Fits x.b 32 := hx.2.2.2
      have hfitA_nat : x.a + 32 ≤ 2 ^ 64 := hfitA
      have hfitB_nat : x.b + 32 ≤ 2 ^ 64 := hfitB
      have hk_lt32 : 8 * (n + 1) + 8 ≤ 32 := by omega
      have haddA : addr x.a + BitVec.ofNat 64 (8 * (n + 1)) = addr (x.a + 8 * (n + 1)) :=
        addr_add_nat x.a (8 * (n + 1)) (by omega)
      have haddB : addr x.b + BitVec.ofNat 64 (8 * (n + 1)) = addr (x.b + 8 * (n + 1)) :=
        addr_add_nat x.b (8 * (n + 1)) (by omega)
      have hfitA8 : Fits (x.a + 8 * (n + 1)) 8 := by unfold Fits; omega
      have hfitB8 : Fits (x.b + 8 * (n + 1)) 8 := by unfold Fits; omega
      have hf5 : fetchAt cBytes cInstrAt cBase s = some ci5 :=
        fetchAt_of_loaded cBytes cInstrAt cBase s 5 ci5 (hsm ▸ hload) hsr cInst_eq.2.1 (by dsimp; omega)
      obtain ⟨sa, hsa_eq⟩ : ∃ sa, sa = X86.step ci5 s := ⟨_, rfl⟩
      obtain ⟨hsa_l, hsa_m, hsa_r, hsa_d, hsa_rax, hsa_o⟩ := cstep_mov_rax_load s hsl
      rw [← hsa_eq] at hsa_l hsa_m hsa_r hsa_d hsa_rax hsa_o
      have hsa_rip : sa.rip = cBase + 9#64 := by rw [hsa_r, hsr]; exact add_val2 cBase _ _ _ (by decide)
      have hsa_m' : sa.mem = s0.mem := hsa_m.trans hsm
      have hsa_rdi : sa.regs.get .rdi = addr x.a := (hsa_o .rdi (by decide)).trans hsdi
      have hsa_rsi : sa.regs.get .rsi = addr x.b := (hsa_o .rsi (by decide)).trans hssi
      have hsa_rcx : sa.regs.get .rcx = BitVec.ofNat 64 (8 * (n + 1)) := (hsa_o .rcx (by decide)).trans hsc
      have hsa_rsp : sa.regs.get .rsp = s0.regs.get .rsp := (hsa_o .rsp (by decide)).trans hssp
      have hread_a : sa.regs.get .rax = BitVec.ofNat 64 (u64At m (x.a + 8 * (n + 1))) := by
        rw [hsa_rax, hsm, hsdi, hsc, haddA]
        rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read (x.a + 8 * (n + 1)) (fun _ => rfl) hfitA8]
        rw [u64At_congr hfitA8 fun q hq => hmem_agree q (Or.inl (by unfold Within at hq ⊢; omega))]
      have hf9 : fetchAt cBytes cInstrAt cBase sa = some ci9 :=
        fetchAt_of_loaded cBytes cInstrAt cBase sa 9 ci9 (hsa_m' ▸ hload) hsa_rip cInst_eq.2.2.1 (by dsimp; omega)
      obtain ⟨sb, hsb_eq⟩ : ∃ sb, sb = X86.step ci9 sa := ⟨_, rfl⟩
      obtain ⟨hsb_l, hsb_m, hsb_r, hsb_d, hsb_cf, hsb_zf, hsb_regs⟩ := cstep_cmp_rsi_rax sa hsa_l
      rw [← hsb_eq] at hsb_l hsb_m hsb_r hsb_d hsb_cf hsb_zf hsb_regs
      have hsb_rip : sb.rip = cBase + 13#64 := by rw [hsb_r, hsa_rip]; exact add_val2 cBase _ _ _ (by decide)
      have hsb_m' : sb.mem = s0.mem := hsb_m.trans hsa_m'
      have hsb_rsp : sb.regs.get .rsp = s0.regs.get .rsp := by rw [hsb_regs]; exact hsa_rsp
      have hread_b : sa.mem.readSize .q (sa.regs.get .rsi + sa.regs.get .rcx) =
          BitVec.ofNat 64 (u64At m (x.b + 8 * (n + 1))) := by
        rw [hsa_m', hsa_rsi, hsa_rcx, haddB]
        rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read (x.b + 8 * (n + 1)) (fun _ => rfl) hfitB8]
        rw [u64At_congr hfitB8 fun q hq => hmem_agree q (Or.inr (by unfold Within at hq ⊢; omega))]
      have hcf_eq : sb.flags.cf = decide (u64At m (x.a + 8 * (n + 1)) < u64At m (x.b + 8 * (n + 1))) := by
        rw [hsb_cf, hread_a, hread_b, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (u64At_lt m _), Nat.mod_eq_of_lt (u64At_lt m _)]
      have hzf_eq : sb.flags.zf = decide (u64At m (x.a + 8 * (n + 1)) = u64At m (x.b + 8 * (n + 1))) := by
        rw [hsb_zf, hread_a, hread_b, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro h; have ht := congrArg BitVec.toNat h
          simpa [Nat.mod_eq_of_lt (u64At_lt m _), Nat.mod_eq_of_lt (u64At_lt m _)] using ht
        · intro h; rw [h]
      have hf13 : fetchAt cBytes cInstrAt cBase sb = some ci13 :=
        fetchAt_of_loaded cBytes cInstrAt cBase sb 13 ci13 (hsb_m' ▸ hload) hsb_rip cInst_eq.2.2.2.1 (by dsimp; omega)
      obtain ⟨sc, hsc_eq⟩ : ∃ sc, sc = X86.step ci13 sb := ⟨_, rfl⟩
      have hcan26 : canonical (sb.rip + 2#64 + 11#64) = true := by
        rw [hsb_rip, add_val3 cBase 13#64 2#64 11#64 (BitVec.ofNat 64 26) (by decide)]
        exact bytesLoaded_canonical_at hload 26 (by omega)
      obtain ⟨hsc_l, hsc_m, hsc_r, hsc_fl, hsc_regs⟩ := cstep_jcc_b sb hsb_l (fun _ => hcan26)
      rw [← hsc_eq] at hsc_l hsc_m hsc_r hsc_fl hsc_regs
      have hsc_m' : sc.mem = s0.mem := hsc_m.trans hsb_m'
      have hsc_rsp : sc.regs.get .rsp = s0.regs.get .rsp := by rw [hsc_regs]; exact hsb_rsp
      have hacc_i5 : accessOf ci5 s = [⟨false, addr (x.a + 8 * (n + 1)), 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, Scale.toVal, hsdi, hsc, haddA]
      have hacc_i9 : accessOf ci9 sa = [⟨false, addr (x.b + 8 * (n + 1)), 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, Scale.toVal, hsa_rsi, hsa_rcx, haddB]
      have hacc_i13 : accessOf ci13 sb = [] := rfl
      have hret_filt_s : ∀ s' : Cpu, s'.regs.get .rsp = s0.regs.get .rsp →
          (DataAccess.addresses ⟨false, s'.regs.get .rsp, 8⟩).filter
            (fun p => !decide (stack eCaller p) && !decide (code eCaller p)) = [] := by
        intro s' hrsp'
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hrsp']; simp [hret_stk j hj]
      by_cases hlt : u64At m (x.a + 8 * (n + 1)) < u64At m (x.b + 8 * (n + 1))
      · have hcf_t : sb.flags.cf = true := by simp [hcf_eq, hlt]
        have hsc_rip : sc.rip = cBase + 26#64 := by rw [hsc_r, hcf_t, hsb_rip, ite_bool_true rfl]; exact add_val3 cBase _ _ _ _ (by decide)
        have hf26 : fetchAt cBytes cInstrAt cBase sc = some ci26 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sc 26 ci26 (hsc_m' ▸ hload) hsc_rip cInst_eq.2.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
        obtain ⟨sd, hsd_eq⟩ : ∃ sd, sd = X86.step ci26 sc := ⟨_, rfl⟩
        obtain ⟨hsd_l, hsd_m, hsd_r, _, _, hsd_o⟩ := cstep_mov_eax_1 sc hsc_l
        rw [← hsd_eq] at hsd_l hsd_m hsd_r hsd_o
        have hsd_rip : sd.rip = cBase + 31#64 := by rw [hsd_r, hsc_rip]; exact add_val2 cBase _ _ _ (by decide)
        have hsd_m' : sd.mem = s0.mem := hsd_m.trans hsc_m'
        have hsd_rsp : sd.regs.get .rsp = s0.regs.get .rsp := (hsd_o .rsp (by decide)).trans hsc_rsp
        have hf31 : fetchAt cBytes cInstrAt cBase sd = some ci31 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sd 31 ci31 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.2.2.2.2.2 (by dsimp; omega)
        obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci31 sd := ⟨_, rfl⟩
        have hcan_ret : canonical (sd.mem.readSize .q (sd.regs.get .rsp)) = true := by
          rw [hsd_m', hsd_rsp]; exact hret_can
        obtain ⟨hse_l, _, _, _, _, _⟩ := cstep_ret31 sd hsd_l hcan_ret
        rw [← hse_eq] at hse_l
        have hrun : Run (fetchAt cBytes cInstrAt cBase) s
            [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci26), (sd.rip, ci31)] se := by
          refine .step hsl hf5 ?_
          rw [← hsa_eq]; refine .step hsa_l hf9 ?_
          rw [← hsb_eq]; refine .step hsb_l hf13 ?_
          rw [← hsc_eq]; refine .step hsc_l hf26 ?_
          rw [← hsd_eq]; refine .step hsd_l hf31 ?_
          rw [← hse_eq]; exact .nil se
        refine ⟨se, _, hrun, ?_, hse_l, ?_, ?_, ?_, ?_, ?_⟩
        · simp [closes, isReturn, isCall]
        · intro y hy
          simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
        · intro y hy
          simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl
        · have hacc26 : accessOf ci26 sc = [] := rfl
          have hacc31 : accessOf ci31 sd = [⟨false, sd.regs.get .rsp, 8⟩] := by
            simp [accessOf, dataAccesses]
          simp [dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            accessList, hacc_i5, hacc_i9, hacc_i13, hacc26, hacc31]
        · have hacc26 : accessOf ci26 sc = [] := rfl
          have hacc31 : accessOf ci31 sd = [⟨false, sd.regs.get .rsp, 8⟩] := by
            simp [accessOf, dataAccesses]
          simp only [dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq,
            accessList, hacc_i5, hacc_i9, hacc_i13, hacc26, hacc31,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
            List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
            List.flatMap_append, List.filter_append, limbsReadsFrom, limbReads, hlt]
          rw [hret_filt_s sd hsd_rsp, List.append_nil]; rfl
        · simp [limbsStepsFrom, hlt]
      · have hcf_f : sb.flags.cf = false := by simp [hcf_eq, hlt]
        have hsc_rip : sc.rip = cBase + 15#64 := by rw [hsc_r, hcf_f, hsb_rip, ite_bool_false rfl]; exact add_val2 cBase _ _ _ (by decide)
        have hf15 : fetchAt cBytes cInstrAt cBase sc = some ci15 :=
          fetchAt_of_loaded cBytes cInstrAt cBase sc 15 ci15 (hsc_m' ▸ hload) hsc_rip cInst_eq.2.2.2.2.1 (by dsimp; omega)
        obtain ⟨sd, hsd_eq⟩ : ∃ sd, sd = X86.step ci15 sc := ⟨_, rfl⟩
        have hcan23 : canonical (sc.rip + 2#64 + 6#64) = true := by
          rw [hsc_rip, add_val3 cBase 15#64 2#64 6#64 (BitVec.ofNat 64 23) (by decide)]
          exact bytesLoaded_canonical_at hload 23 (by omega)
        obtain ⟨hsd_l, hsd_m, hsd_r, hsd_fl, hsd_regs⟩ := cstep_jcc_a sc hsc_l (fun _ => hcan23)
        rw [← hsd_eq] at hsd_l hsd_m hsd_r hsd_fl hsd_regs
        have hsd_m' : sd.mem = s0.mem := hsd_m.trans hsc_m'
        have hsd_rsp : sd.regs.get .rsp = s0.regs.get .rsp := by rw [hsd_regs]; exact hsc_rsp
        have hacc_i15 : accessOf ci15 sc = [] := rfl
        by_cases hgt : u64At m (x.b + 8 * (n + 1)) < u64At m (x.a + 8 * (n + 1))
        · have hzf_f : sc.flags.zf = false := by rw [hsc_fl, hzf_eq]; simp; omega
          have hcf_f2 : sc.flags.cf = false := hsc_fl ▸ hcf_f
          have hsd_rip : sd.rip = cBase + 23#64 := by rw [hsd_r, hcf_f2, hzf_f, hsc_rip, ite_bool_true (by decide)]; exact add_val3 cBase _ _ _ _ (by decide)
          have hf23 : fetchAt cBytes cInstrAt cBase sd = some ci23 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sd 23 ci23 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci23 sd := ⟨_, rfl⟩
          obtain ⟨hse_l, hse_m, hse_r, _, _, hse_o⟩ := cstep_xor_eax_0 sd hsd_l
          rw [← hse_eq] at hse_l hse_m hse_r hse_o
          have hse_rip : se.rip = cBase + 25#64 := by rw [hse_r, hsd_rip]; exact add_val2 cBase _ _ _ (by decide)
          have hse_m' : se.mem = s0.mem := hse_m.trans hsd_m'
          have hse_rsp : se.regs.get .rsp = s0.regs.get .rsp := (hse_o .rsp (by decide)).trans hsd_rsp
          have hf25 : fetchAt cBytes cInstrAt cBase se = some ci25 :=
            fetchAt_of_loaded cBytes cInstrAt cBase se 25 ci25 (hse_m' ▸ hload) hse_rip cInst_eq.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = X86.step ci25 se := ⟨_, rfl⟩
          have hcan_ret : canonical (se.mem.readSize .q (se.regs.get .rsp)) = true := by
            rw [hse_m', hse_rsp]; exact hret_can
          obtain ⟨hsf_l, _, _, _, _, _⟩ := cstep_ret25 se hse_l hcan_ret
          rw [← hsf_eq] at hsf_l
          have hrun : Run (fetchAt cBytes cInstrAt cBase) s
              [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci15), (sd.rip, ci23), (se.rip, ci25)] sf := by
            refine .step hsl hf5 ?_
            rw [← hsa_eq]; refine .step hsa_l hf9 ?_
            rw [← hsb_eq]; refine .step hsb_l hf13 ?_
            rw [← hsc_eq]; refine .step hsc_l hf15 ?_
            rw [← hsd_eq]; refine .step hsd_l hf23 ?_
            rw [← hse_eq]; refine .step hse_l hf25 ?_
            rw [← hsf_eq]; exact .nil sf
          refine ⟨sf, _, hrun, ?_, hsf_l, ?_, ?_, ?_, ?_, ?_⟩
          · simp [closes, isReturn, isCall]
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · intro y hy
            simp only [observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · have hacc23 : accessOf ci23 sd = [] := rfl
            have hacc25 : accessOf ci25 se = [⟨false, se.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp [dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc23, hacc25]
          · have hacc23 : accessOf ci23 sd = [] := rfl
            have hacc25 : accessOf ci25 se = [⟨false, se.regs.get .rsp, 8⟩] := by
              simp [accessOf, dataAccesses]
            simp only [dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc23, hacc25,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
              List.flatMap_append, List.filter_append, limbsReadsFrom, limbReads, hlt, hgt]
            rw [hret_filt_s se hse_rsp, List.append_nil]; rfl
          · simp [limbsStepsFrom, hlt, hgt]
        · have heq_ab : u64At m (x.a + 8 * (n + 1)) = u64At m (x.b + 8 * (n + 1)) := by omega
          have hzf_t : sc.flags.zf = true := by rw [hsc_fl, hzf_eq]; simp [heq_ab]
          have hcf_f2 : sc.flags.cf = false := hsc_fl ▸ hcf_f
          have hsd_rip : sd.rip = cBase + 17#64 := by rw [hsd_r, hcf_f2, hzf_t, hsc_rip, ite_bool_false (by decide)]; exact add_val2 cBase _ _ _ (by decide)
          have hf17 : fetchAt cBytes cInstrAt cBase sd = some ci17 :=
            fetchAt_of_loaded cBytes cInstrAt cBase sd 17 ci17 (hsd_m' ▸ hload) hsd_rip cInst_eq.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨se, hse_eq⟩ : ∃ se, se = X86.step ci17 sd := ⟨_, rfl⟩
          obtain ⟨hse_l, hse_m, hse_r, hse_d, hse_cf, hse_rcx, hse_o⟩ := cstep_sub_rcx_8 sd hsd_l
          rw [← hse_eq] at hse_l hse_m hse_r hse_d hse_cf hse_rcx hse_o
          have hse_rip : se.rip = cBase + 21#64 := by rw [hse_r, hsd_rip]; exact add_val2 cBase _ _ _ (by decide)
          have hse_m' : se.mem = s0.mem := hse_m.trans hsd_m'
          have hse_rsp : se.regs.get .rsp = s0.regs.get .rsp := (hse_o .rsp (by decide)).trans hsd_rsp
          have hsd_rcx : sd.regs.get .rcx = BitVec.ofNat 64 (8 * (n + 1)) := by
            rw [hsd_regs, hsc_regs, hsb_regs]; exact hsa_rcx
          have hse_cf_f : se.flags.cf = false := by
            rw [hse_cf, hsd_rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp; omega
          have hse_rcx' : se.regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
            rw [hse_rcx, hsd_rcx]
            apply BitVec.eq_of_toNat_eq
            have h8le : (8#64 : Val) ≤ BitVec.ofNat 64 (8 * (n + 1)) :=
              BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
            rw [BitVec.toNat_sub_of_le h8le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hf21 : fetchAt cBytes cInstrAt cBase se = some ci21 :=
            fetchAt_of_loaded cBytes cInstrAt cBase se 21 ci21 (hse_m' ▸ hload) hse_rip cInst_eq.2.2.2.2.2.2.1 (by dsimp; omega)
          obtain ⟨sf, hsf_eq⟩ : ∃ sf, sf = X86.step ci21 se := ⟨_, rfl⟩
          have hcan5 : canonical (se.rip + 2#64 + 0xffffffffffffffee#64) = true := by
            rw [hse_rip, add_val3 cBase 21#64 2#64 0xffffffffffffffee#64 (BitVec.ofNat 64 5) (by decide)]
            exact bytesLoaded_canonical_at hload 5 (by omega)
          obtain ⟨hsf_l, hsf_m, hsf_r, hsf_fl, hsf_regs⟩ := cstep_jcc_ae se hse_l (fun _ => hcan5)
          rw [← hsf_eq] at hsf_l hsf_m hsf_r hsf_fl hsf_regs
          have hsf_rip : sf.rip = cBase + 5#64 := by rw [hsf_r, hse_cf_f, hse_rip, ite_bool_true (by decide)]; exact add_val3 cBase _ _ _ _ (by decide)
          have hsf_m' : sf.mem = s0.mem := hsf_m.trans hse_m'
          have hsf_df : sf.flags.df = false := by rw [hsf_fl]; exact hse_d.trans (hsd_fl ▸ hsc_fl ▸ hsb_d.trans (hsa_d.trans hsd))
          have hsf_rdi : sf.regs.get .rdi = addr x.a := by
            rw [hsf_regs]; exact (hse_o .rdi (by decide)).trans (by rw [hsd_regs, hsc_regs, hsb_regs]; exact hsa_rdi)
          have hsf_rsi : sf.regs.get .rsi = addr x.b := by
            rw [hsf_regs]; exact (hse_o .rsi (by decide)).trans (by rw [hsd_regs, hsc_regs, hsb_regs]; exact hsa_rsi)
          have hsf_rcx : sf.regs.get .rcx = BitVec.ofNat 64 (8 * n) := by rw [hsf_regs]; exact hse_rcx'
          have hsf_rsp : sf.regs.get .rsp = s0.regs.get .rsp := by rw [hsf_regs]; exact hse_rsp
          obtain ⟨fc, tr_rest, hrun_rest, hcl_rest, hfc_l, hstk_rest, hcall_rest, hwr_rest, hrd_rest, hlen_rest⟩ :=
            ih (by omega) sf hsf_l hsf_m' hsf_rip hsf_df hsf_rdi hsf_rsi hsf_rcx hsf_rsp
          let pre : List (Val × Instr) :=
            [(s.rip, ci5), (sa.rip, ci9), (sb.rip, ci13), (sc.rip, ci15), (sd.rip, ci17), (se.rip, ci21)]
          have hrun_pre : Run (fetchAt cBytes cInstrAt cBase) s pre sf := by
            refine .step hsl hf5 ?_
            rw [← hsa_eq]; refine .step hsa_l hf9 ?_
            rw [← hsb_eq]; refine .step hsb_l hf13 ?_
            rw [← hsc_eq]; refine .step hsc_l hf15 ?_
            rw [← hsd_eq]; refine .step hsd_l hf17 ?_
            rw [← hse_eq]; refine .step hse_l hf21 ?_
            rw [← hsf_eq]; exact .nil sf
          have hfold_pre : List.foldl (fun s i => X86.step i s) s (pre.map Prod.snd) = sf :=
            run_foldl_eq hrun_pre
          have hobs_split : observe s ((pre ++ tr_rest).map Prod.snd) =
              observe s (pre.map Prod.snd) ++ observe sf (tr_rest.map Prod.snd) := by
            rw [List.map_append, observe_append, ← hfold_pre]
          refine ⟨fc, pre ++ tr_rest, Run.append hrun_pre hrun_rest, ?_, hfc_l, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [pre, List.cons_append, closes, isReturn, isCall, Bool.false_eq_true, ↓reduceIte]
            exact hcl_rest
          · intro y hy
            rw [hobs_split, List.mem_append] at hy
            rcases hy with hy | hy
            · simp only [pre, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
                List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hssp
              · exact hsa_rsp
              · exact hsb_rsp
              · exact hsc_rsp
              · exact hsd_rsp
              · exact hse_rsp
            · exact hstk_rest y hy
          · intro y hy
            rw [hobs_split, List.mem_append] at hy
            rcases hy with hy | hy
            · simp only [pre, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
                List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · exact hcall_rest y hy
          · rw [hobs_split, dataBytes_append, hwr_rest, List.append_nil]
            have hacc17 : accessOf ci17 sd = [] := rfl
            have hacc21 : accessOf ci21 se = [] := rfl
            simp [pre, dataBytes, observe, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
              accessList, hacc_i5, hacc_i9, hacc_i13, hacc_i15, hacc17, hacc21]
          · rw [hobs_split, dataBytes_append, hrd_rest]
            have hpre_rd : dataBytes eCaller false (observe s (pre.map Prod.snd)) =
                (limbReads x.a x.b (8 * (n + 1))).filter (fun p => !decide (stack eCaller p) && !decide (code eCaller p)) := by
              simp only [pre, dataBytes, observe, List.map, ← hsa_eq, ← hsb_eq, ← hsc_eq, ← hsd_eq, ← hse_eq,
                accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                hacc_i5, hacc_i9, hacc_i13, hacc_i15]
              have hacc17 : accessOf ci17 sd = [] := rfl
              have hacc21 : accessOf ci21 se = [] := rfl
              rw [hacc17, hacc21]
              simp only [List.append_nil]
              rfl
            rw [hpre_rd, ← List.filter_append]
            simp [limbsReadsFrom, hlt, hgt]
          · simp [pre, limbsStepsFrom, hlt, hgt, hlen_rest]; omega
  obtain ⟨fc, tr_loop, hrun_loop, hcl_loop, hfc_l, hstk_loop, hcall_loop, hwr_loop, hrd_loop, hlen_loop⟩ :=
    hloop 3 (by decide) s1 hs1_live hs1_mem hs1_rip' (hs1_df.trans hs0_df)
      hs1_rdi hs1_rsi (by rw [hs1_rcx]) hs1_rsp
  have hobs0 : observe s0 (((s0.rip, ci0) :: tr_loop).map Prod.snd) =
      (s0, ci0) :: observe s1 (tr_loop.map Prod.snd) := by
    simp [observe, ← hs1_eq]
  refine ⟨fc, (s0.rip, ci0) :: tr_loop, .step hs0_live hf0 (hs1_eq ▸ hrun_loop), ?_, hfc_l, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [closes, isReturn, isCall] using hcl_loop
  · intro y hy
    rw [hobs0, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · exact hstk_loop y hy
  · intro y hy
    rw [hobs0, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · exact hcall_loop y hy
  · have hacc0 : accessOf ci0 s0 = [] := rfl
    rw [hobs0]
    simp only [dataBytes, accessList, List.flatMap_cons, hacc0, List.nil_append]
    exact hwr_loop
  · have hacc0 : accessOf ci0 s0 = [] := rfl
    rw [hobs0]
    simp only [dataBytes, accessList, List.flatMap_cons, hacc0, List.nil_append]
    exact hrd_loop
  · simp [hlen_loop, Nat.add_comm]

private theorem bv_sub_56_8 (x : Val) : x - 56#64 - 8#64 = x - 64#64 := by bv_omega
private theorem bv_sub_64_add_8 (x : Val) : x - 64#64 + 8 = x - 56#64 := by bv_omega
private theorem bv_sub_56_add_56 (x : Val) : x - 56#64 + 56#64 = x := by bv_omega
private theorem bv_add_8_sub_72 (x : Val) : x + 8 - BitVec.ofNat 64 72 = x - 64#64 := by bv_omega
private theorem bv_sub_64_add_8_sub_8 (x : Val) : x - 64#64 + 8 - BitVec.ofNat 64 8 = x - 64#64 := by bv_omega

private theorem bv_add_sub_add_72 (x : Val) (j : Nat) :
    (x + BitVec.ofNat 64 j) - (x + 8 - BitVec.ofNat 64 72) = BitVec.ofNat 64 (64 + j) := by bv_omega
private theorem bv_depth_0 (x : Val) : (x + 8 - x).toNat ≤ 72 := by bv_omega
private theorem bv_depth_56 (x : Val) : (x + 8 - (x - 56#64)).toNat ≤ 72 := by bv_omega
private theorem bv_depth_64 (x : Val) : (x + 8 - (x - 64#64)).toNat ≤ 72 := by bv_omega

private theorem bv_add_sub_sub64 (x : Val) (j : Nat) : x + BitVec.ofNat 64 j - (x - 64#64) = BitVec.ofNat 64 (64 + j) := by bv_omega

/-! ## Stack & Memory Address Helpers -/

private theorem rsp_sub_56_add_off_toNat (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hle : rsp0.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 64) :
    (rsp0 - 56#64 + BitVec.ofNat 64 off).toNat = rsp0.toNat - 56 + off := by
  have h56 : (56#64 : Val) ≤ rsp0 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub : (rsp0 - 56#64).toNat = rsp0.toNat - 56 := by rw [BitVec.toNat_sub_of_le h56]; rfl
  have hoffn : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hsub, hoffn]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem rsp_sub_56_fits (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hle : rsp0.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 56) :
    Fits (rsp0 - 56#64 + BitVec.ofNat 64 off).toNat 8 := by
  unfold Fits
  rw [rsp_sub_56_add_off_toNat rsp0 hge hle off (by omega)]
  omega

private theorem val_sub_64_stackFits (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hle : rsp0.toNat + 8 ≤ 2 ^ 64) :
    8 ≤ (rsp0 - 64#64).toNat + 8 ∧ (rsp0 - 64#64).toNat + 8 ≤ 2 ^ 64 := by
  have h64 : (64#64 : Val) ≤ rsp0 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  rw [BitVec.toNat_sub_of_le h64, BitVec.toNat_ofNat]
  omega

private theorem val_sub_64_aligned (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hal : rsp0.toNat % 16 = 8) :
    (rsp0 - 64#64).toNat % 16 = 8 := by
  have h64 : (64#64 : Val) ≤ rsp0 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  rw [BitVec.toNat_sub_of_le h64, BitVec.toNat_ofNat]
  omega

private theorem caller_stack_of_callee (e : Contract.Env) (hbound : e.bound = 72) (p : Lantern.Reference.Address)
    (hst : (p - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) :
    Contract.stack e p := by
  unfold Contract.stack Contract.stackLow
  rw [hbound]
  have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 64#64 := bv_sub_64_add_8_sub_8 _
  have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72 = e.cpu.regs.get .rsp - 64#64 := by bv_omega
  rw [hlow] at hst
  rw [hlow2]
  omega

private theorem caller_stack_local (e : Contract.Env) (hbound : e.bound = 72)
    (off : Nat) (hoff : off + 8 ≤ 56) (j : Nat) (hj : j < 8) :
    Contract.stack e (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  unfold Contract.stack Contract.stackLow
  rw [hbound]
  have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72 = e.cpu.regs.get .rsp - 64#64 := by bv_omega
  have hdiff : (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) -
      (e.cpu.regs.get .rsp - 64#64) = BitVec.ofNat 64 (8 + off + j) := by bv_omega
  rw [hlow2, hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem caller_stack_callee_ret (e : Contract.Env) (hbound : e.bound = 72) (j : Nat) (hj : j < 8) :
    Contract.stack e (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
  unfold Contract.stack Contract.stackLow
  rw [hbound]
  have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72 = e.cpu.regs.get .rsp - 64#64 := by bv_omega
  rw [hlow2, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stack_not_local_slot (rsp0 : Val) (off : Nat) (hoff : off ≤ 48) (j : Nat) (hj : j < 8) :
    ¬((rsp0 - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j -
        (rsp0 - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) := by
  have hlow : rsp0 - 64#64 + 8 - BitVec.ofNat 64 8 = rsp0 - 64#64 := by bv_omega
  have hdiff : (rsp0 - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) - (rsp0 - 64#64) =
      BitVec.ofNat 64 (8 + off + j) := by bv_omega
  rw [hlow, hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem local_slots_disjoint (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hle : rsp0.toNat + 8 ≤ 2 ^ 64)
    (o1 o2 : Nat) (h1 : o1 ≤ 48) (h2 : o2 ≤ 48) (hne : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) (j : Nat) (hj : j < 8) :
    ¬Within (rsp0 - 56#64 + BitVec.ofNat 64 o2).toNat 8
      (rsp0 - 56#64 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j) := by
  unfold Within
  rw [rsp_sub_56_add_off_toNat rsp0 hge hle o2 (by omega)]
  have hpos : (rsp0 - 56#64 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 j).toNat = rsp0.toNat - 56 + o1 + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, rsp_sub_56_add_off_toNat rsp0 hge hle (o1 + j) (by omega)]
    omega
  rw [hpos]
  omega

private theorem within_writeN_stack_slot (rsp0 : Val) (hge : 64 ≤ rsp0.toNat) (hle : rsp0.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 56) (p : Lantern.Reference.Address)
    (hw : Within (rsp0 - 56#64 + BitVec.ofNat 64 off).toNat 8 p)
    (e : Contract.Env) (hrsp : e.cpu.regs.get .rsp = rsp0) (hbound72 : e.bound = 72) :
    Contract.stack e p := by
  unfold Within at hw
  rw [rsp_sub_56_add_off_toNat rsp0 hge hle off (by omega)] at hw
  unfold Contract.stack Contract.stackLow; rw [hbound72, hrsp]
  have h64 : (64#64 : Val) ≤ rsp0 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub : (rsp0 + 8 - BitVec.ofNat 64 72).toNat = rsp0.toNat - 64 := by
    rw [show rsp0 + 8 - BitVec.ofNat 64 72 = rsp0 - 64#64 by bv_omega,
      BitVec.toNat_sub_of_le h64, BitVec.toNat_ofNat]
  have hsub2 : (rsp0 + 8 - BitVec.ofNat 64 72) ≤ p := BitVec.le_def.mpr (by omega)
  rw [BitVec.toNat_sub_of_le hsub2, hsub]; omega

/-! ## Full Function Evaluation -/

private theorem val_eq_addr_toNat (x : Val) : x = addr x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [addr]

private theorem writeN_read_outside_val (mem : Mem) (v x : Val)
    (hfit : Fits x.toNat 8) (p : Val) (hnw : ¬Within x.toNat 8 p) :
    (mem.writeN x v 8).read p = mem.read p := by
  rw [val_eq_addr_toNat x]
  exact writeN_read_outside_within mem v 8 x.toNat hfit p hnw

private theorem readSize_q_writeN_disjoint (mem : Mem) (a v b : Val) (hfit : Fits a.toNat 8)
    (hdisj : ∀ j < 8, ¬Within a.toNat 8 (b + BitVec.ofNat 64 j)) :
    (mem.writeN a v 8).readSize .q b = mem.readSize .q b := by
  apply readSize_q_eq_of_agree
  intro j hj
  exact writeN_read_outside_val mem v a hfit _ (hdisj j hj)

private theorem readSize_q_writeN_disjoint_nat (mem : Mem) (a : Nat) (v b : Val) (hfit : Fits a 8)
    (hdisj : ∀ j < 8, ¬Within a 8 (b + BitVec.ofNat 64 j)) :
    (mem.writeN (addr a) v 8).readSize .q b = mem.readSize .q b := by
  apply readSize_q_eq_of_agree
  intro j hj
  exact writeN_read_outside_within mem v 8 a hfit _ (hdisj j hj)

private theorem readSize_q_writeN_self (mem : Mem) (x v : Val) (hfit : Fits x.toNat 8) :
    (mem.writeN x v 8).readSize .q x = v := by
  rw [val_eq_addr_toNat x]
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At _ (mem.writeN (addr x.toNat) v 8).read _ (fun _ => rfl) hfit]
  unfold u64At
  rw [readLE_write8 mem x.toNat v hfit]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      HoldsU64 f.mem.read a.out (if expectedValid m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_u256_lo", "lantern_u256_lo"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 72 ∧
      trace.length = 23 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
  rcases hfix with ⟨_, _, hText, hEntry, hValid, calleeBase, hD1Sign, hD2Sign, hCalleeName,
    hCalleeAuth, hCalleeDisj, hFetch, hLoaded⟩
  let disp1 := calleeBase - (e.base + 39#64)
  let disp2 := calleeBase - (e.base + 73#64)
  have hbound72 : e.bound = 72 := hbound
  have hrsp_ge : 64 ≤ (e.cpu.regs.get .rsp).toNat := by
    have hsf := hadm.stackFits; rw [hbound72] at hsf; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hadm.stackFits.2
  have hLoaded0 := hadm.loaded
  rw [hLoaded] at hLoaded0
  rcases hLoaded0 with ⟨hCallerLoad0, hCalleeLoad0⟩
  have hAgreeCaller : ∀ s i, fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s = some i →
      e.fetch s = some i := fun s i hf => hFetch ▸ fetchAt_caller_agree e.base calleeBase disp1 disp2 s i hf
  have hAgreeCallee : ∀ s i, fetchAt cBytes cInstrAt calleeBase s = some i → e.fetch s = some i :=
    fun s i hf => hFetch ▸ fetchAt_callee_agree e.base calleeBase disp1 disp2 (fun p hp =>
      hCalleeDisj p (by simpa [code, hText] using hp)) s i hf
  have hstack_no_code : ∀ p, stack e p → ¬code e p := fun p hst => (hadm.stackApart p hst).1
  have hstack_no_callee : ∀ p, stack e p → ¬((p - calleeBase).toNat < cBytes.size) :=
    fun p hst hc => (hCalleeAuth p hc).2.2 (hadm.stackPerm p hst).2
  have hrdi0 : e.cpu.regs.get .rdi = addr a.block := by
    simpa [argsList, IsValidTerminalPowBlock.argsList, sysvArgRegs] using hadm.argValues 0 (by dsimp [argsList, IsValidTerminalPowBlock.argsList]; omega)
  have hrsi0 : e.cpu.regs.get .rsi = addr a.parent := by
    simpa [argsList, IsValidTerminalPowBlock.argsList, sysvArgRegs] using hadm.argValues 1 (by dsimp [argsList, IsValidTerminalPowBlock.argsList]; omega)
  have hrdx0 : e.cpu.regs.get .rdx = addr a.config := by
    simpa [argsList, IsValidTerminalPowBlock.argsList, sysvArgRegs] using hadm.argValues 2 (by dsimp [argsList, IsValidTerminalPowBlock.argsList]; omega)
  have hrcx0 : e.cpu.regs.get .rcx = addr a.out := by
    simpa [argsList, IsValidTerminalPowBlock.argsList, sysvArgRegs] using hadm.argValues 3 (by dsimp [argsList, IsValidTerminalPowBlock.argsList]; omega)
  have fetch_caller : ∀ (s : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 disp2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off → instrAt disp1 disp2 off = some ins → off + ins.len ≤ 93 →
      e.fetch s = some ins := by
    intro s off ins hld hrip hins hoff
    exact hAgreeCaller s ins (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s off ins
      hld hrip hins (by rw [linkedBytes_size]; exact hoff))
  have hPreserveLoad : ∀ (mem : Mem), (∀ p, ¬stack e p → mem.read p = m p) →
      bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧ bytesLoaded cBytes calleeBase mem := by
    intro mem hagree
    refine ⟨⟨hCallerLoad0.1, fun k => ⟨(hCallerLoad0.2 k).1, ?_⟩⟩, ⟨hCalleeLoad0.1, fun k => ⟨(hCalleeLoad0.2 k).1, ?_⟩⟩⟩
    · have hklt : k.val < 93 := (linkedBytes_size disp1 disp2) ▸ k.isLt
      rw [hagree _ (fun hst => hstack_no_code _ hst (by
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hText, bytes0_size]
        exact hklt)), ← hadm.memory]
      exact (hCallerLoad0.2 k).2
    · have hklt : k.val < 32 := cBytes_size ▸ k.isLt
      rw [hagree _ (fun hst => hstack_no_callee _ hst (by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        exact k.isLt)), ← hadm.memory]
      exact (hCalleeLoad0.2 k).2
  have hmem_pre : ∀ (mem : Mem),
      (∀ p, ¬stack e p → mem.read p = m p) →
      ∀ (off : Nat) (hoff : off + 8 ≤ 56) (v : Val) (p : Lantern.Reference.Address),
      ¬stack e p → (mem.writeN (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) v 8).read p = m p := by
    intro mem hpre off hoff v p hnst
    have heq_addr : e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off =
        addr (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off).toNat := by
      apply BitVec.eq_of_toNat_eq; simp [addr]
    rw [heq_addr, writeN_read_outside_within mem v 8 _ (rsp_sub_56_fits _ hrsp_ge hrsp_le off hoff) p (fun hw =>
      hnst (within_writeN_stack_slot _ hrsp_ge hrsp_le off hoff p hw e rfl hbound72))]
    exact hpre p hnst
  have hfit_s0  : Fits (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 0).toNat 8  := rsp_sub_56_fits _ hrsp_ge hrsp_le 0 (by decide)
  have hfit_s8  : Fits (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 8).toNat 8  := rsp_sub_56_fits _ hrsp_ge hrsp_le 8 (by decide)
  have hfit_s16 : Fits (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 16).toNat 8 := rsp_sub_56_fits _ hrsp_ge hrsp_le 16 (by decide)
  have hfit_s24 : Fits (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 24).toNat 8 := rsp_sub_56_fits _ hrsp_ge hrsp_le 24 (by decide)
  have hfit_s32 : Fits (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 32).toNat 8 := rsp_sub_56_fits _ hrsp_ge hrsp_le 32 (by decide)
  have hfit_C : Fits (e.cpu.regs.get .rsp - 64#64).toNat 8 := by
    have h64 : (64#64 : Val) ≤ e.cpu.regs.get .rsp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    unfold Fits; rw [BitVec.toNat_sub_of_le h64, BitVec.toNat_ofNat]; omega
  -- Step 0..7
  have hf0 := fetch_caller e.cpu 0 i0 hCallerLoad0 (by simpa [hEntry] using hadm.pc) rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_rsp, hs1_other⟩ := step_sub_rsp_56 e.cpu hadm.live
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip hs1_df hs1_rsp hs1_other
  have hs1_rip' : s1.rip = e.base + 4#64 := by rw [hs1_rip, hadm.pc, hEntry, BitVec.add_zero]
  have hmem_s1 : ∀ p, ¬stack e p → s1.mem.read p = m p := fun p _ => by rw [hs1_mem]; exact hadm.memory p
  have hf1 := fetch_caller s1 4 i4 (hPreserveLoad s1.mem hmem_s1).1 hs1_rip' rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_regs⟩ := step_mov_store_rsp s1 s2 0#64 .rdi 4 hs1_live hs2_eq
  have hs2_rip' : s2.rip = e.base + 8#64 := by rw [hs2_rip, hs1_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s2 : ∀ p, ¬stack e p → s2.mem.read p = m p := by
    rw [hs2_mem, hs1_rsp]
    exact hmem_pre s1.mem hmem_s1 0 (by decide) _
  have hf2 := fetch_caller s2 8 i8 (hPreserveLoad s2.mem hmem_s2).1 hs2_rip' rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_regs⟩ := step_mov_store_rsp s2 s3 8#64 .rsi 5 hs2_live hs3_eq
  have hs3_rip' : s3.rip = e.base + 13#64 := by rw [hs3_rip, hs2_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s3 : ∀ p, ¬stack e p → s3.mem.read p = m p := by
    rw [hs3_mem, hs2_regs, hs1_rsp]; exact hmem_pre s2.mem hmem_s2 8 (by decide) _
  have hf3 := fetch_caller s3 13 i13 (hPreserveLoad s3.mem hmem_s3).1 hs3_rip' rfl (by decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_regs⟩ := step_mov_store_rsp s3 s4 16#64 .rdx 5 hs3_live hs4_eq
  have hs4_rip' : s4.rip = e.base + 18#64 := by rw [hs4_rip, hs3_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s4 : ∀ p, ¬stack e p → s4.mem.read p = m p := by
    rw [hs4_mem, hs3_regs, hs2_regs, hs1_rsp]; exact hmem_pre s3.mem hmem_s3 16 (by decide) _
  have hf4 := fetch_caller s4 18 i18 (hPreserveLoad s4.mem hmem_s4).1 hs4_rip' rfl (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i18 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, hs5_regs⟩ := step_mov_store_rsp s4 s5 24#64 .rcx 5 hs4_live hs5_eq
  have hs5_rip' : s5.rip = e.base + 23#64 := by rw [hs5_rip, hs4_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s5 : ∀ p, ¬stack e p → s5.mem.read p = m p := by
    rw [hs5_mem, hs4_regs, hs3_regs, hs2_regs, hs1_rsp]; exact hmem_pre s4.mem hmem_s4 24 (by decide) _
  have hf5 := fetch_caller s5 23 i23 (hPreserveLoad s5.mem hmem_s5).1 hs5_rip' rfl (by decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_rdi, hs6_other⟩ := step_add_reg_imm s5 s6 .rdi 64#64 4 hs5_live hs6_eq
  have hs6_rip' : s6.rip = e.base + 27#64 := by rw [hs6_rip, hs5_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s6 : ∀ p, ¬stack e p → s6.mem.read p = m p := fun p h => by rw [hs6_mem]; exact hmem_s5 p h
  have hf6 := fetch_caller s6 27 i27 (hPreserveLoad s6.mem hmem_s6).1 hs6_rip' rfl (by decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i27 s6 := ⟨_, rfl⟩
  obtain ⟨hs7_live, hs7_mem, hs7_rip, hs7_df, hs7_rsi, hs7_other⟩ := step_lea_rsi_rdx_952 s6 hs6_live
  rw [← hs7_eq] at hs7_live hs7_mem hs7_rip hs7_df hs7_rsi hs7_other
  have hs7_rip' : s7.rip = e.base + 34#64 := by rw [hs7_rip, hs6_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s7 : ∀ p, ¬stack e p → s7.mem.read p = m p := fun p h => by rw [hs7_mem]; exact hmem_s6 p h
  have hcanonCallee : canonical calleeBase = true := by
    simpa using bytesLoaded_canonical_at hCalleeLoad0 0 (by rw [cBytes_size]; omega)
  have hf7 := fetch_caller s7 34 (i34 disp1) (hPreserveLoad s7.mem hmem_s7).1 hs7_rip' rfl (by show 34 + 5 ≤ 93; decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step (i34 disp1) s7 := ⟨_, rfl⟩
  have hcanon1 : canonical (s7.rip + 5#64 + disp1) = true := by
    rw [hs7_rip', add_val2 e.base 34#64 5#64 39#64 (by decide)]
    dsimp only [disp1]; rw [BitVec.add_comm, BitVec.sub_add_cancel]; exact hcanonCallee
  obtain ⟨hs8_live, hs8_mem, hs8_rip, hs8_df, hs8_rsp, hs8_other⟩ := step_call_rel s7 s8 disp1 hs7_live hcanon1 hs8_eq
  have hs8_rip' : s8.rip = calleeBase := by
    rw [hs8_rip, hs7_rip', add_val2 e.base 34#64 5#64 39#64 (by decide)]
    dsimp only [disp1]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hs7_rsp' : s7.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hs7_other .rsp (by decide), hs6_other .rsp (by decide), hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_rsp]
  have hs8_rsp' : s8.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hs8_rsp, hs7_rsp', bv_sub_56_8]
  have hmem_s8 : ∀ p, ¬stack e p → s8.mem.read p = m p := by
    rw [hs8_mem, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    intro p hnst
    rw [writeN_read_outside_val _ _ _ hfit_C p (fun hw => hnst (by
      unfold Within at hw; unfold Contract.stack Contract.stackLow; rw [hbound72]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72 = e.cpu.regs.get .rsp - 64#64 := bv_add_8_sub_72 _
      rw [hlow]
      have hle' : e.cpu.regs.get .rsp - 64#64 ≤ p := BitVec.le_def.mpr hw.1
      rw [BitVec.toNat_sub_of_le hle']; omega))]
    exact hmem_s7 p hnst
  have hs8_rdi : s8.regs.get .rdi = addr (a.block + powBlockTotalDifficultyOffset) := by
    rw [hs8_other .rdi (by decide), hs7_other .rdi (by decide), hs6_rdi, hs5_regs, hs4_regs, hs3_regs, hs2_regs,
      hs1_other .rdi (by decide), hrdi0]
    have hfit := hent.2.1; unfold Fits powBlockBytes at hfit
    exact addr_add_nat a.block 64 (by omega)
  have hs8_rsi : s8.regs.get .rsi = addr (a.config + terminalTotalDifficultyOffset) := by
    rw [hs8_other .rsi (by decide), hs7_rsi, hs6_other .rdx (by decide), hs5_regs, hs4_regs, hs3_regs, hs2_regs,
      hs1_other .rdx (by decide), hrdx0]
    have hfit := hent.2.2.2.2.2.1; unfold Fits configSize at hfit
    exact addr_add_nat a.config 952 (by omega)
  have hs8_df' : s8.flags.df = false := by
    rw [hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df]; exact hadm.direction
  have hs8_retAddr : s8.mem.readSize .q (s8.regs.get .rsp) = e.base + 39#64 := by
    rw [hs8_mem, hs8_rsp, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_self _ _ _ hfit_C, hs7_rip']; exact add_val2 e.base 34#64 5#64 39#64 (by decide)
  have hcanonRet1 : canonical (s8.mem.readSize .q (s8.regs.get .rsp)) = true := by
    rw [hs8_retAddr]
    simpa [show (39#64 : Val) = BitVec.ofNat 64 39 from rfl] using bytesLoaded_canonical_at hCallerLoad0 39 (by rw [linkedBytes_size]; omega)
  have hnwC_slot : ∀ (off : Nat), off ≤ 48 → ∀ j < 8,
      ¬Within (e.cpu.regs.get .rsp - 64#64).toNat 8 (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hoff j hj hw
    have hsub : ((e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) -
        (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
      unfold Within at hw
      have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 64#64 := bv_sub_64_add_8_sub_8 _
      rw [hlow]
      have hle' : e.cpu.regs.get .rsp - 64#64 ≤ (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
        BitVec.le_def.mpr hw.1
      rw [BitVec.toNat_sub_of_le hle']; omega
    exact stack_not_local_slot (e.cpu.regs.get .rsp) off hoff j hj hsub
  have hs8_slot8 : s8.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + 8#64) = addr a.parent := by
    rw [hs8_mem, hs7_mem, hs6_mem, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [readSize_q_writeN_disjoint _ _ _ _ hfit_C (hnwC_slot 8 (by decide))]
    rw [hs5_mem, hs4_regs, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s24
      (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 8 24 (by decide) (by decide) (by decide) j hj)]
    rw [hs4_mem, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s16
      (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 8 16 (by decide) (by decide) (by decide) j hj)]
    rw [hs3_mem, hs2_regs, hs1_rsp, readSize_q_writeN_self _ _ _ hfit_s8, hs1_other .rsi (by decide)]; exact hrsi0
  have hs8_slot16 : s8.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + 16#64) = addr a.config := by
    rw [hs8_mem, hs7_mem, hs6_mem, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [readSize_q_writeN_disjoint _ _ _ _ hfit_C (hnwC_slot 16 (by decide))]
    rw [hs5_mem, hs4_regs, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s24
      (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 16 24 (by decide) (by decide) (by decide) j hj)]
    rw [hs4_mem, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_self _ _ _ hfit_s16,
      hs1_other .rdx (by decide)]; exact hrdx0
  have hs8_slot24 : s8.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + 24#64) = addr a.out := by
    rw [hs8_mem, hs7_mem, hs6_mem, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [readSize_q_writeN_disjoint _ _ _ _ hfit_C (hnwC_slot 24 (by decide))]
    rw [hs5_mem, hs4_regs, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_self _ _ _ hfit_s24,
      hs1_other .rcx (by decide)]; exact hrcx0
  have hnwC_ret : ∀ j < 8, ¬Within (e.cpu.regs.get .rsp - 64#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw; unfold Within at hw
    have h64 : (64#64 : Val) ≤ e.cpu.regs.get .rsp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h64, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
    omega
  have hnwL_ret : ∀ (off : Nat), off + 8 ≤ 56 → ∀ j < 8,
      ¬Within (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro off hoff j hj hw; unfold Within at hw
    rw [rsp_sub_56_add_off_toNat _ hrsp_ge hrsp_le off (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
    omega
  have hs8_retCaller : s8.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs8_mem, hs7_mem, hs6_mem, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [readSize_q_writeN_disjoint _ _ _ _ hfit_C hnwC_ret]
    rw [hs5_mem, hs4_regs, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s24 (hnwL_ret 24 (by decide))]
    rw [hs4_mem, hs3_regs, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s16 (hnwL_ret 16 (by decide))]
    rw [hs3_mem, hs2_regs, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s8 (hnwL_ret 8 (by decide))]
    rw [hs2_mem, hs1_mem, hs1_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s0 (hnwL_ret 0 (by decide))]
  -- Call 1: lantern_u256_lo(block + 64, config + 952)
  let cArgs1 : U256Lo.Args := blockU256Args a
  have hc1Ent : U256Lo.spec.entry s8.mem.read cArgs1 := by simpa [U256Lo.spec, U256Lo.entry] using @blockU256Args_entry m a hent
  let eC1 : Env :=
    { base := calleeBase
      textSize := cBytes.size
      fetch := fetchAt cBytes cInstrAt calleeBase
      loaded := bytesLoaded cBytes calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s8
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hc1Adm : Lantern.X86_64.lantern_u256_lo.machine.admissible eC1 s8.mem.read cArgs1 := by
    refine ⟨⟨⟨none, .mainnet, some .bellatrix, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := (hPreserveLoad s8.mem hmem_s8).2
        live := hs8_live
        pc := by simpa [eC1] using hs8_rip'
        memory := fun _ => rfl
        argCount := by simp [U256Lo.argsList]
        argFit := fun x hx => by
          have h1 := hc1Ent.2.1; have h2 := hc1Ent.2.2.2
          dsimp only [cArgs1, blockU256Args] at h1 h2
          unfold Fits at h1 h2
          simp only [cArgs1, blockU256Args, U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := fun i hi => by
          match i with
          | 0 => simpa [eC1, cArgs1, blockU256Args, powBlockTotalDifficultyOffset, U256Lo.argsList, sysvArgRegs] using hs8_rdi
          | 1 => simpa [eC1, cArgs1, blockU256Args, terminalTotalDifficultyOffset, U256Lo.argsList, sysvArgRegs] using hs8_rsi
          | _ + 2 => change _ < 2 at hi; omega
        direction := hs8_df'
        aligned := by rw [hs8_rsp']; exact val_sub_64_aligned _ hrsp_ge hadm.aligned
        stackFits := by rw [hs8_rsp']; exact val_sub_64_stackFits _ hrsp_ge hrsp_le
        returnCanonical := hcanonRet1
        stackApart := fun p hp => by
          have hp' : stack e p := caller_stack_of_callee e hbound72 p (by simpa [eC1, Contract.stack, Contract.stackLow, hs8_rsp'] using hp)
          refine ⟨hstack_no_callee p hp', fun hr => ?_, fun hf => hf⟩
          exact (hadm.stackApart p hp').2.1 (@blockU256Args_readable m a hent p (by simpa [U256Lo.spec, U256Lo.readable, cArgs1] using hr))
        dataApart := fun p hp => False.elim hp
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => hadm.stackPerm p (caller_stack_of_callee e hbound72 p (by simpa [eC1, Contract.stack, Contract.stackLow, hs8_rsp'] using hp))
        readPerm := fun p hp => hadm.readPerm p (@blockU256Args_readable m a hent p (by simpa [U256Lo.spec, U256Lo.readable, cArgs1] using hp))
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.X86_64.lantern_u256_lo.equal eC1 s8.mem.read cArgs1 hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  obtain ⟨fc1', trC1', hrunC1', hclC1', hfc1_live', hstkC1', hcallC1', hwrC1', hrdC1', hlenC1'⟩ :=
    eval_u256_obs e calleeBase s8.mem.read cArgs1 hc1Ent (hPreserveLoad s8.mem hmem_s8).2
      hs8_live hs8_rip' hs8_df' hs8_rdi hs8_rsi (fun _ _ => rfl) hcanonRet1
      (fun j hj => by rw [hs8_rsp']; exact caller_stack_callee_ret e hbound72 j hj)
  obtain ⟨htrC1_eq, hfc1_eq⟩ := closes_unique hrunC1' hclC1' hrunC1 hclC1
  rw [htrC1_eq] at hrunC1' hclC1' hstkC1' hcallC1' hwrC1' hrdC1' hlenC1'
  rw [hfc1_eq] at hrunC1' hfc1_live'
  have hb1_agree : U256Lo.u256Lo s8.mem.read cArgs1 = U256Lo.u256Lo m (blockU256Args a) := by
    have ha_eq : U256Lo.u256At s8.mem.read (blockU256Args a).a = U256Lo.u256At m (blockU256Args a).a :=
      u256At_eq_of_agree hc1Ent.2.1 fun q hq =>
        hmem_s8 q (fun hst => (hadm.stackApart q hst).2.1 (@blockU256Args_readable m a hent q (Or.inl hq)))
    have hc_eq : U256Lo.u256At s8.mem.read (blockU256Args a).b = U256Lo.u256At m (blockU256Args a).b :=
      u256At_eq_of_agree hc1Ent.2.2.2 fun q hq =>
        hmem_s8 q (fun hst => (hadm.stackApart q hst).2.1 (@blockU256Args_readable m a hent q (Or.inr hq)))
    unfold U256Lo.u256Lo
    change decide (U256Lo.u256At s8.mem.read (blockU256Args a).a < U256Lo.u256At s8.mem.read (blockU256Args a).b) =
      decide (U256Lo.u256At m (blockU256Args a).a < U256Lo.u256At m (blockU256Args a).b)
    rw [ha_eq, hc_eq]
  have hfc1_rax_val : fc1.regs.get .rax = if U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64 := by
    have hr : (fc1.regs.get .rax).toNat = if U256Lo.u256Lo m (blockU256Args a) then 1 else 0 := by
      simpa [project, hb1_agree] using hGC1.result.2
    apply BitVec.eq_of_toNat_eq
    cases hb : U256Lo.u256Lo m (blockU256Args a)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact hr
    · simp only [hb, ↓reduceIte] at hr ⊢; exact hr
  have hfc1_rip : fc1.rip = e.base + 39#64 := by
    have h1 := hRetC1.1; change fc1.rip = s8.mem.readSize .q (s8.regs.get .rsp) at h1
    rw [h1, hs8_retAddr]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    have h1 := hRetC1.2.1; change fc1.regs.get .rsp = s8.regs.get .rsp + 8 at h1
    rw [h1, hs8_rsp', bv_sub_64_add_8]
  have hfc1_saved : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rdi : g ≠ .rdi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC1.2.2.1 g hg; change fc1.regs.get g = s8.regs.get g at h1
    rw [h1, hs8_other g hne_rsp, hs7_other g hne_rsi, hs6_other g hne_rdi, hs5_regs, hs4_regs, hs3_regs, hs2_regs,
      hs1_other g hne_rsp]
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_mem_outside : ∀ p, ¬stack eC1 p → fc1.mem.read p = s8.mem.read p :=
    fun p hnst => hGC1.unchanged p (fun h => h) (fun h => h) hnst
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read p = m p :=
    fun p hnst => (hfc1_mem_outside p (fun h => hnst (caller_stack_of_callee e hbound72 p (by
      simpa [eC1, Contract.stack, Contract.stackLow, hs8_rsp'] using h)))).trans (hmem_s8 p hnst)
  have hfc1_readSize_local : ∀ (off : Nat), off ≤ 48 →
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) =
      s8.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    apply readSize_q_eq_of_agree
    intro j hj
    exact hfc1_mem_outside _ (by
      simpa [eC1, Contract.stack, Contract.stackLow, hs8_rsp'] using
        stack_not_local_slot (e.cpu.regs.get .rsp) off hoff j hj)
  have hfc1_retCaller : fc1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hagree : ∀ j < 8, fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        s8.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; apply hfc1_mem_outside
      intro hst; change Contract.stack eC1 _ at hst
      unfold Contract.stack Contract.stackLow at hst; dsimp only [eC1] at hst; rw [hs8_rsp'] at hst
      have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 64#64 := bv_sub_64_add_8_sub_8 _
      have hdiff : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 64#64) =
          BitVec.ofNat 64 (64 + j) := bv_add_sub_sub64 _ j
      rw [hlow, hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst; omega
    exact (readSize_q_eq_of_agree hagree).trans hs8_retCaller
  -- Steps 8..14
  have hf8 := fetch_caller fc1 39 i39 (hPreserveLoad fc1.mem hfc1_mem_noStack).1 hfc1_rip rfl (by decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i39 fc1 := ⟨_, rfl⟩
  obtain ⟨hs9_live, hs9_mem, hs9_rip, hs9_df, hs9_rax, hs9_other⟩ := step_xor_eax_1 fc1 hfc1_live'
  rw [← hs9_eq] at hs9_live hs9_mem hs9_rip hs9_df hs9_rax hs9_other
  have hs9_rip' : s9.rip = e.base + 42#64 := by rw [hs9_rip, hfc1_rip]; exact add_val2 e.base _ _ _ (by decide)
  have hs9_rax' : s9.regs.get .rax = if !U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64 := by
    rw [hs9_rax, xor_d_1_of_01 fc1 (by
      cases hb : U256Lo.u256Lo m (blockU256Args a) <;> simp [hfc1_rax_val, hb])]
    cases hb : U256Lo.u256Lo m (blockU256Args a) <;> simp [hfc1_rax_val, hb]
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 :=
    (hs9_other .rsp (by decide)).trans hfc1_rsp
  have hmem_s9 : ∀ p, ¬stack e p → s9.mem.read p = m p := fun p h => by rw [hs9_mem]; exact hfc1_mem_noStack p h
  have hf9 := fetch_caller s9 42 i42 (hPreserveLoad s9.mem hmem_s9).1 hs9_rip' rfl (by decide)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step i42 s9 := ⟨_, rfl⟩
  obtain ⟨hs10_live, hs10_mem, hs10_rip, hs10_df, hs10_regs⟩ := step_mov_store_rsp s9 s10 32#64 .rax 5 hs9_live hs10_eq
  have hs10_rip' : s10.rip = e.base + 47#64 := by rw [hs10_rip, hs9_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s10 : ∀ p, ¬stack e p → s10.mem.read p = m p := by
    rw [hs10_mem, hs9_rsp]; exact hmem_pre s9.mem hmem_s9 32 (by decide) (s9.regs.get .rax)
  have hf10 := fetch_caller s10 47 i47 (hPreserveLoad s10.mem hmem_s10).1 hs10_rip' rfl (by decide)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step i47 s10 := ⟨_, rfl⟩
  obtain ⟨hs11_live, hs11_mem, hs11_rip, hs11_df, hs11_rdi, hs11_other⟩ := step_mov_load_rsp s10 s11 .rdi 8#64 5 hs10_live hs11_eq
  have hs11_rip' : s11.rip = e.base + 52#64 := by rw [hs11_rip, hs10_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s11 : ∀ p, ¬stack e p → s11.mem.read p = m p := fun p h => by rw [hs11_mem]; exact hmem_s10 p h
  have hs11_rdi' : s11.regs.get .rdi = addr a.parent := by
    rw [hs11_rdi, hs10_mem, hs10_regs, hs9_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s32
      (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 8 32 (by decide) (by decide) (by decide) j hj),
      hs9_mem, hfc1_readSize_local 8 (by decide)]
    exact hs8_slot8
  have hf11 := fetch_caller s11 52 i52 (hPreserveLoad s11.mem hmem_s11).1 hs11_rip' rfl (by decide)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i52 s11 := ⟨_, rfl⟩
  obtain ⟨hs12_live, hs12_mem, hs12_rip, hs12_df, hs12_rdi, hs12_other⟩ := step_add_reg_imm s11 s12 .rdi 64#64 4 hs11_live hs12_eq
  have hs12_rip' : s12.rip = e.base + 56#64 := by rw [hs12_rip, hs11_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s12 : ∀ p, ¬stack e p → s12.mem.read p = m p := fun p h => by rw [hs12_mem]; exact hmem_s11 p h
  have hf12 := fetch_caller s12 56 i56 (hPreserveLoad s12.mem hmem_s12).1 hs12_rip' rfl (by decide)
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i56 s12 := ⟨_, rfl⟩
  obtain ⟨hs13_live, hs13_mem, hs13_rip, hs13_df, hs13_rsi, hs13_other⟩ := step_mov_load_rsp s12 s13 .rsi 16#64 5 hs12_live hs13_eq
  have hs13_rip' : s13.rip = e.base + 61#64 := by rw [hs13_rip, hs12_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s13 : ∀ p, ¬stack e p → s13.mem.read p = m p := fun p h => by rw [hs13_mem]; exact hmem_s12 p h
  have hs13_rsi' : s13.regs.get .rsi = addr a.config := by
    rw [hs13_rsi, hs12_mem, hs11_mem, hs10_mem, hs12_other .rsp (by decide), hs11_other .rsp (by decide),
      hs10_regs, hs9_rsp,
      readSize_q_writeN_disjoint s9.mem (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 32)
        (s9.regs.get .rax) (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 16) hfit_s32
        (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 16 32 (by decide) (by decide) (by decide) j hj),
      hs9_mem, hfc1_readSize_local 16 (by decide)]
    exact hs8_slot16
  have hf13 := fetch_caller s13 61 i61 (hPreserveLoad s13.mem hmem_s13).1 hs13_rip' rfl (by decide)
  obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = X86.step i61 s13 := ⟨_, rfl⟩
  obtain ⟨hs14_live, hs14_mem, hs14_rip, hs14_df, hs14_rsi, hs14_other⟩ :=
    step_add_reg_imm s13 s14 .rsi 0x3b8#64 7 hs13_live hs14_eq
  have hs14_rip' : s14.rip = e.base + 68#64 := by rw [hs14_rip, hs13_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hmem_s14 : ∀ p, ¬stack e p → s14.mem.read p = m p := fun p h => by rw [hs14_mem]; exact hmem_s13 p h
  have hf14 := fetch_caller s14 68 (i68 disp2) (hPreserveLoad s14.mem hmem_s14).1 hs14_rip' rfl (by show 68 + 5 ≤ 93; decide)
  obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = X86.step (i68 disp2) s14 := ⟨_, rfl⟩
  have hcanon2 : canonical (s14.rip + 5#64 + disp2) = true := by
    rw [hs14_rip', add_val2 e.base 68#64 5#64 73#64 (by decide)]
    dsimp only [disp2]; rw [BitVec.add_comm, BitVec.sub_add_cancel]; exact hcanonCallee
  obtain ⟨hs15_live, hs15_mem, hs15_rip, hs15_df, hs15_rsp, hs15_other⟩ := step_call_rel s14 s15 disp2 hs14_live hcanon2 hs15_eq
  have hs15_rip' : s15.rip = calleeBase := by
    rw [hs15_rip, hs14_rip', add_val2 e.base 68#64 5#64 73#64 (by decide)]
    dsimp only [disp2]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hs14_rsp' : s14.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hs14_other .rsp (by decide), hs13_other .rsp (by decide), hs12_other .rsp (by decide),
      hs11_other .rsp (by decide), hs10_regs, hs9_rsp]
  have hs15_rsp' : s15.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hs15_rsp, hs14_rsp', bv_sub_56_8]
  have hmem_s15 : ∀ p, ¬stack e p → s15.mem.read p = m p := by
    rw [hs15_mem, hs14_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    intro p hnst
    rw [writeN_read_outside_val _ _ _ hfit_C p (fun hw => hnst (by
      unfold Within at hw; unfold Contract.stack Contract.stackLow; rw [hbound72]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72 = e.cpu.regs.get .rsp - 64#64 := bv_add_8_sub_72 _
      rw [hlow]
      have hle' : e.cpu.regs.get .rsp - 64#64 ≤ p := BitVec.le_def.mpr hw.1
      rw [BitVec.toNat_sub_of_le hle']; omega))]
    exact hmem_s14 p hnst
  have hs15_rdi : s15.regs.get .rdi = addr (a.parent + powBlockTotalDifficultyOffset) := by
    rw [hs15_other .rdi (by decide), hs14_other .rdi (by decide), hs13_other .rdi (by decide),
      hs12_rdi, hs11_rdi']
    have hfit := hent.2.2.2.1; unfold Fits powBlockBytes at hfit
    exact addr_add_nat a.parent 64 (by omega)
  have hs15_rsi : s15.regs.get .rsi = addr (a.config + terminalTotalDifficultyOffset) := by
    rw [hs15_other .rsi (by decide), hs14_rsi, hs13_rsi']
    have hfit := hent.2.2.2.2.2.1; unfold Fits configSize at hfit
    exact addr_add_nat a.config 952 (by omega)
  have hs15_df' : s15.flags.df = false := by
    rw [hs15_df, hs14_df, hs13_df, hs12_df, hs11_df, hs10_df, hs9_df]; exact hfc1_df
  have hs15_retAddr : s15.mem.readSize .q (s15.regs.get .rsp) = e.base + 73#64 := by
    rw [hs15_mem, hs15_rsp, hs14_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_self _ _ _ hfit_C, hs14_rip']; exact add_val2 e.base 68#64 5#64 73#64 (by decide)
  have hcanonRet2 : canonical (s15.mem.readSize .q (s15.regs.get .rsp)) = true := by
    rw [hs15_retAddr]
    simpa [show (73#64 : Val) = BitVec.ofNat 64 73 from rfl] using bytesLoaded_canonical_at hCallerLoad0 73 (by rw [linkedBytes_size]; omega)
  have hs15_slot24 : s15.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + 24#64) = addr a.out := by
    rw [hs15_mem, hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs14_rsp',
      bv_sub_56_8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_disjoint _ _ _ _ hfit_C (hnwC_slot 24 (by decide)),
      hs10_mem, hs9_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s32
        (fun j hj => local_slots_disjoint _ hrsp_ge hrsp_le 24 32 (by decide) (by decide) (by decide) j hj),
      hs9_mem, hfc1_readSize_local 24 (by decide)]
    exact hs8_slot24
  have hs15_slot32 : s15.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + 32#64) =
      (if !U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64) := by
    rw [hs15_mem, hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs14_rsp',
      bv_sub_56_8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_disjoint _ _ _ _ hfit_C (hnwC_slot 32 (by decide)),
      hs10_mem, hs9_rsp, readSize_q_writeN_self _ _ _ hfit_s32, hs9_rax']
  have hs15_retCaller : s15.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs15_mem, hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs14_rsp',
      bv_sub_56_8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_disjoint _ _ _ _ hfit_C hnwC_ret,
      hs10_mem, hs9_rsp, readSize_q_writeN_disjoint _ _ _ _ hfit_s32 (hnwL_ret 32 (by decide)),
      hs9_mem]
    exact hfc1_retCaller
  -- Call 2: lantern_u256_lo(parent + 64, config + 952)
  let cArgs2 : U256Lo.Args := parentU256Args a
  have hc2Ent : U256Lo.spec.entry s15.mem.read cArgs2 := by simpa [U256Lo.spec, U256Lo.entry] using @parentU256Args_entry m a hent
  let eC2 : Env :=
    { base := calleeBase
      textSize := cBytes.size
      fetch := fetchAt cBytes cInstrAt calleeBase
      loaded := bytesLoaded cBytes calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s15
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hc2Adm : Lantern.X86_64.lantern_u256_lo.machine.admissible eC2 s15.mem.read cArgs2 := by
    refine ⟨⟨⟨none, .mainnet, some .bellatrix, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := (hPreserveLoad s15.mem hmem_s15).2
        live := hs15_live
        pc := by simpa [eC2] using hs15_rip'
        memory := fun _ => rfl
        argCount := by simp [U256Lo.argsList]
        argFit := fun x hx => by
          have h1 := hc2Ent.2.1; have h2 := hc2Ent.2.2.2
          dsimp only [cArgs2, parentU256Args] at h1 h2
          unfold Fits at h1 h2
          simp only [cArgs2, parentU256Args, U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := fun i hi => by
          match i with
          | 0 => simpa [eC2, cArgs2, parentU256Args, powBlockTotalDifficultyOffset, U256Lo.argsList, sysvArgRegs] using hs15_rdi
          | 1 => simpa [eC2, cArgs2, parentU256Args, terminalTotalDifficultyOffset, U256Lo.argsList, sysvArgRegs] using hs15_rsi
          | _ + 2 => change _ < 2 at hi; omega
        direction := hs15_df'
        aligned := by rw [hs15_rsp']; exact val_sub_64_aligned _ hrsp_ge hadm.aligned
        stackFits := by rw [hs15_rsp']; exact val_sub_64_stackFits _ hrsp_ge hrsp_le
        returnCanonical := hcanonRet2
        stackApart := fun p hp => by
          have hp' : stack e p := caller_stack_of_callee e hbound72 p (by simpa [eC2, Contract.stack, Contract.stackLow, hs15_rsp'] using hp)
          refine ⟨hstack_no_callee p hp', fun hr => ?_, fun hf => hf⟩
          exact (hadm.stackApart p hp').2.1 (@parentU256Args_readable m a hent p (by simpa [U256Lo.spec, U256Lo.readable, cArgs2] using hr))
        dataApart := fun p hp => False.elim hp
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => hadm.stackPerm p (caller_stack_of_callee e hbound72 p (by simpa [eC2, Contract.stack, Contract.stackLow, hs15_rsp'] using hp))
        readPerm := fun p hp => hadm.readPerm p (@parentU256Args_readable m a hent p (by simpa [U256Lo.spec, U256Lo.readable, cArgs2] using hp))
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
    Lantern.X86_64.lantern_u256_lo.equal eC2 s15.mem.read cArgs2 hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
  obtain ⟨fc2', trC2', hrunC2', hclC2', hfc2_live', hstkC2', hcallC2', hwrC2', hrdC2', hlenC2'⟩ :=
    eval_u256_obs e calleeBase s15.mem.read cArgs2 hc2Ent (hPreserveLoad s15.mem hmem_s15).2
      hs15_live hs15_rip' hs15_df' hs15_rdi hs15_rsi (fun _ _ => rfl) hcanonRet2
      (fun j hj => by rw [hs15_rsp']; exact caller_stack_callee_ret e hbound72 j hj)
  obtain ⟨htrC2_eq, hfc2_eq⟩ := closes_unique hrunC2' hclC2' hrunC2 hclC2
  rw [htrC2_eq] at hrunC2' hclC2' hstkC2' hcallC2' hwrC2' hrdC2' hlenC2'
  rw [hfc2_eq] at hrunC2' hfc2_live'
  have hb2_agree : U256Lo.u256Lo s15.mem.read cArgs2 = U256Lo.u256Lo m (parentU256Args a) := by
    have ha_eq : U256Lo.u256At s15.mem.read (parentU256Args a).a = U256Lo.u256At m (parentU256Args a).a :=
      u256At_eq_of_agree hc2Ent.2.1 fun q hq =>
        hmem_s15 q (fun hst => (hadm.stackApart q hst).2.1 (@parentU256Args_readable m a hent q (Or.inl hq)))
    have hc_eq : U256Lo.u256At s15.mem.read (parentU256Args a).b = U256Lo.u256At m (parentU256Args a).b :=
      u256At_eq_of_agree hc2Ent.2.2.2 fun q hq =>
        hmem_s15 q (fun hst => (hadm.stackApart q hst).2.1 (@parentU256Args_readable m a hent q (Or.inr hq)))
    unfold U256Lo.u256Lo
    change decide (U256Lo.u256At s15.mem.read (parentU256Args a).a < U256Lo.u256At s15.mem.read (parentU256Args a).b) =
      decide (U256Lo.u256At m (parentU256Args a).a < U256Lo.u256At m (parentU256Args a).b)
    rw [ha_eq, hc_eq]
  have hfc2_rax_val : fc2.regs.get .rax = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64 := by
    have hr : (fc2.regs.get .rax).toNat = if U256Lo.u256Lo m (parentU256Args a) then 1 else 0 := by
      simpa [project, hb2_agree] using hGC2.result.2
    apply BitVec.eq_of_toNat_eq
    cases hb : U256Lo.u256Lo m (parentU256Args a)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact hr
    · simp only [hb, ↓reduceIte] at hr ⊢; exact hr
  have hfc2_rip : fc2.rip = e.base + 73#64 := by
    have h1 := hRetC2.1; change fc2.rip = s15.mem.readSize .q (s15.regs.get .rsp) at h1
    rw [h1, hs15_retAddr]
  have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    have h1 := hRetC2.2.1; change fc2.regs.get .rsp = s15.regs.get .rsp + 8 at h1
    rw [h1, hs15_rsp', bv_sub_64_add_8]
  have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rdi : g ≠ .rdi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC2.2.2.1 g hg; change fc2.regs.get g = s15.regs.get g at h1
    rw [h1, hs15_other g hne_rsp, hs14_other g hne_rsi, hs13_other g hne_rsi, hs12_other g hne_rdi,
      hs11_other g hne_rdi, hs10_regs, hs9_other g hne_rax, hfc1_saved g hg]
  have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
  have hfc2_mem_outside : ∀ p, ¬stack eC2 p → fc2.mem.read p = s15.mem.read p :=
    fun p hnst => hGC2.unchanged p (fun h => h) (fun h => h) hnst
  have hfc2_mem_noStack : ∀ p, ¬stack e p → fc2.mem.read p = m p :=
    fun p hnst => (hfc2_mem_outside p (fun h => hnst (caller_stack_of_callee e hbound72 p (by
      simpa [eC2, Contract.stack, Contract.stackLow, hs15_rsp'] using h)))).trans (hmem_s15 p hnst)
  have hfc2_readSize_local : ∀ (off : Nat), off ≤ 48 →
      fc2.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) =
      s15.mem.readSize .q (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    apply readSize_q_eq_of_agree
    intro j hj
    exact hfc2_mem_outside _ (by
      simpa [eC2, Contract.stack, Contract.stackLow, hs15_rsp'] using
        stack_not_local_slot (e.cpu.regs.get .rsp) off hoff j hj)
  have hfc2_retCaller : fc2.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hagree : ∀ j < 8, fc2.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        s15.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; apply hfc2_mem_outside
      intro hst; change Contract.stack eC2 _ at hst
      unfold Contract.stack Contract.stackLow at hst; dsimp only [eC2] at hst; rw [hs15_rsp'] at hst
      have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 64#64 := bv_sub_64_add_8_sub_8 _
      have hdiff : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 64#64) =
          BitVec.ofNat 64 (64 + j) := bv_add_sub_sub64 _ j
      rw [hlow, hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst; omega
    exact (readSize_q_eq_of_agree hagree).trans hs15_retCaller
  -- Steps 15..20
  have hf15 := fetch_caller fc2 73 i73 (hPreserveLoad fc2.mem hfc2_mem_noStack).1 hfc2_rip rfl (by decide)
  obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = X86.step i73 fc2 := ⟨_, rfl⟩
  obtain ⟨hs16_live, hs16_mem, hs16_rip, hs16_df, hs16_rax, hs16_other⟩ := step_and_rax_rsp32 fc2 hfc2_live'
  rw [← hs16_eq] at hs16_live hs16_mem hs16_rip hs16_df hs16_rax hs16_other
  have hs16_rip' : s16.rip = e.base + 78#64 := by rw [hs16_rip, hfc2_rip]; exact add_val2 e.base _ _ _ (by decide)
  have hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := (hs16_other .rsp (by decide)).trans hfc2_rsp
  have hs16_rax' : s16.regs.get .rax = if expectedValid m a then 1#64 else 0#64 := by
    rw [hs16_rax, hfc2_rsp, hfc2_readSize_local 32 (by decide), hs15_slot32, hfc2_rax_val, expectedValid_eq_u256Lo]
    cases U256Lo.u256Lo m (blockU256Args a) <;> cases U256Lo.u256Lo m (parentU256Args a) <;> decide
  have hmem_s16 : ∀ p, ¬stack e p → s16.mem.read p = m p := fun p h => by rw [hs16_mem]; exact hfc2_mem_noStack p h
  have hf16 := fetch_caller s16 78 i78 (hPreserveLoad s16.mem hmem_s16).1 hs16_rip' rfl (by decide)
  obtain ⟨s17, hs17_eq⟩ : ∃ s17, s17 = X86.step i78 s16 := ⟨_, rfl⟩
  obtain ⟨hs17_live, hs17_mem, hs17_rip, hs17_df, hs17_rcx, hs17_other⟩ := step_mov_load_rsp s16 s17 .rcx 24#64 5 hs16_live hs17_eq
  have hs17_rip' : s17.rip = e.base + 83#64 := by rw [hs17_rip, hs16_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hs17_rcx' : s17.regs.get .rcx = addr a.out := by
    rw [hs17_rcx, hs16_mem, hs16_rsp, hfc2_readSize_local 24 (by decide)]; exact hs15_slot24
  have hmem_s17 : ∀ p, ¬stack e p → s17.mem.read p = m p := fun p h => by rw [hs17_mem]; exact hmem_s16 p h
  have hf17 := fetch_caller s17 83 i83 (hPreserveLoad s17.mem hmem_s17).1 hs17_rip' rfl (by decide)
  obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = X86.step i83 s17 := ⟨_, rfl⟩
  obtain ⟨hs18_live, hs18_mem, hs18_rip, hs18_df, hs18_regs⟩ := step_mov_store_rcx0 s17 hs17_live
  rw [← hs18_eq] at hs18_live hs18_mem hs18_rip hs18_df hs18_regs
  have hs18_rip' : s18.rip = e.base + 86#64 := by rw [hs18_rip, hs17_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.1
  have hmem_s18_unch : ∀ p, ¬Within a.out 8 p → ¬stack e p → s18.mem.read p = m p := by
    intro p hnw hnst
    rw [hs18_mem, hs17_rcx', writeN_read_outside_within s17.mem (s17.regs.get .rax) 8 a.out hfit_out p hnw]
    exact hmem_s17 p hnst
  have hPreserveOut : ∀ (mem : Mem), (∀ p, ¬Within a.out 8 p → ¬stack e p → mem.read p = m p) →
      bytesLoaded (linkedBytes disp1 disp2) e.base mem := by
    intro mem hagree
    refine ⟨hCallerLoad0.1, fun k => ⟨(hCallerLoad0.2 k).1, ?_⟩⟩
    have hklt : k.val < 93 := (linkedBytes_size disp1 disp2) ▸ k.isLt
    have hc : code e (e.base + BitVec.ofNat 64 k.val) := by
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), hText, bytes0_size]
      exact hklt
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := fun hw => hadm.dataApart _ hw hc
    have hnst : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst => hstack_no_code _ hst hc
    rw [hagree _ hnw hnst, ← hadm.memory]; exact (hCallerLoad0.2 k).2
  have hf18 := fetch_caller s18 86 i86 (hPreserveOut s18.mem hmem_s18_unch) hs18_rip' rfl (by decide)
  obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = X86.step i86 s18 := ⟨_, rfl⟩
  obtain ⟨hs19_live, hs19_mem, hs19_rip, hs19_df, hs19_rax, hs19_other⟩ := step_xor_eax_eax s18 hs18_live
  rw [← hs19_eq] at hs19_live hs19_mem hs19_rip hs19_df hs19_rax hs19_other
  have hs19_rip' : s19.rip = e.base + 88#64 := by rw [hs19_rip, hs18_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hf19 := fetch_caller s19 88 i88 (hPreserveOut s19.mem (fun p h1 h2 => hs19_mem ▸ hmem_s18_unch p h1 h2))
    hs19_rip' rfl (by decide)
  obtain ⟨s20, hs20_eq⟩ : ∃ s20, s20 = X86.step i88 s19 := ⟨_, rfl⟩
  obtain ⟨hs20_live, hs20_mem, hs20_rip, hs20_df, hs20_rsp, hs20_other⟩ := step_add_rsp_56 s19 hs19_live
  rw [← hs20_eq] at hs20_live hs20_mem hs20_rip hs20_df hs20_rsp hs20_other
  have hs20_rip' : s20.rip = e.base + 92#64 := by rw [hs20_rip, hs19_rip']; exact add_val2 e.base _ _ _ (by decide)
  have hs20_rsp' : s20.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs20_rsp, hs19_other .rsp (by decide), hs18_regs, hs17_other .rsp (by decide), hs16_rsp, bv_sub_56_add_56]
  have hs20_retCaller : s20.mem.readSize .q (s20.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs20_rsp', hs20_mem, hs19_mem, hs18_mem, hs17_rcx']
    have hnw_out : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      apply (hadm.stackApart _ _).2.2 hw
      unfold Contract.stack Contract.stackLow; rw [hbound72]
      have hdiff : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72) = BitVec.ofNat 64 (64 + j) := bv_add_sub_add_72 _ j
      rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [readSize_q_writeN_disjoint_nat _ _ _ _ hfit_out hnw_out, hs17_mem, hs16_mem]; exact hfc2_retCaller
  have hf20 := fetch_caller s20 92 i92 (hPreserveOut s20.mem (fun p h1 h2 =>
    hs20_mem ▸ hs19_mem ▸ hmem_s18_unch p h1 h2)) hs20_rip' rfl (by decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i92 s20 := ⟨_, rfl⟩
  have hcan_final : canonical (s20.mem.readSize .q (s20.regs.get .rsp)) = true := by
    rw [hs20_retCaller]; exact hadm.returnCanonical
  obtain ⟨hf_live, hf_rip, hf_rsp, hf_other, hf_mem, hf_df⟩ := step_ret_caller s20 hs20_live hcan_final
  rw [← hf_eq] at hf_live hf_rip hf_rsp hf_other hf_mem hf_df
  -- Build full Run & closes
  let pre1 : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i13),
     (s4.rip, i18), (s5.rip, i23), (s6.rip, i27)]
  let pre2 : List (Val × Instr) :=
    [(fc1.rip, i39), (s9.rip, i42), (s10.rip, i47), (s11.rip, i52),
     (s12.rip, i56), (s13.rip, i61)]
  let suf : List (Val × Instr) :=
    [(fc2.rip, i73), (s16.rip, i78), (s17.rip, i83), (s18.rip, i86),
     (s19.rip, i88), (s20.rip, i92)]
  let mid2 : List (Val × Instr) := pre2 ++ ((s14.rip, i68 disp2) :: (trC2 ++ suf))
  let trace : List (Val × Instr) := pre1 ++ ((s7.rip, i34 disp1) :: (trC1 ++ mid2))
  have hrun_suf : Run e.fetch fc2 suf f := by
    refine .step hfc2_live' hf15 ?_
    rw [← hs16_eq]; refine .step hs16_live hf16 ?_
    rw [← hs17_eq]; refine .step hs17_live hf17 ?_
    rw [← hs18_eq]; refine .step hs18_live hf18 ?_
    rw [← hs19_eq]; refine .step hs19_live hf19 ?_
    rw [← hs20_eq]; refine .step hs20_live hf20 ?_
    rw [← hf_eq]; exact .nil f
  have hrun_mid2 : Run e.fetch fc1 mid2 f := by
    refine .step hfc1_live' hf8 ?_
    rw [← hs9_eq]; refine .step hs9_live hf9 ?_
    rw [← hs10_eq]; refine .step hs10_live hf10 ?_
    rw [← hs11_eq]; refine .step hs11_live hf11 ?_
    rw [← hs12_eq]; refine .step hs12_live hf12 ?_
    rw [← hs13_eq]; refine .step hs13_live hf13 ?_
    rw [← hs14_eq]; refine .step hs14_live hf14 ?_
    rw [← hs15_eq]; exact Run.append (run_mono hAgreeCallee hrunC2') hrun_suf
  have hrun : Run e.fetch e.cpu trace f := by
    refine .step hadm.live hf0 ?_
    rw [← hs1_eq]; refine .step hs1_live hf1 ?_
    rw [← hs2_eq]; refine .step hs2_live hf2 ?_
    rw [← hs3_eq]; refine .step hs3_live hf3 ?_
    rw [← hs4_eq]; refine .step hs4_live hf4 ?_
    rw [← hs5_eq]; refine .step hs5_live hf5 ?_
    rw [← hs6_eq]; refine .step hs6_live hf6 ?_
    rw [← hs7_eq]; refine .step hs7_live hf7 ?_
    rw [← hs8_eq]; exact Run.append (run_mono hAgreeCallee hrunC1') hrun_mid2
  have hcl_suf : closes 0 suf = true := by
    simp [suf, closes, isReturn, isCall]
  have hcl_mid2 : closes 0 mid2 = true := by
    simp only [mid2, pre2, List.cons_append, closes, isReturn, isCall, i39, i42, i47, i52, i56, i61,
      Bool.false_eq_true, ↓reduceIte]
    exact closes_call_append (by rfl) hclC2' hcl_suf
  have hcl : closes 0 trace = true := by
    simp only [trace, pre1, List.cons_append, closes, isReturn, isCall, Bool.false_eq_true, ↓reduceIte]
    exact closes_call_append (by rfl) hclC1' hcl_mid2
  have hHold : HoldsU64 f.mem.read a.out (if expectedValid m a then 1 else 0) := by
    have hmem_out : f.mem.read = s18.mem.read := by rw [hf_mem, hs20_mem, hs19_mem]
    have hsl : readLE f.mem.read a.out 8 = (if expectedValid m a then 1 else 0) := by
      rw [hmem_out, hs18_mem, hs17_rcx', readLE_writeN _ _ 8 _ hfit_out (by omega),
        hs17_other .rax (by decide), hs16_rax']
      cases expectedValid m a <;> decide
    exact ⟨by cases expectedValid m a <;> decide, hsl⟩
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
    intro p hnw hnst
    rw [hf_mem, hs20_mem, hs19_mem]; exact hmem_s18_unch p hnw hnst
  have hOk : (f.regs.get .rax).toNat = Status.OK := by
    rw [hf_other .rax (by decide), hs20_other .rax (by decide), hs19_rax]; rfl
  have hRet : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs20_retCaller]
    · rw [hf_rsp, hs20_rsp']
    · intro g hg
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rcx : g ≠ .rcx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hf_other g hne_rsp, hs20_other g hne_rsp, hs19_other g hne_rax, hs18_regs, hs17_other g hne_rcx,
        hs16_other g hne_rax, hfc2_saved g hg]
    · rw [hf_df, hs20_df, hs19_df, hs18_df, hs17_df, hs16_df]; exact hfc2_df
  have hobs_pre1 : observe e.cpu (trace.map Prod.snd) =
      observe e.cpu (pre1.map Prod.snd ++ [i34 disp1]) ++
      (observe s8 (trC1.map Prod.snd) ++
       (observe (fc1 : Cpu) (pre2.map Prod.snd ++ [i68 disp2]) ++
        (observe s15 (trC2.map Prod.snd) ++ observe (fc2 : Cpu) (suf.map Prod.snd)))) := by
    have hfold1 : List.foldl (fun s i => X86.step i s) e.cpu (pre1.map Prod.snd ++ [i34 disp1]) = s8 := by
      rw [show pre1.map Prod.snd ++ [i34 disp1] = [i0, i4, i8, i13, i18, i23, i27, i34 disp1] from rfl]
      rw [List.foldl_cons, ← hs1_eq, List.foldl_cons, ← hs2_eq, List.foldl_cons, ← hs3_eq,
        List.foldl_cons, ← hs4_eq, List.foldl_cons, ← hs5_eq, List.foldl_cons, ← hs6_eq,
        List.foldl_cons, ← hs7_eq, List.foldl_cons, ← hs8_eq, List.foldl_nil]
    have hfoldC1 : List.foldl (fun s i => X86.step i s) s8 (trC1.map Prod.snd) = (fc1 : Cpu) :=
      run_foldl_eq hrunC1'
    have hfold2 : List.foldl (fun s i => X86.step i s) (fc1 : Cpu) (pre2.map Prod.snd ++ [i68 disp2]) = s15 := by
      rw [show pre2.map Prod.snd ++ [i68 disp2] = [i39, i42, i47, i52, i56, i61, i68 disp2] from rfl]
      dsimp only [List.foldl]
      rw [← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq, ← hs13_eq, ← hs14_eq, ← hs15_eq]
    have hfoldC2 : List.foldl (fun s i => X86.step i s) s15 (trC2.map Prod.snd) = (fc2 : Cpu) :=
      run_foldl_eq hrunC2'
    have htrace_eq : trace.map Prod.snd =
        (pre1.map Prod.snd ++ [i34 disp1]) ++
        (trC1.map Prod.snd ++
         ((pre2.map Prod.snd ++ [i68 disp2]) ++
          (trC2.map Prod.snd ++ suf.map Prod.snd))) := by
      simp only [trace, mid2, List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_assoc]
    have hsplitC2 : observe s15 (trC2.map Prod.snd ++ suf.map Prod.snd) =
        observe s15 (trC2.map Prod.snd) ++ observe (fc2 : Cpu) (suf.map Prod.snd) := by
      rw [observe_append, hfoldC2]
    have hsplitPre2 : observe (fc1 : Cpu) ((pre2.map Prod.snd ++ [i68 disp2]) ++
          (trC2.map Prod.snd ++ suf.map Prod.snd)) =
        observe (fc1 : Cpu) (pre2.map Prod.snd ++ [i68 disp2]) ++
          (observe s15 (trC2.map Prod.snd) ++ observe (fc2 : Cpu) (suf.map Prod.snd)) := by
      have h := observe_append (fc1 : Cpu) (pre2.map Prod.snd ++ [i68 disp2])
        (trC2.map Prod.snd ++ suf.map Prod.snd)
      rw [hfold2, hsplitC2] at h; exact h
    have hsplitC1 : observe s8 (trC1.map Prod.snd ++
          ((pre2.map Prod.snd ++ [i68 disp2]) ++ (trC2.map Prod.snd ++ suf.map Prod.snd))) =
        observe s8 (trC1.map Prod.snd) ++
          (observe (fc1 : Cpu) (pre2.map Prod.snd ++ [i68 disp2]) ++
            (observe s15 (trC2.map Prod.snd) ++ observe (fc2 : Cpu) (suf.map Prod.snd))) := by
      rw [observe_append, hfoldC1, hsplitPre2]
    have htop := observe_append e.cpu (pre1.map Prod.snd ++ [i34 disp1])
      (trC1.map Prod.snd ++ ((pre2.map Prod.snd ++ [i68 disp2]) ++ (trC2.map Prod.snd ++ suf.map Prod.snd)))
    rw [hfold1, hsplitC1] at htop
    rw [htrace_eq]; exact htop
  have hfilt_slot : ∀ off : Nat, off + 8 ≤ 56 →
      ((List.range 8).map (fun j => e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
    intro off hoff
    rw [List.filter_eq_nil_iff]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp [caller_stack_local e hbound72 off hoff j hj]
  have hfilt_slot0 :
      ((List.range 8).map (fun j => e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
    simpa using hfilt_slot 0 (by decide)
  have hfilt_cret :
      ((List.range 8).map (fun j => e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp [caller_stack_callee_ret e hbound72 j hj]
  have hfilt_ret :
      ((List.range 8).map (fun j => e.cpu.regs.get .rsp + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow; rw [hbound72]
      have hdiff : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 72) = BitVec.ofNat 64 (64 + j) := bv_add_sub_add_72 _ j
      rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp [hst]
  have hpre1_no_rd : dataBytes e false (observe e.cpu (pre1.map Prod.snd ++ [i34 disp1])) = [] := by
    simp [pre1, observe, dataBytes, accessList, accessOf, dataAccesses, operandAccess]
  have hpre1_no_wr : dataBytes e true (observe e.cpu (pre1.map Prod.snd ++ [i34 disp1])) = [] := by
    rw [show pre1.map Prod.snd ++ [i34 disp1] = [i0, i4, i8, i13, i18, i23, i27, i34 disp1] from rfl]
    simp only [dataBytes, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq,
      accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha0 : accessOf i0 e.cpu = [] := rfl
    have ha1 : accessOf i4 s1 = [⟨true, e.cpu.regs.get .rsp - 56#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs1_rsp]
    have ha2 : accessOf i8 s2 = [⟨true, e.cpu.regs.get .rsp - 56#64 + 8#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs2_regs, hs1_rsp]
    have ha3 : accessOf i13 s3 = [⟨true, e.cpu.regs.get .rsp - 56#64 + 16#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs3_regs, hs2_regs, hs1_rsp]
    have ha4 : accessOf i18 s4 = [⟨true, e.cpu.regs.get .rsp - 56#64 + 24#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs4_regs, hs3_regs, hs2_regs, hs1_rsp]
    have ha5 : accessOf i23 s5 = [] := rfl
    have ha6 : accessOf i27 s6 = [] := rfl
    have ha7 : accessOf (i34 disp1) s7 = [⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      simp [accessOf, dataAccesses, hs7_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    simp only [List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.filter_append]
    have h0 : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 56#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot0
    have h8 : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 56#64 + 8#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 8 (by decide)
    have h16 : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 56#64 + 16#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 16 (by decide)
    have h24 : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 56#64 + 24#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 24 (by decide)
    have hC : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_cret
    rw [h0, h8, h16, h24, hC]; rfl
  have htf : (true == false) = false := rfl
  have hft : (false == true) = false := rfl
  have hpre2_no_rd : dataBytes e false (observe fc1 (pre2.map Prod.snd ++ [i68 disp2])) = [] := by
    rw [show pre2.map Prod.snd ++ [i68 disp2] = [i39, i42, i47, i52, i56, i61, i68 disp2] from rfl]
    simp only [dataBytes, observe, ← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq, ← hs13_eq, ← hs14_eq,
      accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha8 : accessOf i39 fc1 = [] := rfl
    have ha9 : accessOf i42 s9 = [⟨true, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs9_rsp]
    have ha10 : accessOf i47 s10 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 8#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs10_regs, hs9_rsp]
    have ha11 : accessOf i52 s11 = [] := rfl
    have ha12 : accessOf i56 s12 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 16#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs12_other .rsp (by decide),
        hs11_other .rsp (by decide), hs10_regs, hs9_rsp]
    have ha13 : accessOf i61 s13 = [] := rfl
    have ha14 : accessOf (i68 disp2) s14 = [⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      simp [accessOf, dataAccesses, hs14_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [ha8, ha9, ha10, ha11, ha12, ha13, ha14]
    simp only [List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      htf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.filter_append]
    have h8 : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp - 56#64 + 8#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 8 (by decide)
    have h16 : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp - 56#64 + 16#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 16 (by decide)
    rw [h8, h16]; rfl
  have hpre2_no_wr : dataBytes e true (observe fc1 (pre2.map Prod.snd ++ [i68 disp2])) = [] := by
    rw [show pre2.map Prod.snd ++ [i68 disp2] = [i39, i42, i47, i52, i56, i61, i68 disp2] from rfl]
    simp only [dataBytes, observe, ← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq, ← hs13_eq, ← hs14_eq,
      accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha8 : accessOf i39 fc1 = [] := rfl
    have ha9 : accessOf i42 s9 = [⟨true, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs9_rsp]
    have ha10 : accessOf i47 s10 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 8#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs10_regs, hs9_rsp]
    have ha11 : accessOf i52 s11 = [] := rfl
    have ha12 : accessOf i56 s12 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 16#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs12_other .rsp (by decide),
        hs11_other .rsp (by decide), hs10_regs, hs9_rsp]
    have ha13 : accessOf i61 s13 = [] := rfl
    have ha14 : accessOf (i68 disp2) s14 = [⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      simp [accessOf, dataAccesses, hs14_rsp', bv_sub_56_8 (e.cpu.regs.get .rsp)]
    rw [ha8, ha9, ha10, ha11, ha12, ha13, ha14]
    simp only [List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      hft, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.filter_append]
    have h32 : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 32 (by decide)
    have hC : (DataAccess.addresses ⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_cret
    rw [h32, hC]; rfl
  have hsuf_no_rd : dataBytes e false (observe fc2 (suf.map Prod.snd)) = [] := by
    rw [show suf.map Prod.snd = [i73, i78, i83, i86, i88, i92] from rfl]
    simp only [dataBytes, observe, ← hs16_eq, ← hs17_eq, ← hs18_eq, ← hs19_eq, ← hs20_eq,
      accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha15 : accessOf i73 fc2 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hfc2_rsp]
    have ha16 : accessOf i78 s16 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 24#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs16_rsp]
    have ha17 : accessOf i83 s17 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs17_rcx']
    have ha18 : accessOf i86 s18 = [] := rfl
    have ha19 : accessOf i88 s19 = [] := rfl
    have ha20 : accessOf i92 s20 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hs20_rsp']
    rw [ha15, ha16, ha17, ha18, ha19, ha20]
    simp only [List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      htf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.filter_append]
    have h32 : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 32 (by decide)
    have h24 : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp - 56#64 + 24#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_slot 24 (by decide)
    have hR : (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := hfilt_ret
    rw [h32, h24, hR]; rfl
  have hsuf_wr : dataBytes e true (observe fc2 (suf.map Prod.snd)) =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [show suf.map Prod.snd = [i73, i78, i83, i86, i88, i92] from rfl]
    simp only [dataBytes, observe, ← hs16_eq, ← hs17_eq, ← hs18_eq, ← hs19_eq, ← hs20_eq,
      accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ha15 : accessOf i73 fc2 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 32#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hfc2_rsp]
    have ha16 : accessOf i78 s16 = [⟨false, e.cpu.regs.get .rsp - 56#64 + 24#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs16_rsp]
    have ha17 : accessOf i83 s17 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs17_rcx']
    have ha18 : accessOf i86 s18 = [] := rfl
    have ha19 : accessOf i88 s19 = [] := rfl
    have ha20 : accessOf i92 s20 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hs20_rsp']
    rw [ha15, ha16, ha17, ha18, ha19, ha20]
    simp only [List.nil_append]
    rfl
  have hrdC1_m : dataBytes e false (observe s8 (trC1.map Prod.snd)) =
      (limbsReadsFrom 3 m (blockU256Args a)).filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hrdC1', limbsReadsFrom_congr (n := 3) (by decide) hc1Ent (fun q hq =>
      hmem_s8 q (fun hst => (hadm.stackApart q hst).2.1 (@blockU256Args_readable m a hent q hq)))]
  have hrdC2_m : dataBytes e false (observe s15 (trC2.map Prod.snd)) =
      (limbsReadsFrom 3 m (parentU256Args a)).filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hrdC2', limbsReadsFrom_congr (n := 3) (by decide) hc2Ent (fun q hq =>
      hmem_s15 q (fun hst => (hadm.stackApart q hst).2.1 (@parentU256Args_readable m a hent q hq)))]
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_pre1, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hpre1_no_rd, hrdC1_m, hpre2_no_rd, hrdC2_m, hsuf_no_rd]
    simp [List.filter_append]
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_pre1, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hpre1_no_wr, hwrC1', hpre2_no_wr, hwrC2', hsuf_wr]
    simp
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_u256_lo", "lantern_u256_lo"] := by
    have hc_pre1 : calls e (observe e.cpu (pre1.map Prod.snd ++ [i34 disp1])) = ["lantern_u256_lo"] := by
      rw [show pre1.map Prod.snd ++ [i34 disp1] = [i0, i4, i8, i13, i18, i23, i27, i34 disp1] from rfl]
      simp only [calls, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq,
        List.filterMap_cons, List.filterMap_nil]
      have hc0 : callName e e.cpu i0 = none := rfl
      have hc1 : callName e s1 i4 = none := rfl
      have hc2 : callName e s2 i8 = none := rfl
      have hc3 : callName e s3 i13 = none := rfl
      have hc4 : callName e s4 i18 = none := rfl
      have hc5 : callName e s5 i23 = none := rfl
      have hc6 : callName e s6 i27 = none := rfl
      have hc7 : callName e s7 (i34 disp1) = some "lantern_u256_lo" := by
        simp only [callName, hs7_rip', add_val2 e.base 34#64 5#64 39#64 (by decide)]
        dsimp only [disp1]; rw [BitVec.add_comm, BitVec.sub_add_cancel, hCalleeName]
      simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    have hc_pre2 : calls e (observe fc1 (pre2.map Prod.snd ++ [i68 disp2])) = ["lantern_u256_lo"] := by
      rw [show pre2.map Prod.snd ++ [i68 disp2] = [i39, i42, i47, i52, i56, i61, i68 disp2] from rfl]
      simp only [calls, observe, ← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq, ← hs13_eq, ← hs14_eq,
        List.filterMap_cons, List.filterMap_nil]
      have hc8 : callName e fc1 i39 = none := rfl
      have hc9 : callName e s9 i42 = none := rfl
      have hc10 : callName e s10 i47 = none := rfl
      have hc11 : callName e s11 i52 = none := rfl
      have hc12 : callName e s12 i56 = none := rfl
      have hc13 : callName e s13 i61 = none := rfl
      have hc14 : callName e s14 (i68 disp2) = some "lantern_u256_lo" := by
        simp only [callName, hs14_rip', add_val2 e.base 68#64 5#64 73#64 (by decide)]
        dsimp only [disp2]; rw [BitVec.add_comm, BitVec.sub_add_cancel, hCalleeName]
      simp [hc8, hc9, hc10, hc11, hc12, hc13, hc14]
    have hc_suf : calls e (observe fc2 (suf.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [suf, observe, List.map, ← hs16_eq, ← hs17_eq, ← hs18_eq, ← hs19_eq, ← hs20_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hc_c1 : calls e (observe s8 (trC1.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun y hy => hcallC1' y hy)
    have hc_c2 : calls e (observe s15 (trC2.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun y hy => hcallC2' y hy)
    rw [hobs_pre1, calls_append, calls_append, calls_append, calls_append,
      hc_pre1, hc_c1, hc_pre2, hc_c2, hc_suf]
    rfl
  have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 72 := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_pre1] at hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx | hx | hx
    · rw [show pre1.map Prod.snd ++ [i34 disp1] = [i0, i4, i8, i13, i18, i23, i27, i34 disp1] from rfl] at hx
      simp only [observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact bv_depth_0 _
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 72
        rw [hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 72
        rw [hs2_regs, hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 72
        rw [hs3_regs, hs2_regs, hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 72
        rw [hs4_regs, hs3_regs, hs2_regs, hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 72
        rw [hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 72
        rw [hs6_other .rsp (by decide), hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 72
        rw [hs7_rsp']; exact bv_depth_56 _
    · change (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 72
      rw [hstkC1' x hx, hs8_rsp']; exact bv_depth_64 _
    · rw [show pre2.map Prod.snd ++ [i68 disp2] = [i39, i42, i47, i52, i56, i61, i68 disp2] from rfl] at hx
      simp only [observe, ← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq, ← hs13_eq, ← hs14_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - fc1.regs.get .rsp).toNat ≤ 72
        rw [hfc1_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s9.regs.get .rsp).toNat ≤ 72
        rw [hs9_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s10.regs.get .rsp).toNat ≤ 72
        rw [hs10_regs, hs9_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s11.regs.get .rsp).toNat ≤ 72
        rw [hs11_other .rsp (by decide), hs10_regs, hs9_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s12.regs.get .rsp).toNat ≤ 72
        rw [hs12_other .rsp (by decide), hs11_other .rsp (by decide), hs10_regs, hs9_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s13.regs.get .rsp).toNat ≤ 72
        rw [hs13_other .rsp (by decide), hs12_other .rsp (by decide), hs11_other .rsp (by decide),
          hs10_regs, hs9_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s14.regs.get .rsp).toNat ≤ 72
        rw [hs14_rsp']; exact bv_depth_56 _
    · change (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 72
      rw [hstkC2' x hx, hs15_rsp']; exact bv_depth_64 _
    · rw [show suf.map Prod.snd = [i73, i78, i83, i86, i88, i92] from rfl] at hx
      simp only [observe, ← hs16_eq, ← hs17_eq, ← hs18_eq, ← hs19_eq, ← hs20_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - fc2.regs.get .rsp).toNat ≤ 72
        rw [hfc2_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s16.regs.get .rsp).toNat ≤ 72
        rw [hs16_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s17.regs.get .rsp).toNat ≤ 72
        rw [hs17_other .rsp (by decide), hs16_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s18.regs.get .rsp).toNat ≤ 72
        rw [hs18_regs, hs17_other .rsp (by decide), hs16_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s19.regs.get .rsp).toNat ≤ 72
        rw [hs19_other .rsp (by decide), hs18_regs, hs17_other .rsp (by decide), hs16_rsp]; exact bv_depth_56 _
      · change (e.cpu.regs.get .rsp + 8 - s20.regs.get .rsp).toNat ≤ 72
        rw [hs20_rsp']; exact bv_depth_0 _
  have hlen : trace.length = 23 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
    have hs1 : limbsStepsFrom 3 s8.mem.read cArgs1 = limbsStepsFrom 3 m (blockU256Args a) :=
      limbsStepsFrom_congr (n := 3) (by decide) hc1Ent (fun q hq =>
        hmem_s8 q (fun hst => (hadm.stackApart q hst).2.1 (@blockU256Args_readable m a hent q hq)))
    have hs2 : limbsStepsFrom 3 s15.mem.read cArgs2 = limbsStepsFrom 3 m (parentU256Args a) :=
      limbsStepsFrom_congr (n := 3) (by decide) hc2Ent (fun q hq =>
        hmem_s15 q (fun hst => (hadm.stackApart q hst).2.1 (@parentU256Args_readable m a hent q hq)))
    simp only [trace, mid2, pre1, pre2, suf, List.length_append, List.length_cons, List.length_nil]
    rw [hlenC1', hlenC2', hs1, hs2]
    omega
  exact ⟨f, trace, hrun, hcl, hHold, hUnch, hOk, hRet, hreads, hwrites, hcalls, hstack, hlen⟩

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

private theorem mem_limbReads_readable {base len off : Nat} (hfit : Fits base len) (hoff : off + 32 ≤ len)
    {k : Nat} (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24)
    {p : Lantern.Reference.Address}
    (hp : p ∈ (List.range 8).map (fun j => addr (base + off + k) + BitVec.ofNat 64 j)) :
    Within base len p := by
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hlt : off + k + j < len := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  have h1 := within_of_add hfit hlt
  have hfit_nat : base + len ≤ 2 ^ 64 := hfit
  have ha : addr base + BitVec.ofNat 64 (off + k + j) = addr (base + off + k) + BitVec.ofNat 64 j := by
    rw [addr_add_nat base (off + k + j) (by omega),
      addr_add_nat (base + off + k) j (by omega)]
    simp only [Nat.add_assoc]
  rwa [← ha]

private theorem mem_limbsReadsFrom_readable {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) :
    ∀ {n : Nat}, n ≤ 3 → ∀ {p : Lantern.Reference.Address},
      (p ∈ limbsReadsFrom n m (blockU256Args a) → spec.readable m a p) ∧
      (p ∈ limbsReadsFrom n m (parentU256Args a) → spec.readable m a p) := by
  intro n hn p
  induction n with
  | zero =>
    simp only [limbsReadsFrom, limbReads, List.mem_append]
    constructor
    · intro hp; rcases hp with hp | hp
      · left; exact mem_limbReads_readable hent.2.1 (by unfold powBlockBytes; decide) (Or.inl rfl) hp
      · right; right; exact mem_limbReads_readable hent.2.2.2.2.2.1 (by unfold configSize; decide) (Or.inl rfl) hp
    · intro hp; rcases hp with hp | hp
      · right; left; exact mem_limbReads_readable hent.2.2.2.1 (by unfold powBlockBytes; decide) (Or.inl rfl) hp
      · right; right; exact mem_limbReads_readable hent.2.2.2.2.2.1 (by unfold configSize; decide) (Or.inl rfl) hp
  | succ n' ih =>
    have hk : 8 * (n' + 1) = 0 ∨ 8 * (n' + 1) = 8 ∨ 8 * (n' + 1) = 16 ∨ 8 * (n' + 1) = 24 := by
      rcases (by omega : n' = 0 ∨ n' = 1 ∨ n' = 2) with rfl | rfl | rfl <;> simp
    have ih' := ih (by omega)
    simp only [limbsReadsFrom, limbReads, List.mem_append]
    constructor
    · intro hp; rcases hp with (hp | hp) | hp
      · left; exact mem_limbReads_readable hent.2.1 (by unfold powBlockBytes; decide) hk hp
      · right; right; exact mem_limbReads_readable hent.2.2.2.2.2.1 (by unfold configSize; decide) hk hp
      · by_cases h1 : u64At m ((blockU256Args a).a + 8 * (n' + 1)) < u64At m ((blockU256Args a).b + 8 * (n' + 1))
        · simp [h1] at hp
        · by_cases h2 : u64At m ((blockU256Args a).b + 8 * (n' + 1)) < u64At m ((blockU256Args a).a + 8 * (n' + 1))
          · simp [h1, h2] at hp
          · simp only [h1, h2, ↓reduceIte] at hp; exact ih'.1 hp
    · intro hp; rcases hp with (hp | hp) | hp
      · right; left; exact mem_limbReads_readable hent.2.2.2.1 (by unfold powBlockBytes; decide) hk hp
      · right; right; exact mem_limbReads_readable hent.2.2.2.2.2.1 (by unfold configSize; decide) hk hp
      · by_cases h1 : u64At m ((parentU256Args a).a + 8 * (n' + 1)) < u64At m ((parentU256Args a).b + 8 * (n' + 1))
        · simp [h1] at hp
        · by_cases h2 : u64At m ((parentU256Args a).b + 8 * (n' + 1)) < u64At m ((parentU256Args a).a + 8 * (n' + 1))
          · simp [h1, h2] at hp
          · simp only [h1, h2, ↓reduceIte] at hp; exact ih'.2 hp

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hHold, hUnch, hOk, hRet, hreads, hwrites, hcalls, hstack, hlen⟩ :=
    eval_fn e m a hent hfix hadm_base hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcl', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcl' hrun hcl
  refine ⟨?_, hRet⟩
  refine
    { result := ⟨hOk, hHold⟩
      writes := ?_
      reads := ?_
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := hstack
      steps := ?_
      effects := rfl }
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    left; exact within_of_add hent.2.2.2.2.2.2.2.1 hj
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_append] at hp
    rcases hp with ⟨hp | hp, _⟩
    · left; exact (mem_limbsReadsFrom_readable hent (n := 3) (by decide)).1 hp
    · left; exact (mem_limbsReadsFrom_readable hent (n := 3) (by decide)).2 hp
  · intro c hc
    simp only [project, hcalls, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · simp only [project, stepBound, hlen]
    have h1 := limbsStepsFrom_le 3 m (blockU256Args a)
    have h2 := limbsStepsFrom_le 3 m (parentU256Args a)
    omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base, hbound1⟩
  rcases hadm2 with ⟨hfix2, hadm2_base, hbound2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, _, _, _, _, hreads1, hwrites1, hcalls1, _, hlen1⟩ :=
    eval_fn e₁ m₁ a he1 hfix1 hadm1_base hbound1
  obtain ⟨f2', tr2, hrun2, hcl2, _, _, _, _, hreads2, hwrites2, hcalls2, _, hlen2⟩ :=
    eval_fn e₂ m₂ a he2 hfix2 hadm2_base hbound2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, _⟩
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, htext]
    rw [hs, hc]
  have hm_agree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hmemPub p hp (fun h => h)
  have hrd1 : limbsReadsFrom 3 m₁ (blockU256Args a) = limbsReadsFrom 3 m₂ (blockU256Args a) :=
    limbsReadsFrom_congr (by decide) (blockU256Args_entry he1)
      fun p hp => hm_agree p (blockU256Args_readable he1 hp)
  have hrd2 : limbsReadsFrom 3 m₁ (parentU256Args a) = limbsReadsFrom 3 m₂ (parentU256Args a) :=
    limbsReadsFrom_congr (by decide) (parentU256Args_entry he1)
      fun p hp => hm_agree p (parentU256Args_readable he1 hp)
  have hst1 : limbsStepsFrom 3 m₁ (blockU256Args a) = limbsStepsFrom 3 m₂ (blockU256Args a) :=
    limbsStepsFrom_congr (by decide) (blockU256Args_entry he1)
      fun p hp => hm_agree p (blockU256Args_readable he1 hp)
  have hst2 : limbsStepsFrom 3 m₁ (parentU256Args a) = limbsStepsFrom 3 m₂ (parentU256Args a) :=
    limbsStepsFrom_congr (by decide) (parentU256Args_entry he1)
      fun p hp => hm_agree p (parentU256Args_readable he1 hp)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hrd1, hrd2]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2]; exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2]
  · simp only [project, hlen1, hlen2, hst1, hst2]

section Witness

private def wBase : Val := 0x0000000000400000#64
private def wCBase : Val := 0x0000000000401000#64
private def wDisp1 : Val := wCBase - (wBase + 39#64)
private def wDisp2 : Val := wCBase - (wBase + 73#64)
private def wArgs : Args := ⟨0x0000000000500000, 0x0000000000501000, 0x0000000000502000, 0x0000000000503000⟩
private def wRsp : Val := 0x00000000006000f8#64
private def wRet : Val := 0x0000000000402000#64
private def wMem : Mem :=
  let codeBytes : List (Val × BitVec 8) :=
    (mkCodeMem wBase (linkedBytes wDisp1 wDisp2)).bytes ++
    (mkCodeMem wCBase cBytes).bytes
  ({ bytes := codeBytes } : Mem).writeN wRsp wRet 8

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.block, rsi := addr wArgs.parent, rdx := addr wArgs.config,
              rcx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env where
  base := wBase
  textSize := bytes0.size
  fetch := combinedFetch (linkedBytes wDisp1 wDisp2) (instrAt wDisp1 wDisp2) wBase wCBase
  loaded := fun mem =>
    bytesLoaded (linkedBytes wDisp1 wDisp2) wBase mem ∧
    bytesLoaded cBytes wCBase mem
  valid := True
  calleeName := fun p => if p == wCBase then "lantern_u256_lo" else ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72
      executable := fun p =>
        (p - wBase).toNat < bytes0.size ∨
        (p - wCBase).toNat < cBytes.size }
  bound := 72
  entryOffset := 0

private theorem wLoaded :
    bytesLoaded (linkedBytes wDisp1 wDisp2) wBase wMem ∧
    bytesLoaded cBytes wCBase wMem := by
  let l1 := (mkCodeMem wBase (linkedBytes wDisp1 wDisp2)).bytes
  let l2 := (mkCodeMem wCBase cBytes).bytes
  let mem0 : Mem := { bytes := l1 ++ l2 }
  have hsz1 : (linkedBytes wDisp1 wDisp2).size = 93 := by decide
  have h1 := mkCodeMem_bytesLoaded wBase (linkedBytes wDisp1 wDisp2) (by decide) (by decide)
  have h2 := mkCodeMem_bytesLoaded wCBase cBytes (by decide) (by decide)
  refine ⟨⟨h1.1, fun k => ⟨(h1.2 k).1, ?_⟩⟩, ⟨h2.1, fun k => ⟨(h2.2 k).1, ?_⟩⟩⟩
  · have hout : wMem.read (wBase + BitVec.ofNat 64 k.val) =
        mem0.read (wBase + BitVec.ofNat 64 k.val) := by
      apply writeN_read_outside
      intro i hi
      have hk : k.val < 93 := hsz1 ▸ k.isLt
      unfold wBase wRsp at *; bv_omega
    rw [hout]
    have hk2 := (h1.2 k).2
    dsimp only [mem0, Mem.read] at hk2 ⊢
    cases hfind : l1.find? (fun p => p.1 == wBase + BitVec.ofNat 64 k.val) with
    | none =>
      exfalso
      have hmem : (wBase + BitVec.ofNat 64 k.val,
          BitVec.ofNat 8 (linkedBytes wDisp1 wDisp2)[k.val].toNat) ∈ l1 :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp)
    | some v =>
      simp only [List.find?_append, hfind, Option.some_or]
      simpa [l1, hfind] using hk2
  · have hout : wMem.read (wCBase + BitVec.ofNat 64 k.val) =
        mem0.read (wCBase + BitVec.ofNat 64 k.val) := by
      apply writeN_read_outside
      intro i hi
      have hk : k.val < 32 := cBytes_size ▸ k.isLt
      unfold wCBase wRsp at *; bv_omega
    rw [hout]
    have hnone : l1.find? (fun p => p.1 == wCBase + BitVec.ofNat 64 k.val) = none := by
      apply List.find?_eq_none.mpr
      intro q hq
      simp only [l1, mkCodeMem, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩
      simp only [beq_iff_eq]
      have hi : i.val < 93 := hsz1 ▸ i.isLt
      have hk : k.val < 32 := cBytes_size ▸ k.isLt
      unfold wBase wCBase at *; bv_omega
    simpa [mem0, Mem.read, List.find?_append, hnone] using (h2.2 k).2

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨none, .mainnet, some .bellatrix, 0⟩, by decide, rfl, rfl, rfl, wCBase,
    by decide, by decide, by decide, ?_, ?_, rfl, rfl⟩, ?_, rfl⟩
  · show entry wM wArgs
    unfold entry Fits Apart powBlockBytes configSize wArgs
    decide
  · intro p hp
    refine ⟨trivial, Or.inr hp, ?_⟩
    rw [cBytes_size] at hp
    change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72)
    unfold Within wArgs wCBase wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro p hc
    unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    rw [cBytes_size]; unfold wCBase at *; bv_omega
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, IsValidTerminalPowBlock.argsList, wArgs,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | 3 => decide +revert
          | _ + 4 => change _ < 4 at hi; omega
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
      change (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬(Within wArgs.block powBlockBytes p ∨ Within wArgs.parent powBlockBytes p ∨
          Within wArgs.config configSize p)
        unfold Within powBlockBytes configSize wArgs; dsimp only
        rintro (hb | hp | hc) <;> bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block

namespace Lantern.X86_64.lantern_is_valid_terminal_pow_block

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsValidTerminalPowBlock.Args :=
  Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsValidTerminalPowBlock.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block.stepBound

abbrev equal :
    Lantern.Reference.IsValidTerminalPowBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block.equal

abbrev publicTrace :
    Lantern.Reference.IsValidTerminalPowBlock.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsValidTerminalPowBlock.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_valid_terminal_pow_block.nonVacuity

end Lantern.X86_64.lantern_is_valid_terminal_pow_block
