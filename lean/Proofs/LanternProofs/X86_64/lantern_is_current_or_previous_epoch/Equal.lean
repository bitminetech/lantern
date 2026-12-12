import LanternReference.IsWithinSlotRange
import LanternReference.IsCurrentOrPreviousEpoch
import LanternModels.X86_64.lantern_is_within_slot_rangeImage
import LanternModels.X86_64.lantern_is_current_or_previous_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_is_within_slot_range.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_current_or_previous_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`,
all 3 OSes `linux`/`windows`/`macos`), composing `Lantern.X86_64.lantern_is_within_slot_range.equal`
across the `call` sites at `+0x2f` and `+0x5a`.
-/
namespace Lantern.X86_64.lantern_is_current_or_previous_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_current_or_previous_epoch
open Lantern.Reference
open Lantern.Reference.IsCurrentOrPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

abbrev spec := Lantern.Reference.IsCurrentOrPreviousEpoch.spec
abbrev argsList := Lantern.Reference.IsCurrentOrPreviousEpoch.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 106

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def linkedBytes (p : Preset) (disp1 disp2 : Val) : ByteArray :=
  let b := presetBytes p
  let d10 := UInt8.ofNat disp1.toNat
  let d11 := UInt8.ofNat (disp1.toNat >>> 8)
  let d12 := UInt8.ofNat (disp1.toNat >>> 16)
  let d13 := UInt8.ofNat (disp1.toNat >>> 24)
  let d20 := UInt8.ofNat disp2.toNat
  let d21 := UInt8.ofNat (disp2.toNat >>> 8)
  let d22 := UInt8.ofNat (disp2.toNat >>> 16)
  let d23 := UInt8.ofNat (disp2.toNat >>> 24)
  ByteArray.mk (b.data.extract 0 0x30 ++ #[d10, d11, d12, d13] ++
    b.data.extract 0x34 0x5b ++ #[d20, d21, d22, d23] ++ b.data.extract 0x5f 0x72)

private theorem bytes0_size : bytes0.size = 114 := by decide
private theorem bytes1_size : bytes1.size = 114 := by decide
private theorem bytes0_data_size : bytes0.data.size = 114 := by decide
private theorem bytes1_data_size : bytes1.data.size = 114 := by decide
private theorem linkedBytes_size (p : Preset) (disp1 disp2 : Val) :
    (linkedBytes p disp1 disp2).size = 114 := by
  cases p <;>
    simp only [linkedBytes, presetBytes, ByteArray.size, Array.size_append, Array.size_extract,
      List.size_toArray, List.length_cons, List.length_nil, bytes0_data_size, bytes1_data_size] <;>
    decide

private abbrev i00 : Instr := ⟨.push .q (.reg .rbx), 1⟩
private abbrev i01 : Instr := ⟨.push .q (.reg .rbp), 1⟩
private abbrev i02 : Instr := ⟨.push .q (.reg .r12), 2⟩
private abbrev i04 : Instr := ⟨.push .q (.reg .r13), 2⟩
private abbrev i06 : Instr := ⟨.push .q (.reg .r14), 2⟩
private abbrev i08 : Instr := ⟨.push .q (.reg .r15), 2⟩
private abbrev i0a : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40#64), 4⟩
private abbrev i0e : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
private abbrev i11 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
private abbrev i14 : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
private abbrev i17 : Instr := ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
private abbrev i1a (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 59#8 else 61#8)), 4⟩
private abbrev i1e : Instr := ⟨.jcc .ne 0x19#64, 2⟩
private abbrev i20 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
private abbrev i23 (p : Preset) : Instr :=
  ⟨.shift .shl .q (.reg .rsi) (.imm8 (if p = .mainnet then 5#8 else 3#8)), 4⟩
private abbrev i27 (p : Preset) : Instr :=
  ⟨.mov .d (.reg .rdx) (.imm (if p = .mainnet then 31#64 else 7#64)), 5⟩
private abbrev i2c : Instr := ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
private abbrev i2f (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i34 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private abbrev i37 : Instr := ⟨.jcc .ne 0x2a#64, 2⟩
private abbrev i39 : Instr := ⟨.lea .q .rsi { base := some .rbp, disp := 1#64 }, 4⟩
private abbrev i3d : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private abbrev i40 : Instr := ⟨.jcc .e 0x1f#64, 2⟩
private abbrev i42 : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private abbrev i45 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 59#8 else 61#8)), 4⟩
private abbrev i49 : Instr := ⟨.jcc .ne 0x16#64, 2⟩
private abbrev i4b : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
private abbrev i4e (p : Preset) : Instr :=
  ⟨.shift .shl .q (.reg .rsi) (.imm8 (if p = .mainnet then 5#8 else 3#8)), 4⟩
private abbrev i52 (p : Preset) : Instr :=
  ⟨.mov .d (.reg .rdx) (.imm (if p = .mainnet then 31#64 else 7#64)), 5⟩
private abbrev i57 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
private abbrev i5a (disp2 : Val) : Instr := ⟨.call (.rel disp2), 5⟩
private abbrev i5f : Instr := ⟨.jmp (.rel 2#64), 2⟩
private abbrev i61 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i63 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40#64), 4⟩
private abbrev i67 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev i69 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev i6b : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev i6d : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev i6f : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev i70 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev i71 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp1 disp2 : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x01 => some i01
  | 0x02 => some i02
  | 0x04 => some i04
  | 0x06 => some i06
  | 0x08 => some i08
  | 0x0a => some i0a
  | 0x0e => some i0e
  | 0x11 => some i11
  | 0x14 => some i14
  | 0x17 => some i17
  | 0x1a => some (i1a p)
  | 0x1e => some i1e
  | 0x20 => some i20
  | 0x23 => some (i23 p)
  | 0x27 => some (i27 p)
  | 0x2c => some i2c
  | 0x2f => some (i2f disp1)
  | 0x34 => some i34
  | 0x37 => some i37
  | 0x39 => some i39
  | 0x3d => some i3d
  | 0x40 => some i40
  | 0x42 => some i42
  | 0x45 => some (i45 p)
  | 0x49 => some i49
  | 0x4b => some i4b
  | 0x4e => some (i4e p)
  | 0x52 => some (i52 p)
  | 0x57 => some i57
  | 0x5a => some (i5a disp2)
  | 0x5f => some i5f
  | 0x61 => some i61
  | 0x63 => some i63
  | 0x67 => some i67
  | 0x69 => some i69
  | 0x6b => some i6b
  | 0x6d => some i6d
  | 0x6f => some i6f
  | 0x70 => some i70
  | 0x71 => some i71
  | _    => none

private theorem instrAt_lt {p : Preset} {disp1 disp2 : Val} {off : Nat} {i : Instr}
    (h : instrAt p disp1 disp2 off = some i) : off < 114 := by
  by_cases hlt : off < 114
  · exact hlt
  · exfalso
    have hnone : instrAt p disp1 disp2 off = none := by
      unfold instrAt; split <;> first | rfl | omega
    rw [hnone] at h; cases h

abbrev c1Bytes := Lantern.Models.X86_64.lantern_is_within_slot_range.bytes0
abbrev c1InstrAt := Lantern.X86_64.lantern_is_within_slot_range.instrAt
private theorem c1Bytes_size : c1Bytes.size = 127 := by decide

private theorem c1InstrAt_lt {off : Nat} {i : Instr}
    (h : c1InstrAt off = some i) : off < 127 := by
  by_cases hlt : off < 127
  · exact hlt
  · exfalso
    have hnone : c1InstrAt off = none := by
      unfold c1InstrAt Lantern.X86_64.lantern_is_within_slot_range.instrAt
      split <;> first | rfl | omega
    rw [hnone] at h; cases h

def combinedFetch (p : Preset) (disp1 disp2 base c1Base : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) base s with
  | some i => some i
  | none => fetchAt c1Bytes c1InstrAt c1Base s

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ c1Base : Val,
    let disp1 := c1Base - (e.base + 52#64)
    let disp2 := c1Base - (e.base + 95#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName c1Base = "lantern_is_within_slot_range" ∧
    e.fetch = combinedFetch p disp1 disp2 e.base c1Base ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes p disp1 disp2) e.base mem ∧
                           bytesLoaded c1Bytes c1Base mem) ∧
    (∀ q, code e q → ¬((q - c1Base).toNat < c1Bytes.size)) ∧
    (∀ q, (q - c1Base).toNat < c1Bytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Fetch Lifting & Trace Closing Helpers -/

private theorem fetchAt_caller_lift
    {p : Preset} {disp1 disp2 base c1Base : Val} {s : Cpu} {i : Instr}
    (hf : fetchAt (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) base s = some i) :
    combinedFetch p disp1 disp2 base c1Base s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_callee_lift
    {p : Preset} {disp1 disp2 base c1Base : Val}
    (hdisj : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c1Base).toNat < c1Bytes.size))
    {s : Cpu} {i : Instr}
    (hf : fetchAt c1Bytes c1InstrAt c1Base s = some i) :
    combinedFetch p disp1 disp2 base c1Base s = some i := by
  have hc1 : (s.rip - c1Base).toNat < c1Bytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : c1InstrAt (s.rip - c1Base).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => rw [c1Bytes_size]; exact c1InstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes p disp1 disp2).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj s.rip hc hc1
  have hcallerNone : fetchAt (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp1 disp2 (s.rip - base).toNat with
    | none => rfl
    | some ins =>
      exfalso; exact hncode (by rw [linkedBytes_size]; exact instrAt_lt hi)
  simp [combinedFetch, hcallerNone, hf]

private theorem run_lift {fetch₁ fetch₂ : Cpu → Option Instr}
    (hlift : ∀ s i, fetch₁ s = some i → fetch₂ s = some i)
    {s f : Cpu} {tr : List (Val × Instr)} (hr : Run fetch₁ s tr f) :
    Run fetch₂ s tr f := by
  induction hr with
  | nil _ => exact .nil _
  | step hlive hf _ ih => exact .step hlive (hlift _ _ hf) ih

private theorem run_append {fetch : Cpu → Option Instr} {s t f : Cpu} {tr₁ tr₂ : List (Val × Instr)}
    (h1 : Run fetch s tr₁ t) (h2 : Run fetch t tr₂ f) : Run fetch s (tr₁ ++ tr₂) f := by
  induction h1 with
  | nil _ => exact h2
  | step hlive hf _ ih => exact .step hlive hf (ih h2)

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil => intro d1 d2 h1 _; simp [closes] at h1
  | cons x rest ih =>
    intro d1 d2 h1 h2
    rcases x with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1; simpa [closes, hret] using h2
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

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

/-! ### Instruction Step Lemmas -/

private theorem stopped_of_live {s : Cpu} (h : s.ms = none) : s.stopped = false := by
  simp [Cpu.stopped, h]

private theorem step_push (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.push .q (.reg r), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.regs.get r) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.push .q (.reg r), len⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.regs.get r)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_pop (r : GPR) (hr : r ≠ .rsp) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.pop .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsp → g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.pop .q (.reg r), len⟩ s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setReg .q r
        (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.popValue, Size.bytes, Cpu.writeOperand, Cpu.readMem]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hr.symm, setReg_q_same]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg1 hg2
    rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg2, setReg_q_ne _ _ _ _ hg1]

private theorem step_sub_rsp40 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0a s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i0a s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp40 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i63 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i63 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_d_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s =
      (s.setReg .d dst (Value.trunc .d v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, Size.mask, regs_set_same,
      Bool.false_eq_true, ↓reduceIte, BitVec.and_assoc, BitVec.and_self]
  · intro g hg
    simp [Cpu.setRip, Cpu.setReg]
    exact regs_set_ne s.regs dst g hg.symm _

private theorem step_shift_shr (dst : GPR) (amt : BitVec 8)
    (hamt : 0 < Flags.shiftCount .q amt ∧ Flags.shiftCount .q amt < 64)
    (s : Cpu) (hlive : s.ms = none) :
    let n := Flags.shiftCount .q amt
    let res := s.regs.get dst >>> n
    let s' := X86.step ⟨.shift .shr .q (.reg dst) (.imm8 amt), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (res = 0#64) ∧
    s'.regs.get dst = res ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have hnz : Flags.shiftCount .q amt ≠ 0 := by omega
  dsimp only
  have heq : X86.step ⟨.shift .shr .q (.reg dst) (.imm8 amt), 4⟩ s =
      let n := Flags.shiftCount .q amt
      let a := s.regs.get dst
      let res := a >>> n
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q a res n
          s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setReg
        .q dst res).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      getReg_q, hnz, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Cpu.undefBit]
  rw [heq]; dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change Value.isZero .q (s.regs.get dst >>> Flags.shiftCount .q amt) = _
    simp only [Value.isZero, trunc_q]
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact beq_iff_eq
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_shift_shl (dst : GPR) (amt : BitVec 8)
    (hamt : 0 < Flags.shiftCount .q amt ∧ Flags.shiftCount .q amt < 64)
    (s : Cpu) (hlive : s.ms = none) :
    let n := Flags.shiftCount .q amt
    let res := s.regs.get dst <<< n
    let s' := X86.step ⟨.shift .shl .q (.reg dst) (.imm8 amt), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = res ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have hnz : Flags.shiftCount .q amt ≠ 0 := by omega
  dsimp only
  have heq : X86.step ⟨.shift .shl .q (.reg dst) (.imm8 amt), 4⟩ s =
      let n := Flags.shiftCount .q amt
      let a := s.regs.get dst
      let res := a <<< n
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shl .q a res n
          s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setReg
        .q dst res).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      getReg_q, hnz, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Cpu.undefBit]
  rw [heq]; dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_lea_rbp1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rbp + 1#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step i39 s = (s.setReg .q .rsi (s.regs.get .rbp + 1#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_test_rr (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = 0#64) ∧
    s'.regs = s.regs := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s =
      let res := Value.trunc .q (s.getReg .q r &&& s.getReg .q r)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  have hand : Value.trunc .q (s.getReg .q r &&& s.getReg .q r) = s.regs.get r := by
    rw [getReg_q, BitVec.and_self, trunc_q]
  rw [heq, hand]
  refine ⟨hlive, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]
  · simp [Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult, Value.isZero]
    apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]

private theorem step_jcc_ne (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcanon : s.flags.zf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ne d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = if s.flags.zf = false then s.rip + 2#64 + d else s.rip + 2#64 := by
  have hstop := stopped_of_live hlive
  by_cases hzf : s.flags.zf = false
  · have hc := hcanon hzf
    simp [X86.step, hstop, Cc.eval, hzf, Cpu.setRipChecked, hc]; exact hlive
  · have htrue : s.flags.zf = true := by cases h : s.flags.zf <;> simp_all
    simp [X86.step, hstop, Cc.eval, htrue]; exact hlive

private theorem step_jcc_e (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcanon : s.flags.zf = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .e d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = if s.flags.zf = true then s.rip + 2#64 + d else s.rip + 2#64 := by
  have hstop := stopped_of_live hlive
  by_cases hzf : s.flags.zf = true
  · have hc := hcanon hzf
    simp [X86.step, hstop, Cc.eval, hzf, Cpu.setRipChecked, hc]; exact hlive
  · have hfalse : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    simp [X86.step, hstop, Cc.eval, hfalse]; exact hlive

private theorem step_call_rel (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_jmp_rel (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jmp (.rel d), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = s.rip + BitVec.ofNat 64 len + d := by
  have hstop := stopped_of_live hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]; exact hlive

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i61 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step i61 s =
      let s1 := s.undefBit.2
      ((s1.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) s.undefBit.1 s.flags)).setReg
        .d .rax (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i71 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step i71 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ### Callee `lantern_is_within_slot_range` Trace Properties -/

private def satSlotTime (m : Lantern.Reference.Memory) (store sVal : Nat) : Nat :=
  min (sVal * slotDurationMs m store + genesisTimeMs m store) (2 ^ 64 - 1)

private def satWithDisp (x disp : Nat) : Nat :=
  min (x + disp) (2 ^ 64 - 1)

private def iwsrSlotTimeSteps (m : Lantern.Reference.Memory) (store sVal : Nat) : Nat :=
  if 2 ^ 64 ≤ sVal * slotDurationMs m store then 4
  else if 2 ^ 64 ≤ sVal * slotDurationMs m store + genesisTimeMs m store then 6
  else 5

private def iwsrSlotTimeReads (store : Val) (m : Lantern.Reference.Memory) (storeNat sVal : Nat) :
    List DataAccess :=
  if 2 ^ 64 ≤ sVal * slotDurationMs m storeNat then [⟨false, store + 0x1a0#64, 8⟩]
  else [⟨false, store + 0x1a0#64, 8⟩, ⟨false, store + 0x10#64, 8⟩]

private def iwsrWithDisp2Steps (m : Lantern.Reference.Memory) (store endSat : Nat) : Nat :=
  if 2 ^ 64 ≤ endSat + disparity m store then 5 else 4

def iwsrSteps (m : Lantern.Reference.Memory) (store slot slot_range cur : Nat) : Nat :=
  let s1 := 1 + iwsrSlotTimeSteps m store slot + 4 + 2
  if cur + disparity m store < slot * slotDurationMs m store + genesisTimeMs m store then s1 + 2
  else if 2 ^ 64 ≤ slot + slot_range then s1 + 2 + 2
  else if 2 ^ 64 ≤ slot + slot_range + 1 then s1 + 4 + 2
  else
    let after := slot + slot_range + 1
    let endSat := satSlotTime m store after
    s1 + 4 + iwsrSlotTimeSteps m store after + iwsrWithDisp2Steps m store endSat + 2 + 2

def iwsrReads (storeAddr : Val) (m : Lantern.Reference.Memory) (store slot slot_range cur : Nat) :
    List DataAccess :=
  let r1 := iwsrSlotTimeReads storeAddr m store slot ++ [⟨false, storeAddr + 0x280#64, 8⟩]
  if cur + disparity m store < slot * slotDurationMs m store + genesisTimeMs m store then r1
  else if 2 ^ 64 ≤ slot + slot_range then r1
  else if 2 ^ 64 ≤ slot + slot_range + 1 then r1
  else
    let after := slot + slot_range + 1
    r1 ++ iwsrSlotTimeReads storeAddr m store after ++ [⟨false, storeAddr + 0x280#64, 8⟩]

private theorem mulOverflow_iff (x y : BitVec 64) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  unfold Value.mulOverflow Value.mulPair
  rw [uval_q, uval_q]
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hbv : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) = 0#64 ↔
      (x.toNat * y.toNat) / 2 ^ 64 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using this
    · intro h; simp [h]
  by_cases hge : 2 ^ 64 ≤ x.toNat * y.toNat
  · have hpos : 0 < (x.toNat * y.toNat) / 2 ^ 64 := Nat.div_pos hge (by decide)
    have hne : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) ≠ 0#64 := fun h => by
      have := hbv.mp h; omega
    simp [hge, hne]
  · have hz : (x.toNat * y.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
    simp [show ¬(2 ^ 64 ≤ x.toNat * y.toNat) from hge, hbv.mpr hz]

private theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]

private theorem c1_step_mov_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_rr dst src len s hlive
  exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem c1_step_mul_dur (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s =
      let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem c1_step_add_mem (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.mem.readSize .q (s.regs.get .rdi + disp)
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get .rdi + disp)
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c1_step_add_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.regs.get src
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      let a := s.getReg .q dst
      let b := s.getReg .q src
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c1_step_add_ri (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + v.toNat) ∧
    s'.regs.get dst = a + v ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s =
      let a := s.getReg .q dst
      ((s.setFlags (Flags.add .q a v s.flags)).setReg .q dst (Flags.addResult .q a v)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c1_step_cmp_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.regs.get src
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = decide (a.toNat < b.toNat) ∧ s'.regs = s.regs := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setFlags]
  rw [heq]
  simp only [Flags.sub, Flags.subCF, uval_q, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1_step_jcc_b (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcanon : s.flags.cf = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .b d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = if s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64 := by
  have hstop := stopped_of_live hlive
  by_cases hcf : s.flags.cf = true
  · have hc := hcanon hcf
    simp [X86.step, hstop, Cc.eval, hcf, Cpu.setRipChecked, hc]; exact hlive
  · have hfalse : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    simp [X86.step, hstop, Cc.eval, hfalse]; exact hlive

private theorem c1_step_jcc_ae (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcanon : s.flags.cf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ae d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = if s.flags.cf then s.rip + 2#64 else s.rip + 2#64 + d := by
  have hstop := stopped_of_live hlive
  by_cases hcf : s.flags.cf = true
  · simp [X86.step, hstop, Cc.eval, hcf]; exact hlive
  · have hfalse : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    have hc := hcanon hfalse
    simp [X86.step, hstop, Cc.eval, hfalse, Cpu.setRipChecked, hc]; exact hlive

private theorem c1_step_mov_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧ s'.regs.get dst = v ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s =
      (s.setReg .q dst v).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem c1_step_mov_d_one (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags = s.flags ∧ s'.regs.get .rax = 1#64 := by
  have h := step_mov_d_imm .rax 1#64 5 s hlive
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.1]; decide

private theorem c1_step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags = s.flags ∧ s'.regs.get .rsp = s.regs.get .rsp + 8 := by
  have hstop := stopped_of_live hlive
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_⟩
  rw [Cpu.setRip_regs, setReg_q_same]

private theorem u64At_of_sameMem (m1 m2 : Lantern.Reference.Memory) (base : Nat)
    (_hfit : Fits base 8) (heq : ∀ k < 8, m1 (addr (base + k)) = m2 (addr (base + k))) :
    u64At m1 base = u64At m2 base := by
  unfold u64At
  have hstep : ∀ w k, k + w ≤ 8 → readLE m1 (base + k) w = readLE m2 (base + k) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      rw [heq k (by omega)]
      have htail := ih (k + 1) (by omega)
      rw [← Nat.add_assoc] at htail
      rw [htail]
  exact hstep 8 0 (by omega)

private theorem readSize_q_within {mem : Mem} {m : Lantern.Reference.Memory} {storeNat off : Nat}
    (hfit : Fits storeNat STORE_FIXED) (hoff : off + 8 ≤ STORE_FIXED)
    (hmem : ∀ p, Within storeNat STORE_FIXED p → mem.read p = m p) :
    mem.readSize .q (addr (storeNat + off)) = BitVec.ofNat 64 (u64At m (storeNat + off)) := by
  have hfit8 : Fits (storeNat + off) 8 := by
    dsimp only [Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
      IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE] at hfit hoff ⊢
    omega
  rw [readSize_q_eq_ofNat_u64At mem mem.read (storeNat + off) (fun _ => rfl) hfit8]
  congr 1
  apply u64At_of_sameMem mem.read m (storeNat + off) hfit8
  intro k hk
  apply hmem
  change Within storeNat STORE_FIXED (addr (storeNat + off + k))
  dsimp only [Within, Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
    IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE] at hfit hoff ⊢
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem c1_slotTime_trace_info
    {c1Base : Val} {m : Lantern.Reference.Memory} {storeNat sVal curNat rangeNat : Nat}
    (hload : bytesLoaded c1Bytes c1Base s0.mem)
    (hstore_fit : Fits storeNat STORE_FIXED)
    (hmem_store : ∀ p, Within storeNat STORE_FIXED p → s0.mem.read p = m p)
    (off : Nat) (hoff : off = 3 ∨ off = 66)
    (hsVal : sVal < 2 ^ 64)
    (hlive : s0.ms = none)
    (hrip : s0.rip = c1Base + BitVec.ofNat 64 off)
    (hrdi : s0.regs.get .rdi = addr storeNat)
    (hrsi : s0.regs.get .rsi = BitVec.ofNat 64 sVal)
    (hrcx : s0.regs.get .rcx = addr curNat)
    (hr9 : s0.regs.get .r9 = addr rangeNat) :
    ∃ tr sOut,
      Run (fetchAt c1Bytes c1InstrAt c1Base) s0 tr sOut ∧
      sOut.ms = none ∧ sOut.mem = s0.mem ∧
      sOut.rip = c1Base + BitVec.ofNat 64 (off + 25) ∧
      sOut.regs.get .rax = BitVec.ofNat 64 (satSlotTime m storeNat sVal) ∧
      sOut.regs.get .rdi = addr storeNat ∧
      sOut.regs.get .rsi = BitVec.ofNat 64 sVal ∧
      sOut.regs.get .rcx = addr curNat ∧
      sOut.regs.get .r9 = addr rangeNat ∧
      sOut.regs.get .rsp = s0.regs.get .rsp ∧
      tr.length = iwsrSlotTimeSteps m storeNat sVal ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == false) =
        iwsrSlotTimeReads (addr storeNat) m storeNat sVal ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == true) = [] ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        x.1.regs.get .rsp = s0.regs.get .rsp) := by
  have hdur_fit : Fits (storeNat + STORE_SLOT_DURATION_MS) 8 := by
    dsimp only [Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
      IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE,
      STORE_SLOT_DURATION_MS, IsWithinSlotRange.STORE_SLOT_DURATION_MS,
      CONFIG_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at hstore_fit ⊢
    omega
  have hgen_fit : Fits (storeNat + STORE_GENESIS_TIME_MS) 8 := by
    dsimp only [Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
      IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE,
      STORE_GENESIS_TIME_MS, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at hstore_fit ⊢
    omega
  have hadd_dur : addr storeNat + 0x1a0#64 = addr (storeNat + STORE_SLOT_DURATION_MS) :=
    addr_add_nat storeNat 416 (by
      dsimp only [Fits, STORE_SLOT_DURATION_MS, IsWithinSlotRange.STORE_SLOT_DURATION_MS,
        STORE_CONFIG, IsWithinSlotRange.STORE_CONFIG, CONFIG_SLOT_DURATION_MS,
        IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at hdur_fit; omega)
  have hadd_gen : addr storeNat + 0x10#64 = addr (storeNat + STORE_GENESIS_TIME_MS) :=
    addr_add_nat storeNat 16 (by
      dsimp only [Fits, STORE_GENESIS_TIME_MS, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at hgen_fit; omega)
  have hdur_eq : s0.mem.readSize .q (addr (storeNat + STORE_SLOT_DURATION_MS)) =
      BitVec.ofNat 64 (slotDurationMs m storeNat) :=
    readSize_q_within hstore_fit (by decide) hmem_store
  have hgen_eq : s0.mem.readSize .q (addr (storeNat + STORE_GENESIS_TIME_MS)) =
      BitVec.ofNat 64 (genesisTimeMs m storeNat) :=
    readSize_q_within hstore_fit (by decide) hmem_store
  have hf_off : ∀ k i_k len_k,
      c1InstrAt (off + k) = some i_k → i_k.len = len_k → off + k + len_k ≤ 127 →
      ∀ s_k, s_k.mem = s0.mem → s_k.rip = c1Base + BitVec.ofNat 64 (off + k) →
        fetchAt c1Bytes c1InstrAt c1Base s_k = some i_k := by
    intro k i_k len_k hi hlen hfit s_k hmem_k hrip_k
    have hl_k : bytesLoaded c1Bytes c1Base s_k.mem := by rw [hmem_k]; exact hload
    exact fetchAt_of_loaded c1Bytes c1InstrAt c1Base s_k (off + k) i_k hl_k hrip_k hi (by rw [c1Bytes_size, hlen]; exact hfit)
  let ins0 : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  have hci0 : c1InstrAt (off + 0) = some ins0 := by rcases hoff with rfl | rfl <;> rfl
  have hf0 := hf_off 0 ins0 3 hci0 rfl (by rcases hoff with rfl | rfl <;> decide) s0 rfl
    (by simpa [BitVec.add_zero] using hrip)
  let s1 := X86.step ins0 s0
  have hs1 := c1_step_mov_reg .rax .rsi 3 s0 hlive
  have hrip1 : s1.rip = c1Base + BitVec.ofNat 64 (off + 3) := by
    change (X86.step ins0 s0).rip = _; rw [hs1.2.2.1, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrax1 : s1.regs.get .rax = BitVec.ofNat 64 sVal := by
    change (X86.step ins0 s0).regs.get .rax = _; rw [hs1.2.2.2.2.1, hrsi]
  let ins3 : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
  have hci3 : c1InstrAt (off + 3) = some ins3 := by rcases hoff with rfl | rfl <;> rfl
  have hf3 := hf_off 3 ins3 7 hci3 rfl (by rcases hoff with rfl | rfl <;> decide) s1 hs1.2.1 hrip1
  let s2 := X86.step ins3 s1
  have hs2 := c1_step_mul_dur s1 hs1.1
  have hrdi1 : s1.regs.get .rdi = addr storeNat := by rw [hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hrip2 : s2.rip = c1Base + BitVec.ofNat 64 (off + 10) := by
    change (X86.step ins3 s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha_mul : s1.mem.readSize .q (s1.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m storeNat) := by
    rw [hs1.2.1, hrdi1, hadd_dur, hdur_eq]
  have hcf2 : s2.flags.cf = decide (2 ^ 64 ≤ sVal * slotDurationMs m storeNat) := by
    change (X86.step ins3 s1).flags.cf = _; rw [hs2.2.2.2.2.1, hrax1, ha_mul, mulOverflow_iff]
    have h1 : (BitVec.ofNat 64 sVal).toNat = sVal := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal]
    have h2 : (BitVec.ofNat 64 (slotDurationMs m storeNat)).toNat = slotDurationMs m storeNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m storeNat)]
    rw [h1, h2]
  let ins10 : Instr := ⟨.jcc .b 6#64, 2⟩
  have hci10 : c1InstrAt (off + 10) = some ins10 := by rcases hoff with rfl | rfl <;> rfl
  have hf10 := hf_off 10 ins10 2 hci10 rfl (by rcases hoff with rfl | rfl <;> decide) s2 (hs2.2.1.trans hs1.2.1) hrip2
  let s3 := X86.step ins10 s2
  have hcan10 : s2.flags.cf = true → canonical (s2.rip + 2#64 + 6#64) = true := fun _ => by
    rw [hrip2, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload (off + 18) (by rw [c1Bytes_size]; rcases hoff with rfl | rfl <;> decide)
  have hs3 := c1_step_jcc_b 6#64 s2 hs2.1 hcan10
  have hacc0 : accessOf ins0 s0 = [] := rfl
  have hacc3 : accessOf ins3 s1 = [⟨false, addr storeNat + 0x1a0#64, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi1, ins3]
  have hacc10 : accessOf ins10 s2 = [] := rfl
  have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := hs1.2.2.2.2.2 _ (by decide)
  have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs2.2.2.2.2.2.2 _ (by decide) (by decide), hrsp1]
  have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3.2.2.2.1, hrsp2]
  have hrdi2 : s2.regs.get .rdi = addr storeNat := by
    rw [hs2.2.2.2.2.2.2 _ (by decide) (by decide), hrdi1]
  have hrsi2 : s2.regs.get .rsi = BitVec.ofNat 64 sVal := by
    rw [hs2.2.2.2.2.2.2 _ (by decide) (by decide), hs1.2.2.2.2.2 _ (by decide), hrsi]
  have hrcx2 : s2.regs.get .rcx = addr curNat := by
    rw [hs2.2.2.2.2.2.2 _ (by decide) (by decide), hs1.2.2.2.2.2 _ (by decide), hrcx]
  have hr9_2 : s2.regs.get .r9 = addr rangeNat := by
    rw [hs2.2.2.2.2.2.2 _ (by decide) (by decide), hs1.2.2.2.2.2 _ (by decide), hr9]
  by_cases hmul_ov : 2 ^ 64 ≤ sVal * slotDurationMs m storeNat
  · have hcf_t : s2.flags.cf = true := by rw [hcf2]; exact decide_eq_true hmul_ov
    have hrip3 : s3.rip = c1Base + BitVec.ofNat 64 (off + 18) := by
      change (X86.step ins10 s2).rip = _
      rw [hs3.2.2.2.2, hcf_t]; simp only [↓reduceIte]; rw [hrip2,
        BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    let ins18 : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
    have hci18 : c1InstrAt (off + 18) = some ins18 := by rcases hoff with rfl | rfl <;> rfl
    have hf18 := hf_off 18 ins18 7 hci18 rfl (by rcases hoff with rfl | rfl <;> decide) s3 (by rw [hs3.2.1, hs2.2.1, hs1.2.1]) hrip3
    let s4 := X86.step ins18 s3
    have hs4 := c1_step_mov_imm .rax 0xffffffffffffffff#64 7 s3 hs3.1
    have hacc18 : accessOf ins18 s3 = [] := rfl
    have hsat : satSlotTime m storeNat sVal = 2 ^ 64 - 1 := by
      unfold satSlotTime
      have hpos : 0 < slotDurationMs m storeNat :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hmul_ov; omega)
      omega
    refine ⟨[(s0.rip, ins0), (s1.rip, ins3), (s2.rip, ins10), (s3.rip, ins18)], s4,
      .step hlive hf0 (.step hs1.1 hf3 (.step hs2.1 hf10 (.step hs3.1 hf18 (.nil _)))),
      hs4.1, by rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
      by change (X86.step ins18 s3).rip = _; rw [hs4.2.2.1, hrip3, BitVec.add_assoc, ← BitVec.ofNat_add],
      by change (X86.step ins18 s3).regs.get .rax = _; rw [hs4.2.2.2.2.1, hsat],
      by rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrdi2],
      by rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrsi2],
      by rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrcx2],
      by rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hr9_2],
      by rw [hs4.2.2.2.2.2 _ (by decide), hrsp3],
      by simp [iwsrSlotTimeSteps, hmul_ov],
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ accessOf ins18 s3))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc18]; simp [iwsrSlotTimeReads, hmul_ov],
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ accessOf ins18 s3))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc18]; rfl,
      ?_⟩
    intro x hx
    simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3⟩
  · have hmul_lt : sVal * slotDurationMs m storeNat < 2 ^ 64 := Nat.lt_of_not_le hmul_ov
    have hcf_f : s2.flags.cf = false := by rw [hcf2]; exact decide_eq_false (by omega)
    have hrip3 : s3.rip = c1Base + BitVec.ofNat 64 (off + 12) := by
      change (X86.step ins10 s2).rip = _
      rw [hs3.2.2.2.2, hcf_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrax2 : s2.regs.get .rax = BitVec.ofNat 64 (sVal * slotDurationMs m storeNat) := by
      change (X86.step ins3 s1).regs.get .rax = _
      rw [hs2.2.2.2.2.2.1, hrax1, ha_mul, mulPair_fst_toNat _ _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (slotDurationMs_lt m storeNat)]; exact hmul_lt)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (slotDurationMs_lt m storeNat)]
    have hrax3 : s3.regs.get .rax = BitVec.ofNat 64 (sVal * slotDurationMs m storeNat) := by
      rw [hs3.2.2.2.1, hrax2]
    let ins12 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
    have hci12 : c1InstrAt (off + 12) = some ins12 := by rcases hoff with rfl | rfl <;> rfl
    have hf12 := hf_off 12 ins12 4 hci12 rfl (by rcases hoff with rfl | rfl <;> decide) s3 (by rw [hs3.2.1, hs2.2.1, hs1.2.1]) hrip3
    let s4 := X86.step ins12 s3
    have hs4 := c1_step_add_mem .rax 0x10#64 4 s3 hs3.1
    have hrip4 : s4.rip = c1Base + BitVec.ofNat 64 (off + 16) := by
      change (X86.step ins12 s3).rip = _; rw [hs4.2.2.1, hrip3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha_add : s3.mem.readSize .q (s3.regs.get .rdi + 0x10#64) = BitVec.ofNat 64 (genesisTimeMs m storeNat) := by
      rw [hs3.2.1, hs2.2.1, hs1.2.1, hs3.2.2.2.1, hrdi2, hadd_gen, hgen_eq]
    have hcf4 : s4.flags.cf = decide (2 ^ 64 ≤ sVal * slotDurationMs m storeNat + genesisTimeMs m storeNat) := by
      change (X86.step ins12 s3).flags.cf = _
      rw [hs4.2.2.2.2.1, hrax3, ha_add]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (genesisTimeMs_lt m storeNat)]
    have hacc12 : accessOf ins12 s3 = [⟨false, addr storeNat + 0x10#64, 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, ins12]
      rw [hs3.2.2.2.1, hrdi2]; simp [BitVec.add_zero]
    let ins16 : Instr := ⟨.jcc .ae 7#64, 2⟩
    have hci16 : c1InstrAt (off + 16) = some ins16 := by rcases hoff with rfl | rfl <;> rfl
    have hf16 := hf_off 16 ins16 2 hci16 rfl (by rcases hoff with rfl | rfl <;> decide) s4 (by rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]) hrip4
    let s5 := X86.step ins16 s4
    have hcan16 : s4.flags.cf = false → canonical (s4.rip + 2#64 + 7#64) = true := fun _ => by
      rw [hrip4, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload (off + 25) (by rw [c1Bytes_size]; rcases hoff with rfl | rfl <;> decide)
    have hs5 := c1_step_jcc_ae 7#64 s4 hs4.1 hcan16
    have hacc16 : accessOf ins16 s4 = [] := rfl
    have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by rw [hs4.2.2.2.2.2.2 _ (by decide), hrsp3]
    have hrsp5 : s5.regs.get .rsp = s0.regs.get .rsp := by rw [hs5.2.2.2.1, hrsp4]
    have hrdi4 : s4.regs.get .rdi = addr storeNat := by rw [hs4.2.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrdi2]
    have hrsi4 : s4.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs4.2.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrsi2]
    have hrcx4 : s4.regs.get .rcx = addr curNat := by rw [hs4.2.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hrcx2]
    have hr9_4 : s4.regs.get .r9 = addr rangeNat := by rw [hs4.2.2.2.2.2.2 _ (by decide), hs3.2.2.2.1, hr9_2]
    by_cases hadd_ov : 2 ^ 64 ≤ sVal * slotDurationMs m storeNat + genesisTimeMs m storeNat
    · have hcf4_t : s4.flags.cf = true := by rw [hcf4]; exact decide_eq_true hadd_ov
      have hrip5 : s5.rip = c1Base + BitVec.ofNat 64 (off + 18) := by
        change (X86.step ins16 s4).rip = _
        rw [hs5.2.2.2.2, hcf4_t]; simp only [↓reduceIte]; rw [hrip4, BitVec.add_assoc, ← BitVec.ofNat_add]
      let ins18 : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
      have hci18 : c1InstrAt (off + 18) = some ins18 := by rcases hoff with rfl | rfl <;> rfl
      have hf18 := hf_off 18 ins18 7 hci18 rfl (by rcases hoff with rfl | rfl <;> decide) s5 (by rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]) hrip5
      let s6 := X86.step ins18 s5
      have hs6 := c1_step_mov_imm .rax 0xffffffffffffffff#64 7 s5 hs5.1
      have hacc18 : accessOf ins18 s5 = [] := rfl
      have hsat : satSlotTime m storeNat sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
      refine ⟨[(s0.rip, ins0), (s1.rip, ins3), (s2.rip, ins10), (s3.rip, ins12), (s4.rip, ins16), (s5.rip, ins18)], s6,
        .step hlive hf0 (.step hs1.1 hf3 (.step hs2.1 hf10 (.step hs3.1 hf12 (.step hs4.1 hf16 (.step hs5.1 hf18 (.nil _)))))),
        hs6.1, by rw [hs6.2.1, hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
        by change (X86.step ins18 s5).rip = _; rw [hs6.2.2.1, hrip5, BitVec.add_assoc, ← BitVec.ofNat_add],
        by change (X86.step ins18 s5).regs.get .rax = _; rw [hs6.2.2.2.2.1, hsat],
        by rw [hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.1, hrdi4],
        by rw [hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.1, hrsi4],
        by rw [hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.1, hrcx4],
        by rw [hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.1, hr9_4],
        by rw [hs6.2.2.2.2.2 _ (by decide), hrsp5],
        by simp [iwsrSlotTimeSteps, hmul_ov, hadd_ov],
        by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ (accessOf ins12 s3 ++ (accessOf ins16 s4 ++ accessOf ins18 s5))))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc12, hacc16, hacc18]; simp [iwsrSlotTimeReads, hmul_ov],
        by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ (accessOf ins12 s3 ++ (accessOf ins16 s4 ++ accessOf ins18 s5))))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc12, hacc16, hacc18]; rfl,
        ?_⟩
      intro x hx
      simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3 | exact hrsp4 | exact hrsp5⟩
    · have hadd_lt : sVal * slotDurationMs m storeNat + genesisTimeMs m storeNat < 2 ^ 64 :=
        Nat.lt_of_not_le hadd_ov
      have hcf4_f : s4.flags.cf = false := by rw [hcf4]; exact decide_eq_false (by omega)
      have hrip5 : s5.rip = c1Base + BitVec.ofNat 64 (off + 25) := by
        change (X86.step ins16 s4).rip = _
        rw [hs5.2.2.2.2, hcf4_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip4, BitVec.add_assoc, ← BitVec.ofNat_add,
          BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsat : satSlotTime m storeNat sVal = sVal * slotDurationMs m storeNat + genesisTimeMs m storeNat := by
        unfold satSlotTime; omega
      have hrax5 : s5.regs.get .rax = BitVec.ofNat 64 (satSlotTime m storeNat sVal) := by
        rw [hs5.2.2.2.1]
        change (X86.step ins12 s3).regs.get .rax = _
        rw [hs4.2.2.2.2.2.1, hrax3, ha_add, hsat, ← BitVec.ofNat_add]
      refine ⟨[(s0.rip, ins0), (s1.rip, ins3), (s2.rip, ins10), (s3.rip, ins12), (s4.rip, ins16)], s5,
        .step hlive hf0 (.step hs1.1 hf3 (.step hs2.1 hf10 (.step hs3.1 hf12 (.step hs4.1 hf16 (.nil _))))),
        hs5.1, by rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
        hrip5, hrax5,
        by rw [hs5.2.2.2.1, hrdi4], by rw [hs5.2.2.2.1, hrsi4],
        by rw [hs5.2.2.2.1, hrcx4], by rw [hs5.2.2.2.1, hr9_4], hrsp5,
        by simp [iwsrSlotTimeSteps, hmul_ov, hadd_ov],
        by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ (accessOf ins12 s3 ++ accessOf ins16 s4)))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc12, hacc16]; simp [iwsrSlotTimeReads, hmul_ov],
        by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins0 s0 ++ (accessOf ins3 s1 ++ (accessOf ins10 s2 ++ (accessOf ins12 s3 ++ accessOf ins16 s4)))).filter _ = _; rw [hacc0, hacc3, hacc10, hacc12, hacc16]; rfl,
        ?_⟩
      intro x hx
      simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3 | exact hrsp4⟩

private theorem c1_withDisp1_trace_info
    {c1Base : Val} {m : Lantern.Reference.Memory} {storeNat curNat : Nat}
    (hload : bytesLoaded c1Bytes c1Base s0.mem)
    (hstore_fit : Fits storeNat STORE_FIXED)
    (hmem_store : ∀ p, Within storeNat STORE_FIXED p → s0.mem.read p = m p)
    (hclk : curNat + disparity m storeNat < 2 ^ 64)
    (hcur : curNat < 2 ^ 64)
    (hlive : s0.ms = none) (hrip : s0.rip = c1Base + 28#64)
    (hrdi : s0.regs.get .rdi = addr storeNat)
    (hrcx : s0.regs.get .rcx = addr curNat) :
    ∃ tr sOut,
      Run (fetchAt c1Bytes c1InstrAt c1Base) s0 tr sOut ∧
      sOut.ms = none ∧ sOut.mem = s0.mem ∧ sOut.rip = c1Base + 50#64 ∧
      sOut.regs.get .rdx = BitVec.ofNat 64 (curNat + disparity m storeNat) ∧
      sOut.regs.get .r8 = s0.regs.get .rax ∧
      sOut.regs.get .rdi = addr storeNat ∧
      sOut.regs.get .rsi = s0.regs.get .rsi ∧
      sOut.regs.get .rcx = addr curNat ∧
      sOut.regs.get .r9 = s0.regs.get .r9 ∧
      sOut.regs.get .rsp = s0.regs.get .rsp ∧
      tr.length = 4 ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == false) =
        [⟨false, addr storeNat + 0x280#64, 8⟩] ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == true) = [] ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        x.1.regs.get .rsp = s0.regs.get .rsp) := by
  have hdisp_fit : Fits (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    dsimp only [Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
      IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE,
      STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hstore_fit ⊢
    omega
  have hadd_disp : addr storeNat + 0x280#64 = addr (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat storeNat 640 (by
      dsimp only [Fits, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
        STORE_CONFIG, IsWithinSlotRange.STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
        IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hdisp_fit; omega)
  have hdisp_eq : s0.mem.readSize .q (addr (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) =
      BitVec.ofNat 64 (disparity m storeNat) :=
    readSize_q_within hstore_fit (by decide) hmem_store
  let ins28 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  let ins31 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
  let ins34 : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
  let ins41 : Instr := ⟨.jcc .ae 7#64, 2⟩
  have hf28 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s0 28 ins28 hload hrip rfl (by rw [c1Bytes_size]; decide)
  let s1 := X86.step ins28 s0; have hs1 := c1_step_mov_reg .r8 .rax 3 s0 hlive
  have hrip1 : s1.rip = c1Base + 31#64 := by change (X86.step ins28 s0).rip = _; rw [hs1.2.2.1, hrip, BitVec.add_assoc]; rfl
  have hf31 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s1 31 ins31 (hs1.2.1 ▸ hload) hrip1 rfl (by rw [c1Bytes_size]; decide)
  let s2 := X86.step ins31 s1; have hs2 := c1_step_mov_reg .rdx .rcx 3 s1 hs1.1
  have hrip2 : s2.rip = c1Base + 34#64 := by change (X86.step ins31 s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc]; rfl
  have hf34 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s2 34 ins34 (hs2.2.1 ▸ hs1.2.1 ▸ hload) hrip2 rfl (by rw [c1Bytes_size]; decide)
  let s3 := X86.step ins34 s2; have hs3 := c1_step_add_mem .rdx 0x280#64 7 s2 hs2.1
  have hrip3 : s3.rip = c1Base + 41#64 := by change (X86.step ins34 s2).rip = _; rw [hs3.2.2.1, hrip2, BitVec.add_assoc]; rfl
  have hrdi2 : s2.regs.get .rdi = addr storeNat := by
    rw [hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hrdx2 : s2.regs.get .rdx = addr curNat := by
    change (X86.step ins31 s1).regs.get .rdx = _; rw [hs2.2.2.2.2.1, hs1.2.2.2.2.2 _ (by decide), hrcx]
  have ha_disp : s2.mem.readSize .q (s2.regs.get .rdi + 0x280#64) = BitVec.ofNat 64 (disparity m storeNat) := by
    rw [hs2.2.1, hs1.2.1, hrdi2, hadd_disp, hdisp_eq]
  have hcf3 : s3.flags.cf = false := by
    change (X86.step ins34 s2).flags.cf = false
    rw [hs3.2.2.2.2.1, hrdx2, ha_disp]
    have h1 : (addr curNat).toNat = curNat := by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur]
    have h2 : (BitVec.ofNat 64 (disparity m storeNat)).toNat = disparity m storeNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m storeNat)]
    rw [h1, h2]; exact decide_eq_false (by omega)
  have hf41 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s3 41 ins41 (hs3.2.1 ▸ hs2.2.1 ▸ hs1.2.1 ▸ hload) hrip3 rfl (by rw [c1Bytes_size]; decide)
  let s4 := X86.step ins41 s3
  have hcan41 : s3.flags.cf = false → canonical (s3.rip + 2#64 + 7#64) = true := fun _ => by
    rw [hrip3, BitVec.add_assoc, BitVec.add_assoc, show (41#64 + (2#64 + 7#64) : Val) = BitVec.ofNat 64 50 from rfl]
    exact bytesLoaded_canonical_at hload 50 (by rw [c1Bytes_size]; decide)
  have hs4 := c1_step_jcc_ae 7#64 s3 hs3.1 hcan41
  have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := hs1.2.2.2.2.2 _ (by decide)
  have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2.2.2.2.2.2 _ (by decide), hrsp1]
  have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3.2.2.2.2.2.2 _ (by decide), hrsp2]
  have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by rw [hs4.2.2.2.1, hrsp3]
  have hacc28 : accessOf ins28 s0 = [] := rfl
  have hacc31 : accessOf ins31 s1 = [] := rfl
  have hacc34 : accessOf ins34 s2 = [⟨false, addr storeNat + 0x280#64, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi2, ins34]
  have hacc41 : accessOf ins41 s3 = [] := rfl
  refine ⟨[(s0.rip, ins28), (s1.rip, ins31), (s2.rip, ins34), (s3.rip, ins41)], s4,
    .step hlive hf28 (.step hs1.1 hf31 (.step hs2.1 hf34 (.step hs3.1 hf41 (.nil _)))),
    hs4.1, by rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
    by change (X86.step ins41 s3).rip = _; rw [hs4.2.2.2.2, hcf3]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip3, BitVec.add_assoc, BitVec.add_assoc]; rfl,
    by rw [hs4.2.2.2.1]; change (X86.step ins34 s2).regs.get .rdx = _; rw [hs3.2.2.2.2.2.1, hrdx2, ha_disp]; unfold addr; rw [← BitVec.ofNat_add],
    by rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide)]; change (X86.step ins28 s0).regs.get .r8 = _; rw [hs1.2.2.2.2.1],
    by rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hrdi2],
    by rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)],
    by rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrcx],
    by rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)],
    hrsp4, rfl,
    by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins28 s0 ++ (accessOf ins31 s1 ++ (accessOf ins34 s2 ++ accessOf ins41 s3))).filter _ = _; rw [hacc28, hacc31, hacc34, hacc41]; rfl,
    by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins28 s0 ++ (accessOf ins31 s1 ++ (accessOf ins34 s2 ++ accessOf ins41 s3))).filter _ = _; rw [hacc28, hacc31, hacc34, hacc41]; rfl,
    ?_⟩
  intro x hx
  simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3⟩

private theorem c1_withDisp2_trace_info
    {c1Base : Val} {m : Lantern.Reference.Memory} {storeNat curNat endSat : Nat}
    (hload : bytesLoaded c1Bytes c1Base s0.mem)
    (hstore_fit : Fits storeNat STORE_FIXED)
    (hmem_store : ∀ p, Within storeNat STORE_FIXED p → s0.mem.read p = m p)
    (hendSat : endSat < 2 ^ 64)
    (hlive : s0.ms = none) (hrip : s0.rip = c1Base + 91#64)
    (hrdi : s0.regs.get .rdi = addr storeNat)
    (hrax : s0.regs.get .rax = BitVec.ofNat 64 endSat)
    (hrcx : s0.regs.get .rcx = addr curNat) :
    ∃ tr sOut,
      Run (fetchAt c1Bytes c1InstrAt c1Base) s0 tr sOut ∧
      sOut.ms = none ∧ sOut.mem = s0.mem ∧ sOut.rip = c1Base + 113#64 ∧
      sOut.regs.get .rdx = BitVec.ofNat 64 (satWithDisp endSat (disparity m storeNat)) ∧
      sOut.regs.get .rcx = addr curNat ∧
      sOut.regs.get .rsp = s0.regs.get .rsp ∧
      tr.length = iwsrWithDisp2Steps m storeNat endSat ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == false) =
        [⟨false, addr storeNat + 0x280#64, 8⟩] ∧
      (accessList (observe s0 (tr.map Prod.snd))).filter (·.write == true) = [] ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        x.1.regs.get .rsp = s0.regs.get .rsp) := by
  have hdisp_fit : Fits (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    dsimp only [Fits, STORE_FIXED, STORE_CONFIG, IsWithinSlotRange.STORE_FIXED,
      IsWithinSlotRange.STORE_CONFIG, CONFIG_SIZE, IsWithinSlotRange.CONFIG_SIZE,
      STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hstore_fit ⊢
    omega
  have hadd_disp : addr storeNat + 0x280#64 = addr (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat storeNat 640 (by
      dsimp only [Fits, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
        STORE_CONFIG, IsWithinSlotRange.STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
        IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hdisp_fit; omega)
  have hdisp_eq : s0.mem.readSize .q (addr (storeNat + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) =
      BitVec.ofNat 64 (disparity m storeNat) :=
    readSize_q_within hstore_fit (by decide) hmem_store
  let ins91 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  let ins94 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩
  let ins97 : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
  let ins104 : Instr := ⟨.jcc .ae 7#64, 2⟩
  let ins106 : Instr := ⟨.mov .q (.reg .rdx) (.imm 0xffffffffffffffff#64), 7⟩
  have hf91 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s0 91 ins91 hload hrip rfl (by rw [c1Bytes_size]; decide)
  let s1 := X86.step ins91 s0; have hs1 := c1_step_mov_reg .r8 .rax 3 s0 hlive
  have hrip1 : s1.rip = c1Base + 94#64 := by change (X86.step ins91 s0).rip = _; rw [hs1.2.2.1, hrip, BitVec.add_assoc]; rfl
  have hf94 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s1 94 ins94 (hs1.2.1 ▸ hload) hrip1 rfl (by rw [c1Bytes_size]; decide)
  let s2 := X86.step ins94 s1; have hs2 := c1_step_mov_reg .rdx .r8 3 s1 hs1.1
  have hrip2 : s2.rip = c1Base + 97#64 := by change (X86.step ins94 s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc]; rfl
  have hf97 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s2 97 ins97 (hs2.2.1 ▸ hs1.2.1 ▸ hload) hrip2 rfl (by rw [c1Bytes_size]; decide)
  let s3 := X86.step ins97 s2; have hs3 := c1_step_add_mem .rdx 0x280#64 7 s2 hs2.1
  have hrip3 : s3.rip = c1Base + 104#64 := by change (X86.step ins97 s2).rip = _; rw [hs3.2.2.1, hrip2, BitVec.add_assoc]; rfl
  have hrdi2 : s2.regs.get .rdi = addr storeNat := by
    rw [hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hrdx2 : s2.regs.get .rdx = BitVec.ofNat 64 endSat := by
    change (X86.step ins94 s1).regs.get .rdx = _
    rw [hs2.2.2.2.2.1]; change (X86.step ins91 s0).regs.get .r8 = _; rw [hs1.2.2.2.2.1, hrax]
  have ha_disp : s2.mem.readSize .q (s2.regs.get .rdi + 0x280#64) = BitVec.ofNat 64 (disparity m storeNat) := by
    rw [hs2.2.1, hs1.2.1, hrdi2, hadd_disp, hdisp_eq]
  have hcf3 : s3.flags.cf = decide (2 ^ 64 ≤ endSat + disparity m storeNat) := by
    change (X86.step ins97 s2).flags.cf = _
    rw [hs3.2.2.2.2.1, hrdx2, ha_disp]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hendSat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m storeNat)]
  have hf104 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s3 104 ins104 (hs3.2.1 ▸ hs2.2.1 ▸ hs1.2.1 ▸ hload) hrip3 rfl (by rw [c1Bytes_size]; decide)
  let s4 := X86.step ins104 s3
  have hcan104 : s3.flags.cf = false → canonical (s3.rip + 2#64 + 7#64) = true := fun _ => by
    rw [hrip3, BitVec.add_assoc, BitVec.add_assoc, show (104#64 + (2#64 + 7#64) : Val) = BitVec.ofNat 64 113 from rfl]
    exact bytesLoaded_canonical_at hload 113 (by rw [c1Bytes_size]; decide)
  have hs4 := c1_step_jcc_ae 7#64 s3 hs3.1 hcan104
  have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := hs1.2.2.2.2.2 _ (by decide)
  have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2.2.2.2.2.2 _ (by decide), hrsp1]
  have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3.2.2.2.2.2.2 _ (by decide), hrsp2]
  have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by rw [hs4.2.2.2.1, hrsp3]
  have hrcx4 : s4.regs.get .rcx = addr curNat := by
    rw [hs4.2.2.2.1, hs3.2.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrcx]
  have hacc91 : accessOf ins91 s0 = [] := rfl
  have hacc94 : accessOf ins94 s1 = [] := rfl
  have hacc97 : accessOf ins97 s2 = [⟨false, addr storeNat + 0x280#64, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi2, ins97]
  have hacc104 : accessOf ins104 s3 = [] := rfl
  by_cases hov : 2 ^ 64 ≤ endSat + disparity m storeNat
  · have hcf_t : s3.flags.cf = true := by rw [hcf3]; exact decide_eq_true hov
    have hrip4 : s4.rip = c1Base + 106#64 := by
      change (X86.step ins104 s3).rip = _
      rw [hs4.2.2.2.2, hcf_t]; simp only [↓reduceIte]; rw [hrip3, BitVec.add_assoc]; rfl
    have hf106 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s4 106 ins106 (hs4.2.1 ▸ hs3.2.1 ▸ hs2.2.1 ▸ hs1.2.1 ▸ hload) hrip4 rfl (by rw [c1Bytes_size]; decide)
    let s5 := X86.step ins106 s4
    have hs5 := c1_step_mov_imm .rdx 0xffffffffffffffff#64 7 s4 hs4.1
    have hacc106 : accessOf ins106 s4 = [] := rfl
    have hsat : satWithDisp endSat (disparity m storeNat) = 2 ^ 64 - 1 := by unfold satWithDisp; omega
    refine ⟨[(s0.rip, ins91), (s1.rip, ins94), (s2.rip, ins97), (s3.rip, ins104), (s4.rip, ins106)], s5,
      .step hlive hf91 (.step hs1.1 hf94 (.step hs2.1 hf97 (.step hs3.1 hf104 (.step hs4.1 hf106 (.nil _))))),
      hs5.1, by rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
      by change (X86.step ins106 s4).rip = _; rw [hs5.2.2.1, hrip4, BitVec.add_assoc]; rfl,
      by change (X86.step ins106 s4).regs.get .rdx = _; rw [hs5.2.2.2.2.1, hsat],
      by rw [hs5.2.2.2.2.2 _ (by decide), hrcx4],
      by rw [hs5.2.2.2.2.2 _ (by decide), hrsp4],
      by simp [iwsrWithDisp2Steps, hov],
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins91 s0 ++ (accessOf ins94 s1 ++ (accessOf ins97 s2 ++ (accessOf ins104 s3 ++ accessOf ins106 s4)))).filter _ = _; rw [hacc91, hacc94, hacc97, hacc104, hacc106]; rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins91 s0 ++ (accessOf ins94 s1 ++ (accessOf ins97 s2 ++ (accessOf ins104 s3 ++ accessOf ins106 s4)))).filter _ = _; rw [hacc91, hacc94, hacc97, hacc104, hacc106]; rfl,
      ?_⟩
    intro x hx
    simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3 | exact hrsp4⟩
  · have hcf_f : s3.flags.cf = false := by rw [hcf3]; exact decide_eq_false hov
    have hrip4 : s4.rip = c1Base + 113#64 := by
      change (X86.step ins104 s3).rip = _
      rw [hs4.2.2.2.2, hcf_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip3, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hsat : satWithDisp endSat (disparity m storeNat) = endSat + disparity m storeNat := by
      unfold satWithDisp; omega
    have hrdx4 : s4.regs.get .rdx = BitVec.ofNat 64 (satWithDisp endSat (disparity m storeNat)) := by
      rw [hs4.2.2.2.1]; change (X86.step ins97 s2).regs.get .rdx = _
      rw [hs3.2.2.2.2.2.1, hrdx2, ha_disp, hsat, ← BitVec.ofNat_add]
    refine ⟨[(s0.rip, ins91), (s1.rip, ins94), (s2.rip, ins97), (s3.rip, ins104)], s4,
      .step hlive hf91 (.step hs1.1 hf94 (.step hs2.1 hf97 (.step hs3.1 hf104 (.nil _)))),
      hs4.1, by rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1],
      hrip4, hrdx4, hrcx4, hrsp4,
      by simp [iwsrWithDisp2Steps, hov],
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins91 s0 ++ (accessOf ins94 s1 ++ (accessOf ins97 s2 ++ accessOf ins104 s3))).filter _ = _; rw [hacc91, hacc94, hacc97, hacc104]; rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; change (accessOf ins91 s0 ++ (accessOf ins94 s1 ++ (accessOf ins97 s2 ++ accessOf ins104 s3))).filter _ = _; rw [hacc91, hacc94, hacc97, hacc104]; rfl,
      ?_⟩
    intro x hx
    simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, by first | rfl | exact hrsp1 | exact hrsp2 | exact hrsp3⟩

private theorem iwsr_trace_info
    {c1Base : Val} {m : Lantern.Reference.Memory} {storeNat slotNat rangeNat curNat : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload : bytesLoaded c1Bytes c1Base s.mem)
    (hstore_fit : Fits storeNat STORE_FIXED)
    (hmem_store : ∀ p, Within storeNat STORE_FIXED p → s.mem.read p = m p)
    (hclk : curNat + disparity m storeNat < 2 ^ 64 - 1)
    (hslot : slotNat < 2 ^ 64) (hrange : rangeNat < 2 ^ 64) (hcur : curNat < 2 ^ 64)
    (hlive : s.ms = none) (hpc : s.rip = c1Base)
    (hrdi : s.regs.get .rdi = addr storeNat)
    (hrsi : s.regs.get .rsi = addr slotNat)
    (hrdx : s.regs.get .rdx = addr rangeNat)
    (hrcx : s.regs.get .rcx = addr curNat)
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt c1Bytes c1InstrAt c1Base) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = iwsrSteps m storeNat slotNat rangeNat curNat ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      iwsrReads (addr storeNat) m storeNat slotNat rangeNat curNat ++ [⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let fetch := fetchAt c1Bytes c1InstrAt c1Base
  have hret1 : ∀ (st : Cpu), st.ms = none → st.mem = s.mem → st.rip = c1Base + 118#64 →
      st.regs.get .rsp = s.regs.get .rsp →
      ∃ trR fR, Run fetch st trR fR ∧ closes 0 trR = true ∧ fR.ms = none ∧ trR.length = 2 ∧
        (accessList (observe st (trR.map Prod.snd))).filter (·.write == false) =
          [⟨false, s.regs.get .rsp, 8⟩] ∧
        (accessList (observe st (trR.map Prod.snd))).filter (·.write == true) = [] ∧
        (∀ x ∈ observe st (trR.map Prod.snd), isCall x.2 = false ∧ x.1.regs.get .rsp = s.regs.get .rsp) := by
    intro st hst_l hst_m hst_r hst_sp
    let ins118 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
    let ins123 : Instr := ⟨.ret, 1⟩
    have hf118 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base st 118 ins118 (hst_m ▸ hload) hst_r rfl (by rw [c1Bytes_size]; decide)
    let st1 := X86.step ins118 st; have hst1 := c1_step_mov_d_one st hst_l
    have hrip1 : st1.rip = c1Base + 123#64 := by change (X86.step ins118 st).rip = _; rw [hst1.2.2.1, hst_r, BitVec.add_assoc]; rfl
    have hf123 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base st1 123 ins123 (hst1.2.1 ▸ hst_m ▸ hload) hrip1 rfl (by rw [c1Bytes_size]; decide)
    have hst1_sp : st1.regs.get .rsp = s.regs.get .rsp := by
      have h := (step_mov_d_imm .rax 1#64 5 st hst_l).2.2.2.2.2 .rsp (by decide)
      rw [h, hst_sp]
    have hcan1 : canonical (st1.mem.readSize .q (st1.regs.get .rsp)) = true := by
      rw [hst1.2.1, hst_m, hst1_sp]; exact hcanonRet
    let st2 := X86.step ins123 st1; have hst2 := c1_step_ret st1 hst1.1 hcan1
    have hacc118 : accessOf ins118 st = [] := rfl
    have hacc123 : accessOf ins123 st1 = [⟨false, s.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hst1_sp, ins123]
    refine ⟨[(st.rip, ins118), (st1.rip, ins123)], st2,
      .step hst_l hf118 (.step hst1.1 hf123 (.nil _)),
      by simp [closes, isReturn, isCall, ins118, ins123], hst2.1, rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hacc118, hacc123]; rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hacc118, hacc123]; rfl,
      ?_⟩
    intro x hx; simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, hst_sp⟩
    · exact ⟨rfl, hst1_sp⟩
  have hret0 : ∀ (st : Cpu), st.ms = none → st.mem = s.mem → st.rip = c1Base + 124#64 →
      st.regs.get .rsp = s.regs.get .rsp →
      ∃ trR fR, Run fetch st trR fR ∧ closes 0 trR = true ∧ fR.ms = none ∧ trR.length = 2 ∧
        (accessList (observe st (trR.map Prod.snd))).filter (·.write == false) =
          [⟨false, s.regs.get .rsp, 8⟩] ∧
        (accessList (observe st (trR.map Prod.snd))).filter (·.write == true) = [] ∧
        (∀ x ∈ observe st (trR.map Prod.snd), isCall x.2 = false ∧ x.1.regs.get .rsp = s.regs.get .rsp) := by
    intro st hst_l hst_m hst_r hst_sp
    let ins124 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    let ins126 : Instr := ⟨.ret, 1⟩
    have hf124 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base st 124 ins124 (hst_m ▸ hload) hst_r rfl (by rw [c1Bytes_size]; decide)
    let st1 := X86.step ins124 st; have hst1 := step_xor_eax st hst_l
    have hrip1 : st1.rip = c1Base + 126#64 := by change (X86.step ins124 st).rip = _; rw [hst1.2.2.1, hst_r, BitVec.add_assoc]; rfl
    have hf126 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base st1 126 ins126 (hst1.2.1 ▸ hst_m ▸ hload) hrip1 rfl (by rw [c1Bytes_size]; decide)
    have hst1_sp : st1.regs.get .rsp = s.regs.get .rsp := by rw [hst1.2.2.2.2.2 _ (by decide), hst_sp]
    have hcan1 : canonical (st1.mem.readSize .q (st1.regs.get .rsp)) = true := by
      rw [hst1.2.1, hst_m, hst1_sp]; exact hcanonRet
    let st2 := X86.step ins126 st1; have hst2 := c1_step_ret st1 hst1.1 hcan1
    have hacc124 : accessOf ins124 st = [] := rfl
    have hacc126 : accessOf ins126 st1 = [⟨false, s.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hst1_sp, ins126]
    refine ⟨[(st.rip, ins124), (st1.rip, ins126)], st2,
      .step hst_l hf124 (.step hst1.1 hf126 (.nil _)),
      by simp [closes, isReturn, isCall, ins124, ins126], hst2.1, rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hacc124, hacc126]; rfl,
      by simp only [observe, List.map, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hacc124, hacc126]; rfl,
      ?_⟩
    intro x hx; simp only [observe, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, hst_sp⟩
    · exact ⟨rfl, hst1_sp⟩
  have hconclude : ∀ (trA trB : List (Val × Instr)) (sM fFull : Cpu),
      Run fetch s trA sM → Run fetch sM trB fFull → closes 0 trB = true → fFull.ms = none →
      (∀ x ∈ observe s (trA.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        x.1.regs.get .rsp = s.regs.get .rsp) →
      (∀ x ∈ observe sM (trB.map Prod.snd), isCall x.2 = false ∧ x.1.regs.get .rsp = s.regs.get .rsp) →
      trA.length + trB.length = iwsrSteps m storeNat slotNat rangeNat curNat →
      (accessList (observe s (trA.map Prod.snd))).filter (·.write == false) ++
        (accessList (observe sM (trB.map Prod.snd))).filter (·.write == false) =
        iwsrReads (addr storeNat) m storeNat slotNat rangeNat curNat ++ [⟨false, s.regs.get .rsp, 8⟩] →
      (accessList (observe s (trA.map Prod.snd))).filter (·.write == true) = [] →
      (accessList (observe sM (trB.map Prod.snd))).filter (·.write == true) = [] →
      f.ms = none ∧
      tr.length = iwsrSteps m storeNat slotNat rangeNat curNat ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
        iwsrReads (addr storeNat) m storeNat slotNat rangeNat curNat ++ [⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
    intro trA trB sM fFull hrA hrB hclB hfms hobsA hobsB hlen hreads hwa hwb
    have hclFull : closes 0 (trA ++ trB) = true := by
      have hfold : ∀ (l : List (Val × Instr)) (st : Cpu),
          Run fetch st l sM →
          (∀ x ∈ observe st (l.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false) →
          closes 0 (l ++ trB) = closes 0 trB := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons _ xs ih =>
          intro st hrl hxl
          match hrl with
          | .step (i := inst) _ _ hrxs =>
            have hx0 := hxl (st, inst) (by simp [observe])
            have hxs : ∀ y ∈ observe (X86.step inst st) (xs.map Prod.snd),
                isCall y.2 = false ∧ isReturn y.2 = false := fun y hy =>
              hxl y (by simp [observe]; exact Or.inr hy)
            rw [List.cons_append, closes_prefix_noncall_nonret hx0.1 hx0.2]
            exact ih _ hrxs hxs
      rw [hfold trA s hrA (fun x hx => ⟨(hobsA x hx).1, (hobsA x hx).2.1⟩), hclB]
    have hrFull := run_append hrA hrB
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrFull hclFull
    have hobs_eq : observe s ((trA ++ trB).map Prod.snd) =
        observe s (trA.map Prod.snd) ++ observe sM (trB.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrA]
    refine ⟨hfms, by simpa [List.length_append] using hlen, ?_, ?_, ?_, ?_⟩
    · unfold accessList at hreads ⊢; rw [hobs_eq]; simp only [List.flatMap_append, List.filter_append, hreads]
    · unfold accessList at hwa hwb ⊢; rw [hobs_eq]; simp only [List.flatMap_append, List.filter_append, hwa, hwb, List.append_nil]
    · intro x hx; rw [hobs_eq, List.mem_append] at hx
      rcases hx with hx | hx
      · exact (hobsA x hx).1
      · exact (hobsB x hx).1
    · intro x hx; rw [hobs_eq, List.mem_append] at hx
      rcases hx with hx | hx
      · exact (hobsA x hx).2.2
      · exact (hobsB x hx).2
  let ins0 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
  have hf0 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s 0 ins0 hload (by simpa [BitVec.add_zero] using hpc) rfl (by decide)
  let s1 := X86.step ins0 s; have hs1 := c1_step_mov_reg .r9 .rdx 3 s hlive
  have hrip1 : s1.rip = c1Base + BitVec.ofNat 64 3 := by change (X86.step ins0 s).rip = _; rw [hs1.2.2.1, hpc]
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := hs1.2.2.2.2.2 _ (by decide)
  have hrdi1 : s1.regs.get .rdi = addr storeNat := by rw [hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hrsi1 : s1.regs.get .rsi = addr slotNat := by rw [hs1.2.2.2.2.2 _ (by decide), hrsi]
  have hrcx1 : s1.regs.get .rcx = addr curNat := by rw [hs1.2.2.2.2.2 _ (by decide), hrcx]
  have hr9_1 : s1.regs.get .r9 = addr rangeNat := by
    change (X86.step ins0 s).regs.get .r9 = _; rw [hs1.2.2.2.2.1, hrdx]
  obtain ⟨trST1, sST1, hrunST1, hliveST1, hmemST1, hripST1, hraxST1, hrdiST1, hrsiST1, hrcxST1, hr9ST1, hrspST1,
      hlenST1, hreadsST1, hwritesST1, hobsST1⟩ :=
    c1_slotTime_trace_info (m := m) (hs1.2.1 ▸ hload) hstore_fit (fun p hp => by rw [hs1.2.1]; exact hmem_store p hp)
      3 (Or.inl rfl) hslot hs1.1 hrip1 hrdi1 hrsi1 hrcx1 hr9_1
  obtain ⟨trWD1, sWD1, hrunWD1, hliveWD1, hmemWD1, hripWD1, hrdxWD1, hr8WD1, hrdiWD1, hrsiWD1, hrcxWD1, hr9WD1, hrspWD1,
      hlenWD1, hreadsWD1, hwritesWD1, hobsWD1⟩ :=
    c1_withDisp1_trace_info (m := m) (hmemST1 ▸ hs1.2.1 ▸ hload) hstore_fit
      (fun p hp => by rw [hmemST1, hs1.2.1]; exact hmem_store p hp) (Nat.lt_trans hclk (by decide)) hcur
      hliveST1 (by simpa using hripST1) hrdiST1 hrcxST1
  let ins50 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
  let ins53 : Instr := ⟨.jcc .b 0x45#64, 2⟩
  have hf50 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base sWD1 50 ins50 (hmemWD1 ▸ hmemST1 ▸ hs1.2.1 ▸ hload) hripWD1 rfl (by rw [c1Bytes_size]; decide)
  let s53 := X86.step ins50 sWD1; have hs53 := c1_step_cmp_rr .rdx .r8 3 sWD1 hliveWD1
  have hrip53 : s53.rip = c1Base + 53#64 := by change (X86.step ins50 sWD1).rip = _; rw [hs53.2.2.1, hripWD1, BitVec.add_assoc]; rfl
  have hf53 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s53 53 ins53 (hs53.2.1 ▸ hmemWD1 ▸ hmemST1 ▸ hs1.2.1 ▸ hload) hrip53 rfl (by rw [c1Bytes_size]; decide)
  let s55 := X86.step ins53 s53
  have hcan53 : s53.flags.cf = true → canonical (s53.rip + 2#64 + 0x45#64) = true := fun _ => by
    rw [hrip53, BitVec.add_assoc, BitVec.add_assoc, show (53#64 + (2#64 + 0x45#64) : Val) = BitVec.ofNat 64 124 from rfl]
    exact bytesLoaded_canonical_at hload 124 (by rw [c1Bytes_size]; decide)
  have hs55 := c1_step_jcc_b 0x45#64 s53 hs53.1 hcan53
  have hcf53 : s53.flags.cf = decide (curNat + disparity m storeNat < satSlotTime m storeNat slotNat) := by
    change (X86.step ins50 sWD1).flags.cf = _
    rw [hs53.2.2.2.2.1, hrdxWD1, hr8WD1, hraxST1]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold satSlotTime; omega)]
  have hlt_iff : (curNat + disparity m storeNat < satSlotTime m storeNat slotNat) ↔
      (curNat + disparity m storeNat < slotNat * slotDurationMs m storeNat + genesisTimeMs m storeNat) := by
    unfold satSlotTime; omega
  have hrsp53 : s53.regs.get .rsp = s.regs.get .rsp := by rw [hs53.2.2.2.2.2, hrspWD1, hrspST1, hrsp1]
  have hrsp55 : s55.regs.get .rsp = s.regs.get .rsp := by rw [hs55.2.2.2.1, hrsp53]
  let trPre := (s.rip, ins0) :: (trST1 ++ (trWD1 ++ [(sWD1.rip, ins50), (s53.rip, ins53)]))
  have hrPre : Run fetch s trPre s55 :=
    .step hlive hf0 (run_append hrunST1 (run_append hrunWD1 (.step hliveWD1 hf50 (.step hs53.1 hf53 (.nil _)))))
  have hobsPre : ∀ x ∈ observe s (trPre.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
      x.1.regs.get .rsp = s.regs.get .rsp := by
    have heq1 : observe s (trPre.map Prod.snd) = [(s, ins0)] ++ observe s1 (trST1.map Prod.snd) ++
        observe sST1 (trWD1.map Prod.snd) ++ [(sWD1, ins50), (s53, ins53)] := by
      simp only [trPre, List.map_cons, List.map_append, List.map_nil, observe, observe_append]
      rw [run_foldl_eq hrunST1, run_foldl_eq hrunWD1]; dsimp only [s1, s53]; simp [List.append_assoc]
    intro x hx; rw [heq1] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | hx) | hx) | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · have := hobsST1 x hx; exact ⟨this.1, this.2.1, this.2.2.trans hrsp1⟩
    · have := hobsWD1 x hx; exact ⟨this.1, this.2.1, this.2.2.trans (hrspST1.trans hrsp1)⟩
    · exact ⟨rfl, rfl, hrspWD1.trans (hrspST1.trans hrsp1)⟩
    · exact ⟨rfl, rfl, hrsp53⟩
  have hreadsPre : (accessList (observe s (trPre.map Prod.snd))).filter (·.write == false) =
      iwsrSlotTimeReads (addr storeNat) m storeNat slotNat ++ [⟨false, addr storeNat + 0x280#64, 8⟩] := by
    have heq1 : observe s (trPre.map Prod.snd) = [(s, ins0)] ++ observe s1 (trST1.map Prod.snd) ++
        observe sST1 (trWD1.map Prod.snd) ++ [(sWD1, ins50), (s53, ins53)] := by
      simp only [trPre, List.map_cons, List.map_append, List.map_nil, observe, observe_append]
      rw [run_foldl_eq hrunST1, run_foldl_eq hrunWD1]; dsimp only [s1, s53]; simp [List.append_assoc]
    rw [heq1]
    simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have h0 : accessOf ins0 s = [] := rfl
    have h50 : accessOf ins50 sWD1 = [] := rfl
    have h53 : accessOf ins53 s53 = [] := rfl
    rw [h0, h50, h53]
    simp only [List.filter_nil, List.nil_append, List.append_nil]
    rw [← accessList, ← accessList, hreadsST1, hreadsWD1]
  have hwritesPre : (accessList (observe s (trPre.map Prod.snd))).filter (·.write == true) = [] := by
    have heq1 : observe s (trPre.map Prod.snd) = [(s, ins0)] ++ observe s1 (trST1.map Prod.snd) ++
        observe sST1 (trWD1.map Prod.snd) ++ [(sWD1, ins50), (s53, ins53)] := by
      simp only [trPre, List.map_cons, List.map_append, List.map_nil, observe, observe_append]
      rw [run_foldl_eq hrunST1, run_foldl_eq hrunWD1]; dsimp only [s1, s53]; simp [List.append_assoc]
    rw [heq1]
    simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have h0 : accessOf ins0 s = [] := rfl
    have h50 : accessOf ins50 sWD1 = [] := rfl
    have h53 : accessOf ins53 s53 = [] := rfl
    rw [h0, h50, h53]
    simp only [List.filter_nil, List.nil_append, List.append_nil]
    rw [← accessList, ← accessList, hwritesST1, hwritesWD1]; rfl
  have hlenPre : trPre.length = 1 + iwsrSlotTimeSteps m storeNat slotNat + 4 + 2 := by
    simp [trPre, List.length_append, hlenST1, hlenWD1]; omega
  by_cases hfut : curNat + disparity m storeNat < slotNat * slotDurationMs m storeNat + genesisTimeMs m storeNat
  · have hcf_t : s53.flags.cf = true := by rw [hcf53]; exact decide_eq_true (hlt_iff.mpr hfut)
    have hrip55 : s55.rip = c1Base + 124#64 := by
      change (X86.step ins53 s53).rip = _
      rw [hs55.2.2.2.2, hcf_t]; simp only [↓reduceIte, hrip53, BitVec.add_assoc]; rfl
    obtain ⟨trR, fR, hrunR, hclR, hfmsR, hlenR, hreadsR, hwritesR, hobsR⟩ :=
      hret0 s55 hs55.1 (by rw [hs55.2.1, hs53.2.1, hmemWD1, hmemST1, hs1.2.1]) hrip55 hrsp55
    exact hconclude trPre trR s55 fR hrPre hrunR hclR hfmsR hobsPre hobsR
      (by simp [iwsrSteps, hfut, hlenPre, hlenR])
      (by rw [iwsrReads]; simp only [hfut, ↓reduceIte]; rw [hreadsPre, hreadsR])
      hwritesPre hwritesR
  · have hcf_f : s53.flags.cf = false := by
      rw [hcf53]; exact decide_eq_false (fun h => hfut (hlt_iff.mp h))
    have hrip55 : s55.rip = c1Base + 55#64 := by
      change (X86.step ins53 s53).rip = _
      rw [hs55.2.2.2.2, hcf_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip53, BitVec.add_assoc]; rfl
    have hmem55 : s55.mem = s.mem := by rw [hs55.2.1, hs53.2.1, hmemWD1, hmemST1, hs1.2.1]
    have hrsi55 : s55.regs.get .rsi = addr slotNat := by
      rw [hs55.2.2.2.1, hs53.2.2.2.2.2, hrsiWD1, hrsiST1]
    have hr9_55 : s55.regs.get .r9 = addr rangeNat := by
      rw [hs55.2.2.2.1, hs53.2.2.2.2.2, hr9WD1, hr9ST1]
    have hrdi55 : s55.regs.get .rdi = addr storeNat := by
      rw [hs55.2.2.2.1, hs53.2.2.2.2.2, hrdiWD1]
    have hrcx55 : s55.regs.get .rcx = addr curNat := by
      rw [hs55.2.2.2.1, hs53.2.2.2.2.2, hrcxWD1]
    let ins55 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩
    let ins58 : Instr := ⟨.jcc .b 0x3a#64, 2⟩
    have hf55 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s55 55 ins55 (hmem55 ▸ hload) hrip55 rfl (by rw [c1Bytes_size]; decide)
    let s58 := X86.step ins55 s55; have hs58 := c1_step_add_rr .rsi .r9 3 s55 hs55.1
    have hrip58 : s58.rip = c1Base + 58#64 := by change (X86.step ins55 s55).rip = _; rw [hs58.2.2.1, hrip55, BitVec.add_assoc]; rfl
    have hf58 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s58 58 ins58 (hs58.2.1 ▸ hmem55 ▸ hload) hrip58 rfl (by rw [c1Bytes_size]; decide)
    let s60 := X86.step ins58 s58
    have hcan58 : s58.flags.cf = true → canonical (s58.rip + 2#64 + 0x3a#64) = true := fun _ => by
      rw [hrip58, BitVec.add_assoc, show (2#64 + 0x3a#64 : Val) = 0x3c#64 from rfl, BitVec.add_assoc, show (58#64 + 0x3c#64 : Val) = BitVec.ofNat 64 118 from rfl]
      exact bytesLoaded_canonical_at hload 118 (by rw [c1Bytes_size]; decide)
    have hs60 := c1_step_jcc_b 0x3a#64 s58 hs58.1 hcan58
    have hcf58 : s58.flags.cf = decide (2 ^ 64 ≤ slotNat + rangeNat) := by
      change (X86.step ins55 s55).flags.cf = _
      rw [hs58.2.2.2.2.1, hrsi55, hr9_55]
      have h1 : (addr slotNat).toNat = slotNat := by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot]
      have h2 : (addr rangeNat).toNat = rangeNat := by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrange]
      rw [h1, h2]
    have hrsp58 : s58.regs.get .rsp = s.regs.get .rsp := by rw [hs58.2.2.2.2.2.2 _ (by decide), hrsp55]
    have hrsp60 : s60.regs.get .rsp = s.regs.get .rsp := by rw [hs60.2.2.2.1, hrsp58]
    by_cases hov1 : 2 ^ 64 ≤ slotNat + rangeNat
    · have hcf58_t : s58.flags.cf = true := by rw [hcf58]; exact decide_eq_true hov1
      have hrip60 : s60.rip = c1Base + 118#64 := by
        change (X86.step ins58 s58).rip = _
        rw [hs60.2.2.2.2, hcf58_t]; simp only [↓reduceIte]; rw [hrip58]; simp [BitVec.add_assoc]
      obtain ⟨trR, fR, hrunR, hclR, hfmsR, hlenR, hreadsR, hwritesR, hobsR⟩ :=
        hret1 s60 hs60.1 (by rw [hs60.2.1, hs58.2.1, hmem55]) hrip60 hrsp60
      let trA := trPre ++ [(s55.rip, ins55), (s58.rip, ins58)]
      have hrA : Run fetch s trA s60 := run_append hrPre (.step hs55.1 hf55 (.step hs58.1 hf58 (.nil _)))
      have hobsA : ∀ x ∈ observe s (trA.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
          x.1.regs.get .rsp = s.regs.get .rsp := by
        have heq1 : observe s (trA.map Prod.snd) = observe s (trPre.map Prod.snd) ++ [(s55, ins55), (s58, ins58)] := by
          simp only [trA, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        intro x hx; rw [heq1, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hobsPre x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact ⟨rfl, rfl, by first | exact hrsp55 | exact hrsp58⟩
      have hreadsA : (accessList (observe s (trA.map Prod.snd))).filter (·.write == false) =
          iwsrSlotTimeReads (addr storeNat) m storeNat slotNat ++ [⟨false, addr storeNat + 0x280#64, 8⟩] := by
        have heq1 : observe s (trA.map Prod.snd) = observe s (trPre.map Prod.snd) ++ [(s55, ins55), (s58, ins58)] := by
          simp only [trA, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        rw [heq1]; simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h55 : accessOf ins55 s55 = [] := rfl
        have h58 : accessOf ins58 s58 = [] := rfl
        rw [h55, h58]; simp only [List.filter_nil, List.append_nil]; rw [← accessList, hreadsPre]
      have hwritesA : (accessList (observe s (trA.map Prod.snd))).filter (·.write == true) = [] := by
        have heq1 : observe s (trA.map Prod.snd) = observe s (trPre.map Prod.snd) ++ [(s55, ins55), (s58, ins58)] := by
          simp only [trA, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        rw [heq1]; simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h55 : accessOf ins55 s55 = [] := rfl
        have h58 : accessOf ins58 s58 = [] := rfl
        rw [h55, h58]; simp only [List.filter_nil, List.append_nil]; rw [← accessList, hwritesPre]
      exact hconclude trA trR s60 fR hrA hrunR hclR hfmsR hobsA hobsR
        (by simp [trA, iwsrSteps, hfut, hov1, hlenPre, hlenR])
        (by rw [iwsrReads]; simp only [hfut, hov1, ↓reduceIte]; rw [hreadsA, hreadsR])
        hwritesA hwritesR
    · have hsr_lt : slotNat + rangeNat < 2 ^ 64 := Nat.lt_of_not_le hov1
      have hcf58_f : s58.flags.cf = false := by rw [hcf58]; exact decide_eq_false hov1
      have hrip60 : s60.rip = c1Base + 60#64 := by
        change (X86.step ins58 s58).rip = _
        rw [hs60.2.2.2.2, hcf58_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip58, BitVec.add_assoc]; rfl
      have hmem60 : s60.mem = s.mem := by rw [hs60.2.1, hs58.2.1, hmem55]
      have hrsi60 : s60.regs.get .rsi = BitVec.ofNat 64 (slotNat + rangeNat) := by
        rw [hs60.2.2.2.1]
        change (X86.step ins55 s55).regs.get .rsi = _
        rw [hs58.2.2.2.2.2.1, hrsi55, hr9_55]; simp [addr, BitVec.ofNat_add]
      have hrdi60 : s60.regs.get .rdi = addr storeNat := by rw [hs60.2.2.2.1, hs58.2.2.2.2.2.2 _ (by decide), hrdi55]
      have hrcx60 : s60.regs.get .rcx = addr curNat := by rw [hs60.2.2.2.1, hs58.2.2.2.2.2.2 _ (by decide), hrcx55]
      have hr9_60 : s60.regs.get .r9 = addr rangeNat := by rw [hs60.2.2.2.1, hs58.2.2.2.2.2.2 _ (by decide), hr9_55]
      let ins60 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 1#64), 4⟩
      let ins64 : Instr := ⟨.jcc .b 0x34#64, 2⟩
      have hf60 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s60 60 ins60 (hmem60 ▸ hload) hrip60 rfl (by rw [c1Bytes_size]; decide)
      let s64 := X86.step ins60 s60; have hs64 := c1_step_add_ri .rsi 1#64 4 s60 hs60.1
      have hrip64 : s64.rip = c1Base + 64#64 := by change (X86.step ins60 s60).rip = _; rw [hs64.2.2.1, hrip60, BitVec.add_assoc]; rfl
      have hf64 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s64 64 ins64 (hs64.2.1 ▸ hmem60 ▸ hload) hrip64 rfl (by rw [c1Bytes_size]; decide)
      let s66 := X86.step ins64 s64
      have hcan64 : s64.flags.cf = true → canonical (s64.rip + 2#64 + 0x34#64) = true := fun _ => by
        rw [hrip64, BitVec.add_assoc, show (2#64 + 0x34#64 : Val) = 0x36#64 from rfl, BitVec.add_assoc, show (64#64 + 0x36#64 : Val) = BitVec.ofNat 64 118 from rfl]
        exact bytesLoaded_canonical_at hload 118 (by rw [c1Bytes_size]; decide)
      have hs66 := c1_step_jcc_b 0x34#64 s64 hs64.1 hcan64
      have hcf64 : s64.flags.cf = decide (2 ^ 64 ≤ slotNat + rangeNat + 1) := by
        change (X86.step ins60 s60).flags.cf = _
        rw [hs64.2.2.2.2.1, hrsi60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsr_lt, show (1#64 : Val).toNat = 1 from rfl]
      have hrsp64 : s64.regs.get .rsp = s.regs.get .rsp := by rw [hs64.2.2.2.2.2.2 _ (by decide), hrsp60]
      have hrsp66 : s66.regs.get .rsp = s.regs.get .rsp := by rw [hs66.2.2.2.1, hrsp64]
      let trMid := trPre ++ [(s55.rip, ins55), (s58.rip, ins58), (s60.rip, ins60), (s64.rip, ins64)]
      have hrMid : Run fetch s trMid s66 :=
        run_append hrPre (.step hs55.1 hf55 (.step hs58.1 hf58 (.step hs60.1 hf60 (.step hs64.1 hf64 (.nil _)))))
      have hobsMid : ∀ x ∈ observe s (trMid.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
          x.1.regs.get .rsp = s.regs.get .rsp := by
        have heq1 : observe s (trMid.map Prod.snd) = observe s (trPre.map Prod.snd) ++
            [(s55, ins55), (s58, ins58), (s60, ins60), (s64, ins64)] := by
          simp only [trMid, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        intro x hx; rw [heq1, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hobsPre x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by first | exact hrsp55 | exact hrsp58 | exact hrsp60 | exact hrsp64⟩
      have hreadsMid : (accessList (observe s (trMid.map Prod.snd))).filter (·.write == false) =
          iwsrSlotTimeReads (addr storeNat) m storeNat slotNat ++ [⟨false, addr storeNat + 0x280#64, 8⟩] := by
        have heq1 : observe s (trMid.map Prod.snd) = observe s (trPre.map Prod.snd) ++
            [(s55, ins55), (s58, ins58), (s60, ins60), (s64, ins64)] := by
          simp only [trMid, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        rw [heq1]; simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h55 : accessOf ins55 s55 = [] := rfl
        have h58 : accessOf ins58 s58 = [] := rfl
        have h60 : accessOf ins60 s60 = [] := rfl
        have h64 : accessOf ins64 s64 = [] := rfl
        rw [h55, h58, h60, h64]; simp only [List.filter_nil, List.append_nil]; rw [← accessList, hreadsPre]
      have hwritesMid : (accessList (observe s (trMid.map Prod.snd))).filter (·.write == true) = [] := by
        have heq1 : observe s (trMid.map Prod.snd) = observe s (trPre.map Prod.snd) ++
            [(s55, ins55), (s58, ins58), (s60, ins60), (s64, ins64)] := by
          simp only [trMid, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrPre]
        rw [heq1]; simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h55 : accessOf ins55 s55 = [] := rfl
        have h58 : accessOf ins58 s58 = [] := rfl
        have h60 : accessOf ins60 s60 = [] := rfl
        have h64 : accessOf ins64 s64 = [] := rfl
        rw [h55, h58, h60, h64]; simp only [List.filter_nil, List.append_nil]; rw [← accessList, hwritesPre]
      by_cases hov2 : 2 ^ 64 ≤ slotNat + rangeNat + 1
      · have hcf64_t : s64.flags.cf = true := by rw [hcf64]; exact decide_eq_true hov2
        have hrip66 : s66.rip = c1Base + 118#64 := by
          change (X86.step ins64 s64).rip = _
          rw [hs66.2.2.2.2, hcf64_t]; simp only [↓reduceIte]; rw [hrip64]; simp [BitVec.add_assoc]
        obtain ⟨trR, fR, hrunR, hclR, hfmsR, hlenR, hreadsR, hwritesR, hobsR⟩ :=
          hret1 s66 hs66.1 (by rw [hs66.2.1, hs64.2.1, hmem60]) hrip66 hrsp66
        exact hconclude trMid trR s66 fR hrMid hrunR hclR hfmsR hobsMid hobsR
          (by simp [trMid, iwsrSteps, hfut, hov1, hov2, hlenPre, hlenR])
          (by rw [iwsrReads]; simp only [hfut, hov1, hov2, ↓reduceIte]; rw [hreadsMid, hreadsR])
          hwritesMid hwritesR
      · have hafter_lt : slotNat + rangeNat + 1 < 2 ^ 64 := Nat.lt_of_not_le hov2
        have hcf64_f : s64.flags.cf = false := by rw [hcf64]; exact decide_eq_false hov2
        have hrip66 : s66.rip = c1Base + 66#64 := by
          change (X86.step ins64 s64).rip = _
          rw [hs66.2.2.2.2, hcf64_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip64, BitVec.add_assoc]; rfl
        have hmem66 : s66.mem = s.mem := by rw [hs66.2.1, hs64.2.1, hmem60]
        have hrsi66 : s66.regs.get .rsi = BitVec.ofNat 64 (slotNat + rangeNat + 1) := by
          rw [hs66.2.2.2.1]; change (X86.step ins60 s60).regs.get .rsi = _
          rw [hs64.2.2.2.2.2.1, hrsi60, ← BitVec.ofNat_add]
        have hrdi66 : s66.regs.get .rdi = addr storeNat := by rw [hs66.2.2.2.1, hs64.2.2.2.2.2.2 _ (by decide), hrdi60]
        have hrcx66 : s66.regs.get .rcx = addr curNat := by rw [hs66.2.2.2.1, hs64.2.2.2.2.2.2 _ (by decide), hrcx60]
        have hr9_66 : s66.regs.get .r9 = addr rangeNat := by rw [hs66.2.2.2.1, hs64.2.2.2.2.2.2 _ (by decide), hr9_60]
        obtain ⟨trST2, sST2, hrunST2, hliveST2, hmemST2, hripST2, hraxST2, hrdiST2, _, hrcxST2, _, hrspST2,
            hlenST2, hreadsST2, hwritesST2, hobsST2⟩ :=
          c1_slotTime_trace_info (m := m) (hmem66 ▸ hload) hstore_fit (fun p hp => by rw [hmem66]; exact hmem_store p hp)
            66 (Or.inr rfl) hafter_lt hs66.1 hrip66 hrdi66 hrsi66 hrcx66 hr9_66
        obtain ⟨trWD2, sWD2, hrunWD2, hliveWD2, hmemWD2, hripWD2, hrdxWD2, hrcxWD2, hrspWD2,
            hlenWD2, hreadsWD2, hwritesWD2, hobsWD2⟩ :=
          c1_withDisp2_trace_info (m := m) (hmemST2 ▸ hmem66 ▸ hload) hstore_fit
            (fun p hp => by rw [hmemST2, hmem66]; exact hmem_store p hp)
            (by unfold satSlotTime; omega)
            hliveST2 (by simpa using hripST2) hrdiST2 hraxST2 hrcxST2
        let ins113 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
        let ins116 : Instr := ⟨.jcc .b 6#64, 2⟩
        have hf113 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base sWD2 113 ins113 (hmemWD2 ▸ hmemST2 ▸ hmem66 ▸ hload) hripWD2 rfl (by rw [c1Bytes_size]; decide)
        let s116 := X86.step ins113 sWD2; have hs116 := c1_step_cmp_rr .rdx .rcx 3 sWD2 hliveWD2
        have hrip116 : s116.rip = c1Base + 116#64 := by change (X86.step ins113 sWD2).rip = _; rw [hs116.2.2.1, hripWD2, BitVec.add_assoc]; rfl
        have hf116 := fetchAt_of_loaded c1Bytes c1InstrAt c1Base s116 116 ins116 (hs116.2.1 ▸ hmemWD2 ▸ hmemST2 ▸ hmem66 ▸ hload) hrip116 rfl (by rw [c1Bytes_size]; decide)
        let s118 := X86.step ins116 s116
        have hcan116 : s116.flags.cf = true → canonical (s116.rip + 2#64 + 6#64) = true := fun _ => by
          rw [hrip116, BitVec.add_assoc, show (2#64 + 6#64 : Val) = 8#64 from rfl, BitVec.add_assoc, show (116#64 + 8#64 : Val) = BitVec.ofNat 64 124 from rfl]
          exact bytesLoaded_canonical_at hload 124 (by rw [c1Bytes_size]; decide)
        have hs118 := c1_step_jcc_b 6#64 s116 hs116.1 hcan116
        have hrsp116 : s116.regs.get .rsp = s.regs.get .rsp := by rw [hs116.2.2.2.2.2, hrspWD2, hrspST2, hrsp66]
        have hrsp118 : s118.regs.get .rsp = s.regs.get .rsp := by rw [hs118.2.2.2.1, hrsp116]
        let trAll := trMid ++ trST2 ++ trWD2 ++ [(sWD2.rip, ins113), (s116.rip, ins116)]
        have hrMidST2 : Run fetch s (trMid ++ trST2) sST2 := run_append hrMid hrunST2
        have hrMidWD2 : Run fetch s (trMid ++ trST2 ++ trWD2) sWD2 := run_append hrMidST2 hrunWD2
        have hrAll : Run fetch s trAll s118 :=
          run_append hrMidWD2 (.step hliveWD2 hf113 (.step hs116.1 hf116 (.nil _)))
        have hobs_all_eq : observe s (trAll.map Prod.snd) =
            observe s (trMid.map Prod.snd) ++ observe s66 (trST2.map Prod.snd) ++
            observe sST2 (trWD2.map Prod.snd) ++ [(sWD2, ins113), (s116, ins116)] := by
          simp only [trAll, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
          rw [run_foldl_eq hrMid, ← List.map_append, run_foldl_eq hrMidST2, ← List.map_append, run_foldl_eq hrMidWD2]
        have hobsAll : ∀ x ∈ observe s (trAll.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
            x.1.regs.get .rsp = s.regs.get .rsp := by
          intro x hx; rw [hobs_all_eq] at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ((hx | hx) | hx) | rfl | rfl
          · exact hobsMid x hx
          · have := hobsST2 x hx; exact ⟨this.1, this.2.1, this.2.2.trans hrsp66⟩
          · have := hobsWD2 x hx; exact ⟨this.1, this.2.1, this.2.2.trans (hrspST2.trans hrsp66)⟩
          · exact ⟨rfl, rfl, hrspWD2.trans (hrspST2.trans hrsp66)⟩
          · exact ⟨rfl, rfl, hrsp116⟩
        have hreadsAll : (accessList (observe s (trAll.map Prod.snd))).filter (·.write == false) =
            iwsrSlotTimeReads (addr storeNat) m storeNat slotNat ++ [⟨false, addr storeNat + 0x280#64, 8⟩] ++
              iwsrSlotTimeReads (addr storeNat) m storeNat (slotNat + rangeNat + 1) ++
              [⟨false, addr storeNat + 0x280#64, 8⟩] := by
          rw [hobs_all_eq]
          simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have h113 : accessOf ins113 sWD2 = [] := rfl
          have h116 : accessOf ins116 s116 = [] := rfl
          rw [h113, h116]; simp only [List.filter_nil, List.append_nil]
          rw [← accessList, ← accessList, ← accessList, hreadsMid, hreadsST2, hreadsWD2]
        have hwritesAll : (accessList (observe s (trAll.map Prod.snd))).filter (·.write == true) = [] := by
          rw [hobs_all_eq]
          simp only [accessList, List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have h113 : accessOf ins113 sWD2 = [] := rfl
          have h116 : accessOf ins116 s116 = [] := rfl
          rw [h113, h116]; simp only [List.filter_nil, List.append_nil]
          rw [← accessList, ← accessList, ← accessList, hwritesMid, hwritesST2, hwritesWD2]; simp
        have hlenAll : trAll.length =
            (1 + iwsrSlotTimeSteps m storeNat slotNat + 4 + 2) + 4 +
              iwsrSlotTimeSteps m storeNat (slotNat + rangeNat + 1) +
              iwsrWithDisp2Steps m storeNat (satSlotTime m storeNat (slotNat + rangeNat + 1)) + 2 := by
          simp [trAll, trMid, List.length_append, hlenPre, hlenST2, hlenWD2]; omega
        by_cases hcf116 : s116.flags.cf = true
        · have hrip118 : s118.rip = c1Base + 124#64 := by
            change (X86.step ins116 s116).rip = _
            rw [hs118.2.2.2.2, hcf116]; simp only [↓reduceIte]; rw [hrip116]; simp [BitVec.add_assoc]
          obtain ⟨trR, fR, hrunR, hclR, hfmsR, hlenR, hreadsR, hwritesR, hobsR⟩ :=
            hret0 s118 hs118.1 (by rw [hs118.2.1, hs116.2.1, hmemWD2, hmemST2, hmem66]) hrip118 hrsp118
          exact hconclude trAll trR s118 fR hrAll hrunR hclR hfmsR hobsAll hobsR
            (by simp [iwsrSteps, hfut, hov1, hov2, hlenAll, hlenR])
            (by rw [iwsrReads]; simp only [hfut, hov1, hov2, ↓reduceIte]; rw [hreadsAll, hreadsR])
            hwritesAll hwritesR
        · have hcf_f : s116.flags.cf = false := Bool.eq_false_iff.mpr hcf116
          have hrip118 : s118.rip = c1Base + 118#64 := by
            change (X86.step ins116 s116).rip = _
            rw [hs118.2.2.2.2, hcf_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrip116]; simp [BitVec.add_assoc]
          obtain ⟨trR, fR, hrunR, hclR, hfmsR, hlenR, hreadsR, hwritesR, hobsR⟩ :=
            hret1 s118 hs118.1 (by rw [hs118.2.1, hs116.2.1, hmemWD2, hmemST2, hmem66]) hrip118 hrsp118
          exact hconclude trAll trR s118 fR hrAll hrunR hclR hfmsR hobsAll hobsR
            (by simp [iwsrSteps, hfut, hov1, hov2, hlenAll, hlenR])
            (by rw [iwsrReads]; simp only [hfut, hov1, hov2, ↓reduceIte]; rw [hreadsAll, hreadsR])
            hwritesAll hwritesR

/-! ### Caller Prologue, Epilogue, and Callee Invocation -/

private theorem bv_sub_off_add_lt (rsp : Val) (off j : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (_ho1 : 0 ≤ off) (ho2 : off ≤ 96) (hj : j < 8) :
    ((rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) - (rsp + 8#64 - 104#64)).toNat < 104 := by
  bv_omega

private theorem bv_sub_off_le (rsp : Val) (off : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64) (ho : off ≤ 96) :
    (rsp + 8#64 - (rsp - BitVec.ofNat 64 off)).toNat ≤ 104 := by
  bv_omega

private theorem readSize_q_writeN_self (mem : Mem) (a v : Val) (ha : Fits a.toNat 8) :
    (mem.writeN a v 8).readSize .q a = v := by
  have had : addr a.toNat = a := BitVec.eq_of_toNat_eq (by simp [addr])
  have h1 := readSize_q_u64At (mem.writeN a v 8) (mem.writeN a v 8).read a.toNat (fun _ => rfl) ha
  have h2 : u64At (mem.writeN a v 8).read a.toNat = v.toNat := by
    unfold u64At; simpa [had] using readLE_write8 mem a.toNat v ha
  rw [had] at h1; apply BitVec.eq_of_toNat_eq; rw [h1, h2]

private theorem stack_sub_96_to_104 (rsp : Val) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (p : Val) (hp : (p - (rsp - 88#64 + 8#64 - 8#64)).toNat < 8) :
    (p - (rsp + 8#64 - 104#64)).toNat < 104 := by
  have h1 : rsp - 88#64 + 8#64 - 8#64 = rsp - 88#64 := by bv_omega
  have h2 : rsp + 8#64 - 104#64 = rsp - 96#64 := by bv_omega
  rw [h1] at hp; rw [h2]; bv_omega

private theorem caller_bytesLoaded_of_mem_eq {p : Preset} {disp1 disp2 : Val} {e : Env} {mem : Mem}
    (hload0 : bytesLoaded (linkedBytes p disp1 disp2) e.base e.cpu.mem)
    (htext : e.textSize = 114)
    (hnostk : ∀ q, code e q → ¬stack e q)
    (hmem : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q) :
    bytesLoaded (linkedBytes p disp1 disp2) e.base mem := by
  refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
  have hcode : code e (e.base + BitVec.ofNat 64 k.val) := by
    change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
    have hk : k.val < 114 := Nat.lt_of_lt_of_eq k.isLt (linkedBytes_size p disp1 disp2)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), htext]
    exact hk
  rw [hmem _ (hnostk _ hcode)]
  exact (hload0.2 k).2

private theorem callee_bytesLoaded_of_mem_eq {c1Base : Val} {e : Env} {mem : Mem}
    (hload1 : bytesLoaded c1Bytes c1Base e.cpu.mem)
    (hnostk : ∀ q, (q - c1Base).toNat < c1Bytes.size → ¬stack e q)
    (hmem : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q) :
    bytesLoaded c1Bytes c1Base mem := by
  refine ⟨hload1.1, fun k => ⟨(hload1.2 k).1, ?_⟩⟩
  have hc : ((c1Base + BitVec.ofNat 64 k.val) - c1Base).toNat < c1Bytes.size := by
    have hk : k.val < 127 := Nat.lt_of_lt_of_eq k.isLt c1Bytes_size
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hk
  rw [hmem _ (hnostk _ hc)]
  exact (hload1.2 k).2

private theorem bv_push_ne_off (rsp : Val) (off₁ off₂ j k : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (ho1 : 8 ≤ off₁) (hgap : off₁ + 8 ≤ off₂) (ho2 : off₂ ≤ 48) (hj : j < 8) (hk : k < 8) :
    rsp - BitVec.ofNat 64 off₂ + BitVec.ofNat 64 k ≠ rsp - BitVec.ofNat 64 off₁ + BitVec.ofNat 64 j := by
  intro heq; bv_omega

private theorem bv_push_ne_ret (rsp : Val) (off j k : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (ho1 : 8 ≤ off) (ho2 : off ≤ 48) (hj : j < 8) (hk : k < 8) :
    rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 k ≠ rsp + BitVec.ofNat 64 j := by
  intro heq; bv_omega

private theorem bv_fit_slot (rsp : Val) (off : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64) (ho1 : 8 ≤ off) (ho2 : off ≤ 48) :
    Fits (rsp - BitVec.ofNat 64 off).toNat 8 := by
  unfold Fits; bv_omega

private theorem bv_sub_sub (x a b : Val) : x - a - b = x - (a + b) := by bv_omega

private theorem bv_sub_add_eq (x : Val) (a b : Nat) (h : b ≤ a) (_ha_lt : a < 2 ^ 64) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have ha : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ha]; bv_omega

private theorem bv_sub_zero_eq (x : Val) : x = x - BitVec.ofNat 64 0 := by bv_omega

private theorem bv_rsp_sub_8 (rsp : Val) (a b : Nat)
    (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64) (_ha : a ≤ 48) (hb : b = a + 8) :
    rsp - BitVec.ofNat 64 a - 8#64 = rsp - BitVec.ofNat 64 b := by
  subst hb; bv_omega

private theorem caller_prologue
    {p : Preset} {disp1 disp2 c1Base : Val}
    (e : Env) (a : Args)
    (hbound : e.bound = 104)
    (htext : e.textSize = 114)
    (hload0 : bytesLoaded (linkedBytes p disp1 disp2) e.base e.cpu.mem)
    (hnostk : ∀ q, code e q → ¬stack e q)
    (hlive : e.cpu.ms = none)
    (hpc : e.cpu.rip = e.base)
    (hrdi : e.cpu.regs.get .rdi = addr a.store)
    (hrsi : e.cpu.regs.get .rsi = addr a.epoch)
    (hrdx : e.cpu.regs.get .rdx = addr a.current_time_ms)
    (hdf : e.cpu.flags.df = false)
    (hfits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) :
    ∃ tr sOut,
      Run (combinedFetch p disp1 disp2 e.base c1Base) e.cpu tr sOut ∧
      sOut.ms = none ∧
      sOut.rip = e.base + 0x1a#64 ∧
      sOut.flags.df = false ∧
      sOut.regs.get .rsp = e.cpu.regs.get .rsp - 88#64 ∧
      sOut.regs.get .rdi = addr a.store ∧
      sOut.regs.get .rbx = addr a.store ∧
      sOut.regs.get .rbp = addr a.epoch ∧
      sOut.regs.get .r12 = addr a.current_time_ms ∧
      sOut.regs.get .rax = addr a.epoch ∧
      (∀ q, ¬stack e q → sOut.mem.read q = e.cpu.mem.read q) ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      sOut.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      tr.length = 11 ∧
      (∀ x ∈ observe e.cpu (tr.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) = [] ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
  have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hbound]; exact hfits.1
  have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hfits.2
  have hstk_range : ∀ off : Nat, 8 ≤ off → off ≤ 48 → ∀ j < 8,
      stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho1 ho2 j hj
    change (_ - stackLow e).toNat < e.bound
    rw [stackLow, hbound]
    exact bv_sub_off_add_lt (e.cpu.regs.get .rsp) off j hge hle (by omega) (by omega) hj
  have hpush_outside : ∀ (mem : Mem) (off : Nat) (v : Val) (q : Val),
      8 ≤ off → off ≤ 48 → ¬stack e q →
      (mem.writeN (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) v 8).read q = mem.read q := by
    intro mem off v q ho1 ho2 hq
    apply writeN_read_outside
    intro j hj
    have hs := hstk_range off ho1 ho2 j hj
    intro heq; subst heq; exact hq hs
  have hfetch_step : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      (∀ q, ¬stack e q → st.mem.read q = e.cpu.mem.read q) →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt p disp1 disp2 off = some ins →
      off + ins.len ≤ 114 →
      combinedFetch p disp1 disp2 e.base c1Base st = some ins := by
    intro st off ins hmem hrip hi hfit
    apply fetchAt_caller_lift
    apply fetchAt_of_loaded (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) e.base st off ins
      (caller_bytesLoaded_of_mem_eq hload0 htext hnostk hmem) hrip hi
      (by rw [linkedBytes_size]; exact hfit)
  let rsp0 := e.cpu.regs.get .rsp
  -- +00 push rbx
  have hf00 := hfetch_step e.cpu 0 i00 (fun _ _ => rfl) (by simpa [BitVec.add_zero] using hpc) rfl (by decide)
  let s1 := X86.step i00 e.cpu; have hs1 := step_push .rbx 1 e.cpu hlive
  have hm1 : ∀ q, ¬stack e q → s1.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs1.2.1]; exact hpush_outside e.cpu.mem 8 _ q (by decide) (by decide) hq
  have hrip1 : s1.rip = e.base + 1#64 := by change (X86.step i00 e.cpu).rip = _; rw [hs1.2.2.1, hpc]
  have hrsp1 : s1.regs.get .rsp = rsp0 - 8#64 := hs1.2.2.2.2.1
  -- +01 push rbp
  have hf01 := hfetch_step s1 1 i01 hm1 hrip1 rfl (by decide)
  let s2 := X86.step i01 s1; have hs2 := step_push .rbp 1 s1 hs1.1
  have hm2 : ∀ q, ¬stack e q → s2.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs2.2.1, hrsp1, bv_rsp_sub_8 rsp0 8 16 hge hle (by decide) (by decide)]
    rw [hpush_outside s1.mem 16 _ q (by decide) (by decide) hq, hm1 q hq]
  have hrip2 : s2.rip = e.base + 2#64 := by change (X86.step i01 s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc]; rfl
  have hrsp2 : s2.regs.get .rsp = rsp0 - 16#64 := by rw [hs2.2.2.2.2.1, hrsp1]; exact bv_rsp_sub_8 rsp0 8 16 hge hle (by decide) (by decide)
  -- +02 push r12
  have hf02 := hfetch_step s2 2 i02 hm2 hrip2 rfl (by decide)
  let s3 := X86.step i02 s2; have hs3 := step_push .r12 2 s2 hs2.1
  have hm3 : ∀ q, ¬stack e q → s3.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs3.2.1, hrsp2, bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide)]
    rw [hpush_outside s2.mem 24 _ q (by decide) (by decide) hq, hm2 q hq]
  have hrip3 : s3.rip = e.base + 4#64 := by change (X86.step i02 s2).rip = _; rw [hs3.2.2.1, hrip2, BitVec.add_assoc]; rfl
  have hrsp3 : s3.regs.get .rsp = rsp0 - 24#64 := by rw [hs3.2.2.2.2.1, hrsp2]; exact bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide)
  -- +04 push r13
  have hf04 := hfetch_step s3 4 i04 hm3 hrip3 rfl (by decide)
  let s4 := X86.step i04 s3; have hs4 := step_push .r13 2 s3 hs3.1
  have hm4 : ∀ q, ¬stack e q → s4.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)]
    rw [hpush_outside s3.mem 32 _ q (by decide) (by decide) hq, hm3 q hq]
  have hrip4 : s4.rip = e.base + 6#64 := by change (X86.step i04 s3).rip = _; rw [hs4.2.2.1, hrip3, BitVec.add_assoc]; rfl
  have hrsp4 : s4.regs.get .rsp = rsp0 - 32#64 := by rw [hs4.2.2.2.2.1, hrsp3]; exact bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)
  -- +06 push r14
  have hf06 := hfetch_step s4 6 i06 hm4 hrip4 rfl (by decide)
  let s5 := X86.step i06 s4; have hs5 := step_push .r14 2 s4 hs4.1
  have hm5 : ∀ q, ¬stack e q → s5.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hpush_outside s4.mem 40 _ q (by decide) (by decide) hq, hm4 q hq]
  have hrip5 : s5.rip = e.base + 8#64 := by change (X86.step i06 s4).rip = _; rw [hs5.2.2.1, hrip4, BitVec.add_assoc]; rfl
  have hrsp5 : s5.regs.get .rsp = rsp0 - 40#64 := by rw [hs5.2.2.2.2.1, hrsp4]; exact bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)
  -- +08 push r15
  have hf08 := hfetch_step s5 8 i08 hm5 hrip5 rfl (by decide)
  let s6 := X86.step i08 s5; have hs6 := step_push .r15 2 s5 hs5.1
  have hm6 : ∀ q, ¬stack e q → s6.mem.read q = e.cpu.mem.read q := fun q hq => by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_outside s5.mem 48 _ q (by decide) (by decide) hq, hm5 q hq]
  have hrip6 : s6.rip = e.base + 10#64 := by change (X86.step i08 s5).rip = _; rw [hs6.2.2.1, hrip5, BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = rsp0 - 48#64 := by rw [hs6.2.2.2.2.1, hrsp5]; exact bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)
  -- +0a sub 40, rsp
  have hf0a := hfetch_step s6 10 i0a hm6 hrip6 rfl (by decide)
  let s7 := X86.step i0a s6; have hs7 := step_sub_rsp40 s6 hs6.1
  have hrip7 : s7.rip = e.base + 14#64 := by change (X86.step i0a s6).rip = _; rw [hs7.2.2.1, hrip6, BitVec.add_assoc]; rfl
  have hrsp7 : s7.regs.get .rsp = rsp0 - 88#64 := by rw [hs7.2.2.2.2.1, hrsp6, bv_sub_sub]; rfl
  -- +0e mov rdi, rbx
  have hf0e := hfetch_step s7 14 i0e (hs7.2.1 ▸ hm6) hrip7 rfl (by decide)
  let s8 := X86.step i0e s7; have hs8 := step_mov_rr .rbx .rdi 3 s7 hs7.1
  have hrip8 : s8.rip = e.base + 17#64 := by change (X86.step i0e s7).rip = _; rw [hs8.2.2.1, hrip7, BitVec.add_assoc]; rfl
  -- +11 mov rsi, rbp
  have hf11 := hfetch_step s8 17 i11 (hs8.2.1 ▸ hs7.2.1 ▸ hm6) hrip8 rfl (by decide)
  let s9 := X86.step i11 s8; have hs9 := step_mov_rr .rbp .rsi 3 s8 hs8.1
  have hrip9 : s9.rip = e.base + 20#64 := by change (X86.step i11 s8).rip = _; rw [hs9.2.2.1, hrip8, BitVec.add_assoc]; rfl
  -- +14 mov rdx, r12
  have hf14 := hfetch_step s9 20 i14 (hs9.2.1 ▸ hs8.2.1 ▸ hs7.2.1 ▸ hm6) hrip9 rfl (by decide)
  let s10 := X86.step i14 s9; have hs10 := step_mov_rr .r12 .rdx 3 s9 hs9.1
  have hrip10 : s10.rip = e.base + 23#64 := by change (X86.step i14 s9).rip = _; rw [hs10.2.2.1, hrip9, BitVec.add_assoc]; rfl
  -- +17 mov rbp, rax
  have hf17 := hfetch_step s10 23 i17 (hs10.2.1 ▸ hs9.2.1 ▸ hs8.2.1 ▸ hs7.2.1 ▸ hm6) hrip10 rfl (by decide)
  let s11 := X86.step i17 s10; have hs11 := step_mov_rr .rax .rbp 3 s10 hs10.1
  have hrip11 : s11.rip = e.base + 0x1a#64 := by change (X86.step i17 s10).rip = _; rw [hs11.2.2.1, hrip10, BitVec.add_assoc]; rfl
  have hm11 : ∀ q, ¬stack e q → s11.mem.read q = e.cpu.mem.read q := by
    rw [hs11.2.1, hs10.2.1, hs9.2.1, hs8.2.1, hs7.2.1]; exact hm6
  have hrsp11 : s11.regs.get .rsp = rsp0 - 88#64 := by
    rw [hs11.2.2.2.2.2 _ (by decide), hs10.2.2.2.2.2 _ (by decide),
      hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide), hrsp7]
  have hrbx11 : s11.regs.get .rbx = addr a.store := by
    rw [hs11.2.2.2.2.2 _ (by decide), hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide)]
    change (X86.step i0e s7).regs.get .rbx = _
    rw [hs8.2.2.2.2.1, hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2.2 _ (by decide),
      hs5.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide),
      hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
      hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hrbp11 : s11.regs.get .rbp = addr a.epoch := by
    rw [hs11.2.2.2.2.2 _ (by decide), hs10.2.2.2.2.2 _ (by decide)]
    change (X86.step i11 s8).regs.get .rbp = _
    rw [hs9.2.2.2.2.1, hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide),
      hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.2.2 _ (by decide),
      hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
      hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrsi]
  have hr12_11 : s11.regs.get .r12 = addr a.current_time_ms := by
    rw [hs11.2.2.2.2.2 _ (by decide)]
    change (X86.step i14 s9).regs.get .r12 = _
    rw [hs10.2.2.2.2.1, hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide),
      hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2.2 _ (by decide),
      hs5.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide),
      hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
      hs1.2.2.2.2.2 _ (by decide), hrdx]
  have hrax11 : s11.regs.get .rax = addr a.epoch := by
    change (X86.step i17 s10).regs.get .rax = _
    rw [hs11.2.2.2.2.1]
    rw [hs10.2.2.2.2.2 _ (by decide)]
    change (X86.step i11 s8).regs.get .rbp = _
    rw [hs9.2.2.2.2.1, hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide),
      hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.2.2 _ (by decide),
      hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
      hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrsi]
  have hdf11 : s11.flags.df = false := by
    rw [hs11.2.2.2.1, hs10.2.2.2.1, hs9.2.2.2.1, hs8.2.2.2.1, hs7.2.2.2.1,
      hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hdf]
  -- Saved register reads from stack
  have hread_eq_bytes : ∀ (m1 m2 : Mem) (base : Val),
      (∀ j < 8, m1.read (base + BitVec.ofNat 64 j) = m2.read (base + BitVec.ofNat 64 j)) →
      m1.readSize .q base = m2.readSize .q base := by
    intro m1 m2 base h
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
  have hread_writeN_self : ∀ (mem : Mem) (a v : Val), Fits a.toNat 8 →
      (mem.writeN a v 8).readSize .q a = v := by
    intro mem a v ha
    have had : addr a.toNat = a := BitVec.eq_of_toNat_eq (by simp [addr])
    have h1 := readSize_q_u64At (mem.writeN a v 8) (mem.writeN a v 8).read a.toNat (fun _ => rfl) ha
    have h2 : u64At (mem.writeN a v 8).read a.toNat = v.toNat := by
      unfold u64At; simpa [had] using readLE_write8 mem a.toNat v ha
    rw [had] at h1; apply BitVec.eq_of_toNat_eq; rw [h1, h2]
  have hpush_keep : ∀ (mem : Mem) (off₁ off₂ : Nat) (v : Val),
      8 ≤ off₁ → off₁ + 8 ≤ off₂ → off₂ ≤ 48 →
      (mem.writeN (rsp0 - BitVec.ofNat 64 off₂) v 8).readSize .q (rsp0 - BitVec.ofNat 64 off₁) =
        mem.readSize .q (rsp0 - BitVec.ofNat 64 off₁) := by
    intro mem off₁ off₂ v ho1 hgap ho2
    apply hread_eq_bytes
    intro j hj
    apply writeN_read_outside
    intro k hk heq
    exact bv_push_ne_off rsp0 off₁ off₂ j k hge hle ho1 hgap ho2 hj hk heq.symm
  have hfit_slot : ∀ off : Nat, 8 ≤ off → off ≤ 48 → Fits (rsp0 - BitVec.ofNat 64 off).toNat 8 := by
    intro off ho1 ho2
    exact bv_fit_slot rsp0 off hge hle ho1 ho2
  have hsaved1_rbx : s1.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs1.2.1]; exact hread_writeN_self _ _ _ (hfit_slot 8 (by decide) (by decide))
  have hsaved2_rbx : s2.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs2.2.1, hrsp1, bv_rsp_sub_8 rsp0 8 16 hge hle (by decide) (by decide)]
    rw [hpush_keep s1.mem 8 16 _ (by decide) (by decide) (by decide), hsaved1_rbx]
  have hsaved2_rbp : s2.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs2.2.1, hrsp1, bv_rsp_sub_8 rsp0 8 16 hge hle (by decide) (by decide)]
    rw [hs1.2.2.2.2.2 _ (by decide)]
    exact hread_writeN_self _ _ _ (hfit_slot 16 (by decide) (by decide))
  have hsaved3_rbx : s3.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs3.2.1, hrsp2, bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide)]
    rw [hpush_keep s2.mem 8 24 _ (by decide) (by decide) (by decide), hsaved2_rbx]
  have hsaved3_rbp : s3.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs3.2.1, hrsp2, bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide)]
    rw [hpush_keep s2.mem 16 24 _ (by decide) (by decide) (by decide), hsaved2_rbp]
  have hsaved3_r12 : s3.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs3.2.1, hrsp2, bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide)]
    rw [hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
    exact hread_writeN_self _ _ _ (hfit_slot 24 (by decide) (by decide))
  have hsaved4_rbx : s4.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)]
    rw [hpush_keep s3.mem 8 32 _ (by decide) (by decide) (by decide), hsaved3_rbx]
  have hsaved4_rbp : s4.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)]
    rw [hpush_keep s3.mem 16 32 _ (by decide) (by decide) (by decide), hsaved3_rbp]
  have hsaved4_r12 : s4.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)]
    rw [hpush_keep s3.mem 24 32 _ (by decide) (by decide) (by decide), hsaved3_r12]
  have hsaved4_r13 : s4.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide)]
    rw [hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
    exact hread_writeN_self _ _ _ (hfit_slot 32 (by decide) (by decide))
  have hsaved5_rbx : s5.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hpush_keep s4.mem 8 40 _ (by decide) (by decide) (by decide), hsaved4_rbx]
  have hsaved5_rbp : s5.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hpush_keep s4.mem 16 40 _ (by decide) (by decide) (by decide), hsaved4_rbp]
  have hsaved5_r12 : s5.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hpush_keep s4.mem 24 40 _ (by decide) (by decide) (by decide), hsaved4_r12]
  have hsaved5_r13 : s5.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hpush_keep s4.mem 32 40 _ (by decide) (by decide) (by decide), hsaved4_r13]
  have hsaved5_r14 : s5.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide)]
    rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
      hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
    exact hread_writeN_self _ _ _ (hfit_slot 40 (by decide) (by decide))
  have hsaved6_rbx : s6.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_keep s5.mem 8 48 _ (by decide) (by decide) (by decide), hsaved5_rbx]
  have hsaved6_rbp : s6.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_keep s5.mem 16 48 _ (by decide) (by decide) (by decide), hsaved5_rbp]
  have hsaved6_r12 : s6.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_keep s5.mem 24 48 _ (by decide) (by decide) (by decide), hsaved5_r12]
  have hsaved6_r13 : s6.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_keep s5.mem 32 48 _ (by decide) (by decide) (by decide), hsaved5_r13]
  have hsaved6_r14 : s6.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hpush_keep s5.mem 40 48 _ (by decide) (by decide) (by decide), hsaved5_r14]
  have hsaved6_r15 : s6.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide)]
    rw [hs5.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
      hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
    exact hread_writeN_self _ _ _ (hfit_slot 48 (by decide) (by decide))
  have hpush_keep_ret : ∀ (mem : Mem) (off : Nat) (v : Val),
      8 ≤ off → off ≤ 48 →
      (mem.writeN (rsp0 - BitVec.ofNat 64 off) v 8).readSize .q rsp0 = mem.readSize .q rsp0 := by
    intro mem off v ho1 ho2
    apply hread_eq_bytes
    intro j hj
    apply writeN_read_outside
    intro k hk heq
    exact bv_push_ne_ret rsp0 off j k hge hle ho1 ho2 hj hk heq.symm
  have hsaved6_ret : s6.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    rw [hs6.2.1, hrsp5, bv_rsp_sub_8 rsp0 40 48 hge hle (by decide) (by decide),
      hpush_keep_ret s5.mem 48 _ (by decide) (by decide),
      hs5.2.1, hrsp4, bv_rsp_sub_8 rsp0 32 40 hge hle (by decide) (by decide),
      hpush_keep_ret s4.mem 40 _ (by decide) (by decide),
      hs4.2.1, hrsp3, bv_rsp_sub_8 rsp0 24 32 hge hle (by decide) (by decide),
      hpush_keep_ret s3.mem 32 _ (by decide) (by decide),
      hs3.2.1, hrsp2, bv_rsp_sub_8 rsp0 16 24 hge hle (by decide) (by decide),
      hpush_keep_ret s2.mem 24 _ (by decide) (by decide),
      hs2.2.1, hrsp1, bv_rsp_sub_8 rsp0 8 16 hge hle (by decide) (by decide),
      hpush_keep_ret s1.mem 16 _ (by decide) (by decide),
      hs1.2.1, hpush_keep_ret e.cpu.mem 8 _ (by decide) (by decide)]
  have hrdi11 : s11.regs.get .rdi = addr a.store := by
    rw [hs11.2.2.2.2.2 _ (by decide), hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide),
      hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2.2 _ (by decide),
      hs5.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
      hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide), hrdi]
  have hmem_s11_s6 : s11.mem = s6.mem := by
    rw [hs11.2.1, hs10.2.1, hs9.2.1, hs8.2.1, hs7.2.1]
  let tr := [(e.cpu.rip, i00), (s1.rip, i01), (s2.rip, i02), (s3.rip, i04), (s4.rip, i06),
    (s5.rip, i08), (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14), (s10.rip, i17)]
  refine ⟨tr, s11,
    .step hlive hf00 (.step hs1.1 hf01 (.step hs2.1 hf02 (.step hs3.1 hf04 (.step hs4.1 hf06
      (.step hs5.1 hf08 (.step hs6.1 hf0a (.step hs7.1 hf0e (.step hs8.1 hf11 (.step hs9.1 hf14
        (.step hs10.1 hf17 (.nil _))))))))))),
    hs11.1, hrip11, hdf11, hrsp11, hrdi11, hrbx11, hrbp11, hr12_11, hrax11, hm11,
    by rw [hmem_s11_s6, hsaved6_rbx], by rw [hmem_s11_s6, hsaved6_rbp],
    by rw [hmem_s11_s6, hsaved6_r12], by rw [hmem_s11_s6, hsaved6_r13],
    by rw [hmem_s11_s6, hsaved6_r14], by rw [hmem_s11_s6, hsaved6_r15],
    by rw [hmem_s11_s6, hsaved6_ret],
    rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [observe, tr, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, rfl, ?_⟩
    · change (rsp0 + 8#64 - rsp0).toNat ≤ 104
      have h0 := bv_sub_off_le rsp0 0 hge hle (by decide)
      rwa [← bv_sub_zero_eq rsp0] at h0
    · rw [hrsp1]; exact bv_sub_off_le rsp0 8 hge hle (by decide)
    · rw [hrsp2]; exact bv_sub_off_le rsp0 16 hge hle (by decide)
    · rw [hrsp3]; exact bv_sub_off_le rsp0 24 hge hle (by decide)
    · rw [hrsp4]; exact bv_sub_off_le rsp0 32 hge hle (by decide)
    · rw [hrsp5]; exact bv_sub_off_le rsp0 40 hge hle (by decide)
    · rw [hrsp6]; exact bv_sub_off_le rsp0 48 hge hle (by decide)
    · rw [hrsp7]; exact bv_sub_off_le rsp0 88 hge hle (by decide)
    · rw [hs8.2.2.2.2.2 _ (by decide), hrsp7]; exact bv_sub_off_le rsp0 88 hge hle (by decide)
    · rw [hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide), hrsp7]; exact bv_sub_off_le rsp0 88 hge hle (by decide)
    · rw [hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide), hrsp7]; exact bv_sub_off_le rsp0 88 hge hle (by decide)
  · simp only [dataBytes, accessList, observe, tr, List.map, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.append_nil]
    rfl
  · have hpush_w : ∀ (st : Cpu) (off : Nat) (r : GPR) (len : Nat),
        8 ≤ off → off ≤ 48 → st.regs.get .rsp = rsp0 - BitVec.ofNat 64 (off - 8) →
        (((accessOf ⟨.push .q (.reg r), len⟩ st).filter (·.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      intro st off r len ho1 ho2 hsp
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [accessOf, dataAccesses, Option.getD_some, List.filter_cons, beq_self_eq_true,
        ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hsp' : st.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 off := by rw [hsp]; exact bv_rsp_sub_8 rsp0 (off - 8) off hge hle (by omega) (by omega)
      rw [show (8 : Val) = 8#64 from rfl, hsp']
      simp [hstk_range off ho1 ho2 j hj]
    have h1 := hpush_w e.cpu 8 .rbx 1 (by decide) (by decide) (bv_sub_zero_eq rsp0)
    have h2 := hpush_w s1 16 .rbp 1 (by decide) (by decide) hrsp1
    have h3 := hpush_w s2 24 .r12 2 (by decide) (by decide) hrsp2
    have h4 := hpush_w s3 32 .r13 2 (by decide) (by decide) hrsp3
    have h5 := hpush_w s4 40 .r14 2 (by decide) (by decide) hrsp4
    have h6 := hpush_w s5 48 .r15 2 (by decide) (by decide) hrsp5
    change (((accessOf i00 e.cpu).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h1
    change (((accessOf i01 s1).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h2
    change (((accessOf i02 s2).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h3
    change (((accessOf i04 s3).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h4
    change (((accessOf i06 s4).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h5
    change (((accessOf i08 s5).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h6
    have h6_w : (((accessOf i0a s6).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have h7_w : (((accessOf i0e s7).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have h8_w : (((accessOf i11 s8).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have h9_w : (((accessOf i14 s9).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have h10_w : (((accessOf i17 s10).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have heq_obs : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i00), (s1, i01), (s2, i02), (s3, i04), (s4, i06), (s5, i08), (s6, i0a), (s7, i0e), (s8, i11), (s9, i14), (s10, i17)] := rfl
    simp only [dataBytes, heq_obs, accessList, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.filter_append, h1, h2, h3, h4, h5, h6, h6_w, h7_w, h8_w, h9_w, h10_w, List.append_nil]

private theorem caller_epilogue
    {p : Preset} {disp1 disp2 c1Base : Val}
    (e : Env) (s : Cpu)
    (hbound : e.bound = 104)
    (htext : e.textSize = 114)
    (hload0 : bytesLoaded (linkedBytes p disp1 disp2) e.base e.cpu.mem)
    (hnostk : ∀ q, code e q → ¬stack e q)
    (hcanRet : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hfits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + 0x63#64)
    (hdf : s.flags.df = false)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 88#64)
    (hmem : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    (hsaved_rbx : s.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : s.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : s.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : s.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : s.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : s.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hsaved_ret : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) :
    ∃ tr f,
      Run (combinedFetch p disp1 disp2 e.base c1Base) s tr f ∧
      closes 0 tr = true ∧
      tr.length = 8 ∧
      f.ms = none ∧
      f.mem = s.mem ∧
      f.regs.get .rax = s.regs.get .rax ∧
      Returned e f ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) ∧
      dataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      dataBytes e true (observe s (tr.map Prod.snd)) = [] := by
  have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hbound]; exact hfits.1
  have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hfits.2
  let rsp0 := e.cpu.regs.get .rsp
  have hstk_off : ∀ off : Nat, 0 ≤ off → off ≤ 48 → ∀ j < 8,
      stack e (rsp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho1 ho2 j hj
    change (_ - stackLow e).toNat < e.bound
    rw [stackLow, hbound]
    exact bv_sub_off_add_lt (e.cpu.regs.get .rsp) off j hge hle ho1 (by omega) hj

  have hfetch_step : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      st.mem = s.mem → st.rip = e.base + BitVec.ofNat 64 off →
      instrAt p disp1 disp2 off = some ins → off + ins.len ≤ 114 →
      combinedFetch p disp1 disp2 e.base c1Base st = some ins := by
    intro st off ins hm hr hi hfit
    apply fetchAt_caller_lift
    apply fetchAt_of_loaded (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) e.base st off ins
      (hm ▸ caller_bytesLoaded_of_mem_eq hload0 htext hnostk hmem) hr hi (by rw [linkedBytes_size]; exact hfit)
  have hf63 := hfetch_step s 0x63 i63 rfl hrip rfl (by decide)
  let s1 := X86.step i63 s; have hs1 := step_add_rsp40 s hlive
  have hrip1 : s1.rip = e.base + 0x67#64 := by change (X86.step i63 s).rip = _; rw [hs1.2.2.1, hrip, BitVec.add_assoc]; rfl
  have hrsp1 : s1.regs.get .rsp = rsp0 - 48#64 := by rw [hs1.2.2.2.2.1, hrsp]; exact bv_sub_add_eq rsp0 88 40 (by decide) (by decide)
  have hf67 := hfetch_step s1 0x67 i67 hs1.2.1 hrip1 rfl (by decide)
  let s2 := X86.step i67 s1; have hs2 := step_pop .r15 (by decide) 2 s1 hs1.1
  have hrip2 : s2.rip = e.base + 0x69#64 := by change (X86.step i67 s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc]; rfl
  have hrsp2 : s2.regs.get .rsp = rsp0 - 40#64 := by rw [hs2.2.2.2.2.1, hrsp1]; exact bv_sub_add_eq rsp0 48 8 (by decide) (by decide)
  have hf69 := hfetch_step s2 0x69 i69 (hs2.2.1.trans hs1.2.1) hrip2 rfl (by decide)
  let s3 := X86.step i69 s2; have hs3 := step_pop .r14 (by decide) 2 s2 hs2.1
  have hrip3 : s3.rip = e.base + 0x6b#64 := by change (X86.step i69 s2).rip = _; rw [hs3.2.2.1, hrip2, BitVec.add_assoc]; rfl
  have hrsp3 : s3.regs.get .rsp = rsp0 - 32#64 := by rw [hs3.2.2.2.2.1, hrsp2]; exact bv_sub_add_eq rsp0 40 8 (by decide) (by decide)
  have hf6b := hfetch_step s3 0x6b i6b (hs3.2.1.trans (hs2.2.1.trans hs1.2.1)) hrip3 rfl (by decide)
  let s4 := X86.step i6b s3; have hs4 := step_pop .r13 (by decide) 2 s3 hs3.1
  have hrip4 : s4.rip = e.base + 0x6d#64 := by change (X86.step i6b s3).rip = _; rw [hs4.2.2.1, hrip3, BitVec.add_assoc]; rfl
  have hrsp4 : s4.regs.get .rsp = rsp0 - 24#64 := by rw [hs4.2.2.2.2.1, hrsp3]; exact bv_sub_add_eq rsp0 32 8 (by decide) (by decide)
  have hf6d := hfetch_step s4 0x6d i6d (hs4.2.1.trans (hs3.2.1.trans (hs2.2.1.trans hs1.2.1))) hrip4 rfl (by decide)
  let s5 := X86.step i6d s4; have hs5 := step_pop .r12 (by decide) 2 s4 hs4.1
  have hrip5 : s5.rip = e.base + 0x6f#64 := by change (X86.step i6d s4).rip = _; rw [hs5.2.2.1, hrip4, BitVec.add_assoc]; rfl
  have hrsp5 : s5.regs.get .rsp = rsp0 - 16#64 := by rw [hs5.2.2.2.2.1, hrsp4]; exact bv_sub_add_eq rsp0 24 8 (by decide) (by decide)
  have hf6f := hfetch_step s5 0x6f i6f (hs5.2.1.trans (hs4.2.1.trans (hs3.2.1.trans (hs2.2.1.trans hs1.2.1)))) hrip5 rfl (by decide)
  let s6 := X86.step i6f s5; have hs6 := step_pop .rbp (by decide) 1 s5 hs5.1
  have hrip6 : s6.rip = e.base + 0x70#64 := by change (X86.step i6f s5).rip = _; rw [hs6.2.2.1, hrip5, BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = rsp0 - 8#64 := by rw [hs6.2.2.2.2.1, hrsp5]; exact bv_sub_add_eq rsp0 16 8 (by decide) (by decide)
  have hf70 := hfetch_step s6 0x70 i70 (hs6.2.1.trans (hs5.2.1.trans (hs4.2.1.trans (hs3.2.1.trans (hs2.2.1.trans hs1.2.1))))) hrip6 rfl (by decide)
  let s7 := X86.step i70 s6; have hs7 := step_pop .rbx (by decide) 1 s6 hs6.1
  have hrip7 : s7.rip = e.base + 0x71#64 := by change (X86.step i70 s6).rip = _; rw [hs7.2.2.1, hrip6, BitVec.add_assoc]; rfl
  have hrsp7 : s7.regs.get .rsp = rsp0 := by rw [hs7.2.2.2.2.1, hrsp6]; exact (bv_sub_add_eq rsp0 8 8 (by decide) (by decide)).trans (bv_sub_zero_eq rsp0).symm
  have hm7 : s7.mem = s.mem := by rw [hs7.2.1, hs6.2.1, hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]
  have hf71 := hfetch_step s7 0x71 i71 hm7 hrip7 rfl (by decide)
  have hcan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hm7, hrsp7, hsaved_ret]; exact hcanRet
  let s8 := X86.step i71 s7; have hs8 := step_ret s7 hs7.1 hcan7
  have hm8 : s8.mem = s.mem := hs8.2.1.trans hm7
  have hrax8 : s8.regs.get .rax = s.regs.get .rax := by
    rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
      hs6.2.2.2.2.2.2 _ (by decide) (by decide), hs5.2.2.2.2.2.2 _ (by decide) (by decide),
      hs4.2.2.2.2.2.2 _ (by decide) (by decide), hs3.2.2.2.2.2.2 _ (by decide) (by decide),
      hs2.2.2.2.2.2.2 _ (by decide) (by decide), hs1.2.2.2.2.2 _ (by decide)]
  have hret_prop : Returned e s8 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs8.2.2.1, hm7, hrsp7, hsaved_ret]
    · rw [hs8.2.2.2.2.1, hrsp7]
    · intro r hr
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.1, hs6.2.1, hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hrsp6, hsaved_rbx]
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
          hs6.2.2.2.2.2.1, hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hrsp5, hsaved_rbp]
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
          hs6.2.2.2.2.2.2 _ (by decide) (by decide), hs5.2.2.2.2.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hrsp4, hsaved_r12]
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
          hs6.2.2.2.2.2.2 _ (by decide) (by decide), hs5.2.2.2.2.2.2 _ (by decide) (by decide),
          hs4.2.2.2.2.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hrsp3, hsaved_r13]
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
          hs6.2.2.2.2.2.2 _ (by decide) (by decide), hs5.2.2.2.2.2.2 _ (by decide) (by decide),
          hs4.2.2.2.2.2.2 _ (by decide) (by decide), hs3.2.2.2.2.2.1, hs2.2.1, hs1.2.1, hrsp2, hsaved_r14]
      · rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2.2 _ (by decide) (by decide),
          hs6.2.2.2.2.2.2 _ (by decide) (by decide), hs5.2.2.2.2.2.2 _ (by decide) (by decide),
          hs4.2.2.2.2.2.2 _ (by decide) (by decide), hs3.2.2.2.2.2.2 _ (by decide) (by decide),
          hs2.2.2.2.2.2.1, hs1.2.1, hrsp1, hsaved_r15]
    · rw [hs8.2.2.2.1, hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hdf]
  let tr := [(s.rip, i63), (s1.rip, i67), (s2.rip, i69), (s3.rip, i6b), (s4.rip, i6d),
    (s5.rip, i6f), (s6.rip, i70), (s7.rip, i71)]
  refine ⟨tr, s8,
    .step hlive hf63 (.step hs1.1 hf67 (.step hs2.1 hf69 (.step hs3.1 hf6b (.step hs4.1 hf6d
      (.step hs5.1 hf6f (.step hs6.1 hf70 (.step hs7.1 hf71 (.nil _)))))))),
    by simp [tr, closes, isReturn, isCall], rfl, hs8.1, hm8, hrax8, hret_prop, ?_, ?_, ?_⟩
  · intro x hx
    simp only [observe, tr, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩
    · change (rsp0 + 8#64 - s.regs.get .rsp).toNat ≤ 104
      rw [hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
    · change (rsp0 + 8#64 - s1.regs.get .rsp).toNat ≤ 104
      rw [hrsp1]; exact bv_sub_off_le _ 48 hge hle (by decide)
    · change (rsp0 + 8#64 - s2.regs.get .rsp).toNat ≤ 104
      rw [hrsp2]; exact bv_sub_off_le _ 40 hge hle (by decide)
    · change (rsp0 + 8#64 - s3.regs.get .rsp).toNat ≤ 104
      rw [hrsp3]; exact bv_sub_off_le _ 32 hge hle (by decide)
    · change (rsp0 + 8#64 - s4.regs.get .rsp).toNat ≤ 104
      rw [hrsp4]; exact bv_sub_off_le _ 24 hge hle (by decide)
    · change (rsp0 + 8#64 - s5.regs.get .rsp).toNat ≤ 104
      rw [hrsp5]; exact bv_sub_off_le _ 16 hge hle (by decide)
    · change (rsp0 + 8#64 - s6.regs.get .rsp).toNat ≤ 104
      rw [hrsp6]; exact bv_sub_off_le _ 8 hge hle (by decide)
    · change (rsp0 + 8#64 - s7.regs.get .rsp).toNat ≤ 104
      rw [hrsp7]
      have h0 := bv_sub_off_le rsp0 0 hge hle (by decide)
      rwa [← bv_sub_zero_eq rsp0] at h0
  · have hpop_r : ∀ (st : Cpu) (off : Nat) (r : GPR) (len : Nat),
        off ≤ 48 → st.regs.get .rsp = rsp0 - BitVec.ofNat 64 off →
        (((accessOf ⟨.pop .q (.reg r), len⟩ st).filter (·.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      intro st off r len ho2 hsp
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [accessOf, dataAccesses, Option.getD_some, List.filter_cons, beq_self_eq_true,
        ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [hsp]; simp [hstk_off off (by omega) ho2 j hj]
    have hret_r : (((accessOf i71 s7).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [accessOf, dataAccesses, Option.getD_some, List.filter_cons, beq_self_eq_true,
        ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hstk0 := hstk_off 0 (by decide) (by decide) j hj
      dsimp only [rsp0] at hstk0
      rw [← bv_sub_zero_eq (e.cpu.regs.get .rsp)] at hstk0
      rw [hrsp7]
      dsimp only [rsp0]
      simp [hstk0]
    have h1 := hpop_r s1 48 .r15 2 (by decide) hrsp1
    have h2 := hpop_r s2 40 .r14 2 (by decide) hrsp2
    have h3 := hpop_r s3 32 .r13 2 (by decide) hrsp3
    have h4 := hpop_r s4 24 .r12 2 (by decide) hrsp4
    have h5 := hpop_r s5 16 .rbp 1 (by decide) hrsp5
    have h6 := hpop_r s6 8 .rbx 1 (by decide) hrsp6
    change (((accessOf i67 s1).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h1
    change (((accessOf i69 s2).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h2
    change (((accessOf i6b s3).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h3
    change (((accessOf i6d s4).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h4
    change (((accessOf i6f s5).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h5
    change (((accessOf i70 s6).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] at h6
    have h0_r : (((accessOf i63 s).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := rfl
    have heq_obs : observe s (tr.map Prod.snd) =
        [(s, i63), (s1, i67), (s2, i69), (s3, i6b), (s4, i6d), (s5, i6f), (s6, i70), (s7, i71)] := rfl
    simp only [dataBytes, heq_obs, accessList, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.filter_append, h0_r, h1, h2, h3, h4, h5, h6, hret_r, List.append_nil]
  · simp only [dataBytes, accessList, observe, tr, List.map, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.append_nil, accessOf, dataAccesses]
    rfl

private theorem bv_not_c1_stack (rsp : Val) (off k : Nat) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (ho : off = 0 ∨ (8 ≤ off ∧ off ≤ 48)) (_hk : k < 8)
    (hc1 : (rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 k - (rsp - 96#64)).toNat < 8) : False := by
  rcases ho with rfl | ⟨ho1, ho2⟩ <;> bv_omega

private theorem bv_ne_ret96 (rsp : Val) (off k j : Nat) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (ho : off = 0 ∨ (8 ≤ off ∧ off ≤ 48)) (hk : k < 8) (hj : j < 8) :
    rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 k ≠ rsp - 88#64 - 8#64 + BitVec.ofNat 64 j := by
  rcases ho with rfl | ⟨ho1, ho2⟩ <;> bv_omega

private theorem bv_sub_96_aligned (rsp : Val) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (hal : rsp.toNat % 16 = 8) : (rsp - 96#64).toNat % 16 = 8 := by bv_omega

private theorem bv_sub_96_fits (rsp : Val) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    8 ≤ (rsp - 96#64).toNat + 8 ∧ (rsp - 96#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega

private theorem bv_sub_96_stack_sub (rsp q : Val) (_hge : 104 ≤ rsp.toNat + 8) (_hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (hq : (q - (rsp - 96#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) :
    (q - (rsp + 8 - BitVec.ofNat 64 104)).toNat < 104 := by bv_omega

private theorem bv_sub_88_sub_8 (x : Val) : x - 88#64 - 8#64 = x - 96#64 := by bv_omega

private theorem bv_sub_96_add_8 (x : Val) : x - 96#64 + 8#64 = x - 88#64 := by bv_omega

private theorem bv_fit96 (rsp : Val) (hge : 104 ≤ rsp.toNat + 8) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    Fits (rsp - 96#64).toNat 8 := by unfold Fits; bv_omega

private theorem iwsr_expectedFlag_lt (m : Lantern.Reference.Memory) (a : IsWithinSlotRange.Args) :
    IsWithinSlotRange.expectedFlag m a < 2 ^ 64 := by
  unfold IsWithinSlotRange.expectedFlag
  cases IsWithinSlotRange.ref m a with
  | ok b => cases b <;> dsimp only <;> decide
  | error _ => cases IsWithinSlotRange.isWithinSlotRangeNat m a <;> dsimp only <;> decide

private theorem call_iwsr_mem_keep (e : Env) (s s1 sRet : Cpu)
    (c1Env : Env)
    (hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8) (hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 88#64)
    (hs1_mem : s1.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8)
    (hc1_stack_iff : ∀ q, stack c1Env q → (q - ((e.cpu.regs.get .rsp) - 96#64)).toNat < 8)
    (hG_mem : ∀ q, ¬stack c1Env q → sRet.mem.read q = s1.mem.read q)
    (off : Nat) (hoff : off = 0 ∨ (8 ≤ off ∧ off ≤ 48)) :
    sRet.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) =
      s.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) := by
  have hN : ∀ n (_hn : n ≤ 8) (k : Nat) (_hk : k + n ≤ 8),
      sRet.mem.readN ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k) n =
        s.mem.readN ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k) n := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [Mem.readN]
    | succ n ih =>
      intro hn k hk
      simp only [Mem.readN]
      have hadd : (e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k + 1 =
          (e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hns1 : ¬stack c1Env ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k) :=
        fun hs => bv_not_c1_stack (e.cpu.regs.get .rsp) off k hge hle hoff (by omega) (hc1_stack_iff _ hs)
      have hbyte : sRet.mem.read ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
          s.mem.read ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
        rw [hG_mem _ hns1, hs1_mem, writeN_read_outside s.mem _ _ _ 8 (fun j hj heq => by
          rw [hrsp] at heq; exact bv_ne_ret96 (e.cpu.regs.get .rsp) off k j hge hle hoff (by omega) hj heq)]
      rw [hbyte, hadd, ih (by omega) (k + 1) (by omega)]
  simp only [Mem.readSize]
  have h8 := hN 8 (Nat.le_refl _) 0 (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h8

private theorem call_iwsr
    {p : Preset} {disp1 disp2 c1Base : Val}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args) (slotNat : Nat)
    (hbound : e.bound = 104)
    (htext : e.textSize = 114)
    (hload0 : bytesLoaded (linkedBytes p disp1 disp2) e.base e.cpu.mem)
    (hload1 : bytesLoaded c1Bytes c1Base e.cpu.mem)
    (hdisj01 : ∀ q, (q - e.base).toNat < bytes0.size → ¬((q - c1Base).toNat < c1Bytes.size))
    (hnostk0 : ∀ q, code e q → ¬stack e q)
    (hnostk1 : ∀ q, (q - c1Base).toNat < c1Bytes.size → ¬stack e q)
    (hapart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (hC1Auth : ∀ q, (q - c1Base).toNat < c1Bytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hstackPerm : ∀ q, stack e q → e.authority.readable q ∧ e.authority.writable q)
    (hreadPerm : ∀ q, spec.readable m a q → e.authority.readable q)
    (hc1Name : e.calleeName c1Base = "lantern_is_within_slot_range")
    (haligned : (e.cpu.regs.get .rsp).toNat % 16 = 8)
    (hfits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstore_align : a.store % 8 = 0)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hdur_nz : 0 < slotDurationMs m a.store)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1)
    (hslot : slotNat < 2 ^ 64)
    (hcur : a.current_time_ms < 2 ^ 64)
    (hmem_store : ∀ q, Within a.store STORE_FIXED q → e.cpu.mem.read q = m q)
    (callOff retOff : Nat) (disp : Val)
    (hcall_ins : instrAt p disp1 disp2 callOff = some ⟨.call (.rel disp), 5⟩)
    (hcall_fit : callOff + 5 ≤ 114)
    (hret_fit : retOff < 114)
    (hdisp : disp = c1Base - (e.base + BitVec.ofNat 64 (callOff + 5)))
    (hret_off : retOff = callOff + 5)
    (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + BitVec.ofNat 64 callOff)
    (hdf : s.flags.df = false)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 88#64)
    (hmem : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    (hrdi : s.regs.get .rdi = addr a.store)
    (hrsi : s.regs.get .rsi = addr slotNat)
    (hrdx : s.regs.get .rdx = addr (slotsPerEpoch a.preset - 1))
    (hrcx : s.regs.get .rcx = addr a.current_time_ms) :
    ∃ s1 trC1 sRet,
      let insCall : Instr := ⟨.call (.rel disp), 5⟩
      combinedFetch p disp1 disp2 e.base c1Base s = some insCall ∧
      s1 = X86.step insCall s ∧
      Run (combinedFetch p disp1 disp2 e.base c1Base) s1 trC1 sRet ∧
      closes 0 trC1 = true ∧
      sRet.ms = none ∧
      sRet.rip = e.base + BitVec.ofNat 64 retOff ∧
      sRet.flags.df = false ∧
      sRet.regs.get .rsp = e.cpu.regs.get .rsp - 88#64 ∧
      sRet.regs.get .rax = BitVec.ofNat 64
        (IsWithinSlotRange.expectedFlag m ⟨a.store, slotNat, slotsPerEpoch a.preset - 1, a.current_time_ms⟩) ∧
      (∀ r ∈ sysvCalleeSaved, sRet.regs.get r = s.regs.get r) ∧
      (∀ q, ¬stack e q → sRet.mem.read q = e.cpu.mem.read q) ∧
      (∀ off : Nat, 8 ≤ off → off ≤ 48 →
        sRet.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) =
          s.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off)) ∧
      sRet.mem.readSize .q (e.cpu.regs.get .rsp) = s.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      trC1.length = iwsrSteps m a.store slotNat (slotsPerEpoch a.preset - 1) a.current_time_ms ∧
      calls e (observe s (insCall :: trC1.map Prod.snd)) = ["lantern_is_within_slot_range"] ∧
      (∀ x ∈ observe s (insCall :: trC1.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) ∧
      dataBytes e false (observe s (insCall :: trC1.map Prod.snd)) =
        (((iwsrReads (addr a.store) m a.store slotNat (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap
          DataAccess.addresses).filter (fun q => !(decide (stack e q)) && !(decide (code e q)))) ∧
      dataBytes e true (observe s (insCall :: trC1.map Prod.snd)) = [] := by
  have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hbound]; exact hfits.1
  have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hfits.2
  let insCall : Instr := ⟨.call (.rel disp), 5⟩
  have hfCall : combinedFetch p disp1 disp2 e.base c1Base s = some insCall := by
    apply fetchAt_caller_lift
    apply fetchAt_of_loaded (linkedBytes p disp1 disp2) (instrAt p disp1 disp2) e.base s callOff insCall
      (caller_bytesLoaded_of_mem_eq hload0 htext hnostk0 hmem) hrip hcall_ins
      (by rw [linkedBytes_size]; exact hcall_fit)
  have hret_addr_val : s.rip + 5#64 = e.base + BitVec.ofNat 64 retOff := by
    rw [hrip, hret_off, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hrip_c1 : s.rip + 5#64 + disp = c1Base := by
    rw [hret_addr_val, hdisp, hret_off, BitVec.add_comm, BitVec.sub_add_cancel]
  have hcanC1 : canonical (s.rip + 5#64 + disp) = true := by
    rw [hrip_c1]
    have h0 := bytesLoaded_canonical_at hload1 0 (by rw [c1Bytes_size]; decide)
    simpa [BitVec.add_zero] using h0
  let s1 := X86.step insCall s
  have hs1 := step_call_rel disp s hlive hcanC1
  have hrip1 : s1.rip = c1Base := by
    change (X86.step insCall s).rip = _
    rw [hs1.2.2.1, hrip_c1]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp - 96#64 := by
    change (X86.step insCall s).regs.get .rsp = _
    rw [hs1.2.2.2.2.1, hrsp, bv_sub_88_sub_8]
  have hm1_out : ∀ q, ¬stack e q → s1.mem.read q = e.cpu.mem.read q := by
    intro q hq
    rw [hs1.2.1, writeN_read_outside s.mem _ _ q 8 (fun j hj => by
      have hs : stack e (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
        change (_ - stackLow e).toNat < e.bound
        rw [stackLow, hbound, hrsp, bv_sub_88_sub_8]
        exact bv_sub_off_add_lt (e.cpu.regs.get .rsp) 96 j hge hle (by decide) (by decide) hj
      intro heq; subst heq; exact hq hs), hmem q hq]
  have hm1_store : ∀ q, Within a.store STORE_FIXED q → s1.mem.read q = m q := by
    intro q hq
    have hns : ¬stack e q := fun hs => (hapart q hs).2.1 hq
    rw [hm1_out q hns, hmem_store q hq]
  have hload1_s1 : bytesLoaded c1Bytes c1Base s1.mem :=
    callee_bytesLoaded_of_mem_eq hload1 hnostk1 hm1_out
  have hread_ret : s1.mem.readSize .q (s1.regs.get .rsp) = e.base + BitVec.ofNat 64 retOff := by
    have hfit96 : Fits (e.cpu.regs.get .rsp - 96#64).toNat 8 := bv_fit96 (e.cpu.regs.get .rsp) hge hle
    rw [hs1.2.1, hrsp1, show s.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 96#64 from by rw [hrsp, bv_sub_88_sub_8],
      readSize_q_writeN_self _ _ _ hfit96, hret_addr_val]
  have hcan_ret_s1 : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hread_ret]
    exact bytesLoaded_canonical_at hload0 retOff (by rw [linkedBytes_size]; exact hret_fit)
  let c1Args : IsWithinSlotRange.Args := ⟨a.store, slotNat, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
  let c1Env : Env :=
    { base := c1Base
      textSize := c1Bytes.size
      entryOffset := 0
      fetch := fetchAt c1Bytes c1InstrAt c1Base
      loaded := bytesLoaded c1Bytes c1Base
      valid := True
      calleeName := fun _ => "?"
      authority := e.authority
      cpu := s1
      bound := 8 }
  have hc1_stack_sub : ∀ q, stack c1Env q → stack e q := by
    intro q hq
    change (q - stackLow c1Env).toNat < 8 at hq
    change (q - stackLow e).toNat < e.bound
    rw [stackLow, hbound]
    simp only [stackLow, c1Env, hrsp1] at hq
    exact bv_sub_96_stack_sub (e.cpu.regs.get .rsp) q hge hle hq
  have hc1_stack_iff : ∀ q, stack c1Env q → (q - ((e.cpu.regs.get .rsp) - 96#64)).toNat < 8 := by
    intro q hq
    change (q - stackLow c1Env).toNat < 8 at hq
    simp only [stackLow, c1Env, hrsp1] at hq
    simpa [BitVec.add_sub_cancel] using hq
  have hstore_lt : a.store < 2 ^ 64 := by
    simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE] at hstore_fit; omega
  have hc1_dur : slotDurationMs s1.mem.read a.store = slotDurationMs m a.store := by
    unfold slotDurationMs
    exact u64At_of_sameMem s1.mem.read m (a.store + STORE_SLOT_DURATION_MS)
      (by simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at hstore_fit ⊢; omega)
      (fun j hj => hm1_store _ (by
        simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at hstore_fit ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hc1_gen : genesisTimeMs s1.mem.read a.store = genesisTimeMs m a.store := by
    unfold genesisTimeMs
    exact u64At_of_sameMem s1.mem.read m (a.store + STORE_GENESIS_TIME_MS)
      (by simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at hstore_fit ⊢; omega)
      (fun j hj => hm1_store _ (by
        simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at hstore_fit ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hc1_disp : disparity s1.mem.read a.store = disparity m a.store := by
    unfold disparity
    exact u64At_of_sameMem s1.mem.read m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
      (by simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hstore_fit ⊢; omega)
      (fun j hj => hm1_store _ (by
        simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at hstore_fit ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hc1_entry : IsWithinSlotRange.entry s1.mem.read c1Args := by
    refine ⟨hstore_align, hstore_fit, hslot, ?_, hcur, ?_, ?_⟩
    · change slotsPerEpoch a.preset - 1 < 2 ^ 64; cases a.preset <;> decide
    · unfold IsWithinSlotRange.slotDurationMs; have hd := hc1_dur; unfold slotDurationMs at hd; rw [hd]; exact hdur_nz
    · unfold IsWithinSlotRange.disparity; have hp := hc1_disp; unfold disparity at hp; rw [hp]; exact hclk
  have hc1_adm : Lantern.X86_64.lantern_is_within_slot_range.machine.admissible c1Env s1.mem.read c1Args := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hload1_s1
        live := hs1.1
        pc := by simp [c1Env, hrip1]
        memory := fun _ => rfl
        argCount := by simp [IsWithinSlotRange.argsList]
        argFit := fun x hx => by
          simp only [IsWithinSlotRange.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          have hr_lt : slotsPerEpoch a.preset - 1 < 2 ^ 64 := by cases a.preset <;> decide
          rcases hx with rfl | rfl | rfl | rfl
          · exact hstore_lt
          · exact hslot
          · exact hr_lt
          · exact hcur
        argValues := fun i hi => by
          match i with
          | 0 => simp [sysvArgRegs, c1Env, c1Args, IsWithinSlotRange.argsList]; rw [hs1.2.2.2.2.2 _ (by decide), hrdi]
          | 1 => simp [sysvArgRegs, c1Env, c1Args, IsWithinSlotRange.argsList]; rw [hs1.2.2.2.2.2 _ (by decide), hrsi]
          | 2 => simp [sysvArgRegs, c1Env, c1Args, IsWithinSlotRange.argsList]; rw [hs1.2.2.2.2.2 _ (by decide), hrdx]
          | 3 => simp [sysvArgRegs, c1Env, c1Args, IsWithinSlotRange.argsList]; rw [hs1.2.2.2.2.2 _ (by decide), hrcx]
          | n + 4 => simp [IsWithinSlotRange.argsList] at hi; omega
        direction := by change s1.flags.df = false; rw [hs1.2.2.2.1, hdf]
        aligned := by simp only [c1Env, hrsp1]; exact bv_sub_96_aligned _ hge hle haligned
        stackFits := by simp only [c1Env, hrsp1]; exact bv_sub_96_fits _ hge hle
        returnCanonical := by simp [c1Env]; exact hcan_ret_s1
        stackApart := fun q hq => by
          have hse := hc1_stack_sub q hq
          refine ⟨?_, ?_, False.elim⟩
          · exact fun hc => hnostk1 q hc hse
          · exact (hapart q hse).2.1
        dataApart := fun _ h => False.elim h
        codePerm := fun q hq => ⟨(hC1Auth q hq).1, (hC1Auth q hq).2.1⟩
        stackPerm := fun q hq => hstackPerm q (hc1_stack_sub q hq)
        readPerm := fun q hq => hreadPerm q hq
        writePerm := fun _ h => False.elim h }
  obtain ⟨⟨sRet, res, trC1, hrunC1, hclC1, rfl⟩, hAllC1⟩ :=
    Lantern.X86_64.lantern_is_within_slot_range.equal c1Env s1.mem.read c1Args hc1_entry hc1_adm
  obtain ⟨hGuar, hG_ret⟩ :=
    hAllC1 sRet _ ⟨trC1, hrunC1, hclC1, rfl⟩
  have hG_res := hGuar.result.2
  have hG_unch := hGuar.unchanged
  simp only [project] at hG_unch
  obtain ⟨hret_live, hlenC1, hreadsC1, hwritesC1, hncallC1, hrspC1⟩ :=
    @iwsr_trace_info c1Base m a.store slotNat (slotsPerEpoch a.preset - 1) a.current_time_ms s1 sRet trC1 hload1_s1 hstore_fit hm1_store hclk hslot (by change slotsPerEpoch a.preset - 1 < 2 ^ 64; cases a.preset <;> decide) hcur
      hs1.1 hrip1 (by rw [hs1.2.2.2.2.2 _ (by decide), hrdi])
      (by rw [hs1.2.2.2.2.2 _ (by decide), hrsi])
      (by rw [hs1.2.2.2.2.2 _ (by decide), hrdx])
      (by rw [hs1.2.2.2.2.2 _ (by decide), hrcx])
      hcan_ret_s1 hrunC1 hclC1
  have hflag_eq : IsWithinSlotRange.expectedFlag s1.mem.read c1Args =
      IsWithinSlotRange.expectedFlag m c1Args := by
    have hd : u64At s1.mem.read (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) =
        u64At m (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) := hc1_dur
    have hg : u64At s1.mem.read (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) =
        u64At m (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) := hc1_gen
    have hp : u64At s1.mem.read (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) =
        u64At m (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := hc1_disp
    unfold IsWithinSlotRange.expectedFlag IsWithinSlotRange.ref IsWithinSlotRange.configAt
      IsWithinSlotRange.storeAt IsWithinSlotRange.isWithinSlotRangeNat
      IsWithinSlotRange.slotDurationMs IsWithinSlotRange.genesisTimeMs IsWithinSlotRange.disparity
    dsimp only [c1Args]
    rw [hd, hg, hp]
  have hret_rip : sRet.rip = e.base + BitVec.ofNat 64 retOff := by
    rw [hG_ret.1]; exact hread_ret
  have hret_rsp : sRet.regs.get .rsp = (e.cpu.regs.get .rsp) - 88#64 := by
    rw [hG_ret.2.1]; change s1.regs.get .rsp + 8#64 = _; rw [hrsp1, bv_sub_96_add_8]
  have hret_rax : sRet.regs.get .rax = BitVec.ofNat 64 (IsWithinSlotRange.expectedFlag m c1Args) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : IsWithinSlotRange.expectedFlag m c1Args < 2 ^ 64 := by
      unfold IsWithinSlotRange.expectedFlag
      cases IsWithinSlotRange.ref m c1Args with
      | ok b => cases b <;> dsimp only <;> decide
      | error _ => cases IsWithinSlotRange.isWithinSlotRangeNat m c1Args <;> dsimp only <;> decide
    have hres : (sRet.regs.get .rax).toNat = IsWithinSlotRange.expectedFlag m c1Args := by
      change (sRet.regs.get .rax).toNat = _ at hG_res
      rw [hG_res, hflag_eq]
    rw [hres, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hret_saved : ∀ r ∈ sysvCalleeSaved, sRet.regs.get r = s.regs.get r := by
    intro r hr
    rw [hG_ret.2.2.1 r hr, hs1.2.2.2.2.2 r (by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  have hret_mem_out : ∀ q, ¬stack e q → sRet.mem.read q = e.cpu.mem.read q := by
    intro q hq
    have hns1 : ¬stack c1Env q := fun hs => hq (hc1_stack_sub q hs)
    rw [hG_unch q (by simp [IsWithinSlotRange.spec]) (by simp [IsWithinSlotRange.spec]) hns1, hm1_out q hq]
  have hG_mem : ∀ q, ¬stack c1Env q → sRet.mem.read q = s1.mem.read q := fun q hq =>
    hG_unch q (by simp [IsWithinSlotRange.spec]) (by simp [IsWithinSlotRange.spec]) hq
  have hret_mem_keep : ∀ off : Nat, (off = 0 ∨ (8 ≤ off ∧ off ≤ 48)) →
      sRet.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) = s.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) :=
    fun off hoff => call_iwsr_mem_keep e s s1 sRet c1Env hge hle hrsp hs1.2.1 hc1_stack_iff hG_mem off hoff
  have hret_mem_saved : ∀ off : Nat, 8 ≤ off → off ≤ 48 →
      sRet.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) = s.mem.readSize .q ((e.cpu.regs.get .rsp) - BitVec.ofNat 64 off) :=
    fun off ho1 ho2 => hret_mem_keep off (Or.inr ⟨ho1, ho2⟩)
  have hret_mem_ret : sRet.mem.readSize .q (e.cpu.regs.get .rsp) = s.mem.readSize .q (e.cpu.regs.get .rsp) := by
    simpa [BitVec.sub_zero] using hret_mem_keep 0 (Or.inl rfl)
  have hrunC1_lift : Run (combinedFetch p disp1 disp2 e.base c1Base) s1 trC1 sRet :=
    run_lift (fun _ _ hf => fetchAt_callee_lift hdisj01 hf) hrunC1
  have hret_df : sRet.flags.df = false := by
    exact hG_ret.2.2.2
  have hcalls : calls e (observe s (insCall :: trC1.map Prod.snd)) = ["lantern_is_within_slot_range"] := by
    have hnone : (observe s1 (trC1.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hnc := hncallC1 x hx
      cases hop : x.2.op <;> simp [callName, isCall, hop] at hnc ⊢
    have hcn : callName e s insCall = some "lantern_is_within_slot_range" := by
      simp only [callName, insCall]
      have htarget : s.rip + BitVec.ofNat 64 5 + disp = c1Base := hrip_c1
      rw [htarget, hc1Name]
    rw [calls, observe, List.filterMap_cons, hcn]
    dsimp only
    exact congrArg ("lantern_is_within_slot_range" :: ·) hnone
  have hstkUse : ∀ x ∈ observe s (insCall :: trC1.map Prod.snd), ((e.cpu.regs.get .rsp) + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
    intro x hx
    simp only [observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
    · have := hrspC1 x hx; rw [this, hrsp1]; exact bv_sub_off_le _ 96 hge hle (by decide)
  have hreads : dataBytes e false (observe s (insCall :: trC1.map Prod.snd)) =
      (((iwsrReads (addr a.store) m a.store slotNat (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap
        DataAccess.addresses).filter (fun q => !(decide (stack e q)) && !(decide (code e q)))) := by
    have hcall_r : ((accessOf insCall s).filter (·.write == false)) = [] := rfl
    have hret_addr_stk : ((([⟨false, s1.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
        (fun q => !(decide (stack e q)) && !(decide (code e q)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
        List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hsq : stack e (s1.regs.get .rsp + BitVec.ofNat 64 j) := by
        change (_ - stackLow e).toNat < e.bound
        rw [stackLow, hbound, hrsp1]; bv_omega
      simp [hsq]
    simp only [dataBytes, observe, accessList, List.flatMap_cons, List.filter_append, hcall_r, List.nil_append]
    rw [← accessList, hreadsC1, List.flatMap_append, List.filter_append, hret_addr_stk, List.append_nil]
  have hwrites : dataBytes e true (observe s (insCall :: trC1.map Prod.snd)) = [] := by
    have hcall_w : ((((accessOf insCall s).filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun q => !(decide (stack e q)) && !(decide (code e q)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [accessOf, dataAccesses, insCall, Option.getD_some, List.filter_cons,
        beq_self_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hsq : stack e (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
        change (_ - stackLow e).toNat < e.bound
        rw [stackLow, hbound, hrsp]; bv_omega
      simp [hsq]
    simp only [dataBytes, observe, accessList, List.flatMap_cons, List.filter_append,
      List.flatMap_append, List.filter_append]
    rw [← accessList, hwritesC1, hcall_w]; rfl
  exact ⟨s1, trC1, sRet, hfCall, rfl, hrunC1_lift, hclC1, hret_live, hret_rip, hret_df, hret_rsp,
    hret_rax, hret_saved, hret_mem_out, hret_mem_saved, hret_mem_ret, hlenC1, hcalls, hstkUse, hreads, hwrites⟩

private theorem iwsrSteps_le (m : Lantern.Reference.Memory) (store slot range cur : Nat)
    (hclk : cur + disparity m store < 2 ^ 64 - 1) :
    iwsrSteps m store slot range cur ≤ 33 := by
  by_cases hfut : cur + disparity m store < slot * slotDurationMs m store + genesisTimeMs m store
  · unfold iwsrSteps iwsrSlotTimeSteps iwsrWithDisp2Steps
    simp only [hfut, ↓reduceIte]; repeat (split <;> try omega)
  · have hlt : slot * slotDurationMs m store + genesisTimeMs m store < 2 ^ 64 := by omega
    have hf1 : ¬(2 ^ 64 ≤ slot * slotDurationMs m store) := by omega
    have hf2 : ¬(2 ^ 64 ≤ slot * slotDurationMs m store + genesisTimeMs m store) := by omega
    unfold iwsrSteps iwsrSlotTimeSteps iwsrWithDisp2Steps
    simp only [hfut, hf1, hf2, ↓reduceIte]
    repeat (split <;> try omega)

private def expectedReads (storeAddr : Val) (m : Lantern.Reference.Memory) (a : Args) :
    List DataAccess :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  let r1 := if 2 ^ 64 ≤ a.epoch * S then []
            else iwsrReads storeAddr m a.store (a.epoch * S) R a.current_time_ms
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then r1
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then r1
    else r1 ++ iwsrReads storeAddr m a.store ((a.epoch + 1) * S) R a.current_time_ms
  else if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then r1
  else if 2 ^ 64 ≤ a.epoch + 1 then r1
  else if 2 ^ 64 ≤ (a.epoch + 1) * S then r1
  else r1 ++ iwsrReads storeAddr m a.store ((a.epoch + 1) * S) R a.current_time_ms

private def expectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  let c1 := if 2 ^ 64 ≤ a.epoch * S then [] else ["lantern_is_within_slot_range"]
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then c1
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then c1
    else c1 ++ ["lantern_is_within_slot_range"]
  else if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then c1
  else if 2 ^ 64 ≤ a.epoch + 1 then c1
  else if 2 ^ 64 ≤ (a.epoch + 1) * S then c1
  else c1 ++ ["lantern_is_within_slot_range"]

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then 11 + 2 + 3 + 1 + 8
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then 11 + 2 + 6 + 1 + 8
    else 11 + 2 + 6 + 5 + iwsrSteps m a.store ((a.epoch + 1) * S) R a.current_time_ms + 1 + 8
  else
    let s1 := iwsrSteps m a.store (a.epoch * S) R a.current_time_ms
    if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then
      11 + 2 + 5 + s1 + 2 + 8
    else if 2 ^ 64 ≤ a.epoch + 1 then 11 + 2 + 5 + s1 + 2 + 3 + 1 + 8
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then 11 + 2 + 5 + s1 + 2 + 6 + 1 + 8
    else 11 + 2 + 5 + s1 + 2 + 6 + 5 + iwsrSteps m a.store ((a.epoch + 1) * S) R a.current_time_ms + 1 + 8

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1) :
    expectedSteps m a ≤ 106 := by
  have h1 := iwsrSteps_le m a.store (a.epoch * slotsPerEpoch a.preset) (slotsPerEpoch a.preset - 1) a.current_time_ms hclk
  have h2 := iwsrSteps_le m a.store ((a.epoch + 1) * slotsPerEpoch a.preset) (slotsPerEpoch a.preset - 1) a.current_time_ms hclk
  unfold expectedSteps
  by_cases h1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset
  · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1
    · simp [h1, h2]
    · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2, h3] <;> omega
  · by_cases h4 : IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0
    · simp [h1, h4]; omega
    · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1
      · simp [h1, h4, h2]; omega
      · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h4, h2, h3] <;> omega

private theorem expectedCalls_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ c ∈ expectedCalls m a, c ∈ spec.callees := by
  intro c hc
  unfold expectedCalls at hc
  dsimp only at hc
  by_cases h1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset <;> simp only [h1, ↓reduceIte] at hc
  · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1 <;> simp only [h2, ↓reduceIte] at hc
    · simp at hc
    · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h3] at hc; subst hc; decide
  · by_cases h4 : IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0
    · split at hc
      · simp only [List.mem_singleton] at hc; subst hc; decide
      · contradiction
    · split at hc
      · contradiction
      · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1 <;> simp only [h2, ↓reduceIte] at hc
        · simp at hc; subst hc; decide
        · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h3] at hc
          · subst hc; decide
          · rcases hc with rfl | rfl <;> decide

private theorem expectedReads_within (m : Lantern.Reference.Memory) (a : Args)
    (hstore_fit : Fits a.store STORE_FIXED) :
    ∀ da ∈ expectedReads (addr a.store) m a, ∀ q ∈ da.addresses, Within a.store STORE_FIXED q := by
  have hda_in : ∀ (slot : Nat), ∀ da ∈ iwsrReads (addr a.store) m a.store slot (slotsPerEpoch a.preset - 1) a.current_time_ms,
      ∀ q ∈ da.addresses, Within a.store STORE_FIXED q := by
    intro slot da hda q hq
    unfold iwsrReads iwsrSlotTimeReads at hda
    have hsplit : da = ⟨false, addr a.store + 0x1a0#64, 8⟩ ∨
        da = ⟨false, addr a.store + 0x10#64, 8⟩ ∨
        da = ⟨false, addr a.store + 0x280#64, 8⟩ := by
      have hst : ∀ x ∈ iwsrSlotTimeReads (addr a.store) m a.store slot,
          x = ⟨false, addr a.store + 0x1a0#64, 8⟩ ∨ x = ⟨false, addr a.store + 0x10#64, 8⟩ := by
        intro x hx; unfold iwsrSlotTimeReads at hx
        split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> simp
      have hst2 : ∀ x ∈ iwsrSlotTimeReads (addr a.store) m a.store (slot + (slotsPerEpoch a.preset - 1) + 1),
          x = ⟨false, addr a.store + 0x1a0#64, 8⟩ ∨ x = ⟨false, addr a.store + 0x10#64, 8⟩ := by
        intro x hx; unfold iwsrSlotTimeReads at hx
        split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> simp
      dsimp only at hda
      split at hda
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with h | rfl; exact (hst da h).imp id Or.inl; exact Or.inr (Or.inr rfl)
      · split at hda
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with h | rfl; exact (hst da h).imp id Or.inl; exact Or.inr (Or.inr rfl)
        · split at hda
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
            rcases hda with h | rfl; exact (hst da h).imp id Or.inl; exact Or.inr (Or.inr rfl)
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
            rcases hda with ((h | rfl) | h) | rfl
            · exact (hst da h).imp id Or.inl
            · exact Or.inr (Or.inr rfl)
            · exact (hst2 da h).imp id Or.inl
            · exact Or.inr (Or.inr rfl)
    simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE] at hstore_fit
    rcases hsplit with rfl | rfl | rfl <;>
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Within, addr, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE]
        have ha : (BitVec.ofNat 64 a.store).toNat = a.store := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        bv_omega
  intro da hda q hq
  unfold expectedReads at hda
  dsimp only at hda
  by_cases h1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset <;> simp only [h1, ↓reduceIte] at hda
  · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1 <;> simp only [h2, ↓reduceIte] at hda
    · simp at hda
    · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp only [h3, ↓reduceIte, List.nil_append] at hda
      · simp at hda
      · exact hda_in _ da hda q hq
  · by_cases h4 : IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0
    · split at hda
      · exact hda_in _ da hda q hq
      · contradiction
    · split at hda
      · contradiction
      · by_cases h2 : 2 ^ 64 ≤ a.epoch + 1 <;> simp only [h2, ↓reduceIte] at hda
        · exact hda_in _ da hda q hq
        · by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp only [h3, ↓reduceIte] at hda
          · exact hda_in _ da hda q hq
          · rw [List.mem_append] at hda; rcases hda with h | h <;> exact hda_in _ da h q hq

private theorem check2_and_epilogue
    {p : Preset} {disp1 disp2 c1Base : Val}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = 104)
    (htext : e.textSize = 114)
    (hload0 : bytesLoaded (linkedBytes p disp1 disp2) e.base e.cpu.mem)
    (hload1 : bytesLoaded c1Bytes c1Base e.cpu.mem)
    (hdisj01 : ∀ q, (q - e.base).toNat < bytes0.size → ¬((q - c1Base).toNat < c1Bytes.size))
    (hnostk0 : ∀ q, code e q → ¬stack e q)
    (hnostk1 : ∀ q, (q - c1Base).toNat < c1Bytes.size → ¬stack e q)
    (hapart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (hC1Auth : ∀ q, (q - c1Base).toNat < c1Bytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hstackPerm : ∀ q, stack e q → e.authority.readable q ∧ e.authority.writable q)
    (hreadPerm : ∀ q, spec.readable m a q → e.authority.readable q)
    (hc1Name : e.calleeName c1Base = "lantern_is_within_slot_range")
    (haligned : (e.cpu.regs.get .rsp).toNat % 16 = 8)
    (hcanRet : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hfits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hpreset : a.preset = p)
    (hdisp2 : disp2 = c1Base - (e.base + 95#64))
    (hstore_align : a.store % 8 = 0)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hdur_nz : 0 < slotDurationMs m a.store)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1)
    (hep : a.epoch < 2 ^ 64) (hcur : a.current_time_ms < 2 ^ 64)
    (hmem_store : ∀ q, Within a.store STORE_FIXED q → e.cpu.mem.read q = m q)
    (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + 0x39#64)
    (hdf : s.flags.df = false)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 88#64)
    (hrbx : s.regs.get .rbx = addr a.store)
    (hrbp : s.regs.get .rbp = addr a.epoch)
    (hr12 : s.regs.get .r12 = addr a.current_time_ms)
    (hmem : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    (hsaved_rbx : s.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : s.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : s.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : s.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : s.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : s.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hsaved_ret : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) :
    ∃ tr f,
      Run (combinedFetch p disp1 disp2 e.base c1Base) s tr f ∧
      closes 0 tr = true ∧
      f.ms = none ∧
      (f.regs.get .rax).toNat =
        (if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
          IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
         else 0) ∧
      (∀ q, ¬stack e q → f.mem.read q = e.cpu.mem.read q) ∧
      Returned e f ∧
      dataBytes e false (observe s (tr.map Prod.snd)) =
        (((if 2 ^ 64 ≤ a.epoch + 1 then []
           else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
           else iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
             (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
          (fun q => !(decide (stack e q)) && !(decide (code e q)))) ∧
      dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      calls e (observe s (tr.map Prod.snd)) =
        (if 2 ^ 64 ≤ a.epoch + 1 then []
         else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
         else ["lantern_is_within_slot_range"]) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) ∧
      tr.length =
        (if 2 ^ 64 ≤ a.epoch + 1 then 3 + 1 + 8
         else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then 6 + 1 + 8
         else 6 + 5 + iwsrSteps m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
           (slotsPerEpoch a.preset - 1) a.current_time_ms + 1 + 8) := by
  subst hpreset
  have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hbound]; exact hfits.1
  have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hfits.2
  let rsp0 := e.cpu.regs.get .rsp
  have hfetch_step : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      (∀ q, ¬stack e q → st.mem.read q = e.cpu.mem.read q) →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt a.preset disp1 disp2 off = some ins → off + ins.len ≤ 114 →
      combinedFetch a.preset disp1 disp2 e.base c1Base st = some ins := by
    intro st off ins hm hr hi hfit
    apply fetchAt_caller_lift
    apply fetchAt_of_loaded (linkedBytes a.preset disp1 disp2) (instrAt a.preset disp1 disp2) e.base st off ins
      (caller_bytesLoaded_of_mem_eq hload0 htext hnostk0 hm) hr hi (by rw [linkedBytes_size]; exact hfit)
  have hf39 := hfetch_step s 0x39 i39 hmem hrip rfl (by decide)
  let s1 := X86.step i39 s; have hs1 := step_lea_rbp1 s hlive
  have hrip1 : s1.rip = e.base + 0x3d#64 := by change (X86.step i39 s).rip = _; rw [hs1.2.2.1, hrip, BitVec.add_assoc]; rfl
  have hrsi1 : s1.regs.get .rsi = BitVec.ofNat 64 (a.epoch + 1) := by
    change (X86.step i39 s).regs.get .rsi = _
    rw [hs1.2.2.2.2.1, hrbp]; unfold addr; rw [← BitVec.ofNat_add]
  have hf3d := hfetch_step s1 0x3d i3d (hs1.2.1 ▸ hmem) hrip1 rfl (by decide)
  let s2 := X86.step i3d s1; have hs2 := step_test_rr .rsi 3 s1 hs1.1
  have hrip2 : s2.rip = e.base + 0x40#64 := by change (X86.step i3d s1).rip = _; rw [hs2.2.2.1, hrip1, BitVec.add_assoc]; rfl
  have hzf2 : s2.flags.zf = decide (BitVec.ofNat 64 (a.epoch + 1) = 0#64) := by
    change (X86.step i3d s1).flags.zf = _; rw [hs2.2.2.2.2.1, hrsi1]
  have hf40 := hfetch_step s2 0x40 i40 (hs2.2.1 ▸ hs1.2.1 ▸ hmem) hrip2 rfl (by decide)
  let s3 := X86.step i40 s2
  have hcan40 : s2.flags.zf = true → canonical (s2.rip + 2#64 + 0x1f#64) = true := fun _ => by
    rw [hrip2, BitVec.add_assoc, BitVec.add_assoc, show (0x40#64 + (2#64 + 0x1f#64) : Val) = 0x61#64 from rfl]
    exact bytesLoaded_canonical_at hload0 0x61 (by rw [linkedBytes_size]; decide)
  have hs3 := step_jcc_e 0x1f#64 s2 hs2.1 hcan40
  have hmem3 : ∀ q, ¬stack e q → s3.mem.read q = e.cpu.mem.read q := by
    rw [hs3.2.1, hs2.2.1, hs1.2.1]; exact hmem
  have hm3_eq : s3.mem = s.mem := by rw [hs3.2.1, hs2.2.1, hs1.2.1]
  have hrsp3 : s3.regs.get .rsp = rsp0 - 88#64 := by
    rw [hs3.2.2.2.1, hs2.2.2.2.2.2, hs1.2.2.2.2.2 _ (by decide), hrsp]
  have hdf3 : s3.flags.df = false := by
    rw [hs3.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hdf]
  have hret_zero : ∀ (st : Cpu) (trA : List (Val × Instr)),
      Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s trA st →
      (∀ x ∈ observe s (trA.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = []) →
      st.ms = none → st.rip = e.base + 0x61#64 → st.flags.df = false →
      st.regs.get .rsp = rsp0 - 88#64 → st.mem = s.mem →
      ∃ tr f,
        Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s tr f ∧
        closes 0 tr = true ∧ f.ms = none ∧ f.regs.get .rax = 0#64 ∧
        (∀ q, ¬stack e q → f.mem.read q = e.cpu.mem.read q) ∧
        Returned e f ∧
        dataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
        dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
        calls e (observe s (tr.map Prod.snd)) = [] ∧
        (∀ x ∈ observe s (tr.map Prod.snd), (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104) ∧
        tr.length = trA.length + 1 + 8 := by
    intro st trA hrA hobsA hst_l hst_r hst_df hst_sp hst_m
    have hf61 := hfetch_step st 0x61 i61 (hst_m ▸ hmem) hst_r rfl (by decide)
    let st1 := X86.step i61 st; have hst1 := step_xor_eax st hst_l
    have hrip_ep : st1.rip = e.base + 0x63#64 := by change (X86.step i61 st).rip = _; rw [hst1.2.2.1, hst_r, BitVec.add_assoc]; rfl
    have hdf_ep : st1.flags.df = false := by rw [hst1.2.2.2.1, hst_df]
    have hrsp_ep : st1.regs.get .rsp = rsp0 - 88#64 := by rw [hst1.2.2.2.2.2 _ (by decide), hst_sp]
    have hm_ep : st1.mem = s.mem := hst1.2.1.trans hst_m
    obtain ⟨trEp, f, hrEp, hclEp, hlenEp, hmsEp, hmemEp, hraxEp, hretEp, hobsEp, hreadsEp, hwritesEp⟩ :=
      caller_epilogue e st1 hbound htext hload0 hnostk0 hcanRet hfits hst1.1 hrip_ep hdf_ep hrsp_ep
        (hm_ep ▸ hmem) (by rw [hm_ep]; exact hsaved_rbx) (by rw [hm_ep]; exact hsaved_rbp)
        (by rw [hm_ep]; exact hsaved_r12) (by rw [hm_ep]; exact hsaved_r13)
        (by rw [hm_ep]; exact hsaved_r14) (by rw [hm_ep]; exact hsaved_r15) (by rw [hm_ep]; exact hsaved_ret)
    let trMid := trA ++ [(st.rip, i61)]
    have hrMid : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s trMid st1 :=
      run_append hrA (.step hst_l hf61 (.nil _))
    have hobs_mid : observe s (trMid.map Prod.snd) = observe s (trA.map Prod.snd) ++ [(st, i61)] := by
      simp only [trMid, List.map_append, List.map_cons, List.map_nil, observe_append, observe]
      rw [run_foldl_eq hrA]
    have hobs_full : observe s ((trMid ++ trEp).map Prod.snd) =
        observe s (trA.map Prod.snd) ++ [(st, i61)] ++ observe st1 (trEp.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrMid, hobs_mid]
    have hfold_nc : ∀ (l : List (Val × Instr)) (u : Cpu),
        Run (combinedFetch a.preset disp1 disp2 e.base c1Base) u l st1 →
        (∀ x ∈ observe u (l.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false) →
        closes 0 (l ++ trEp) = closes 0 trEp := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons _ ys ih =>
        intro u hru hyu
        match hru with
        | .step (i := inst) _ _ hrys =>
          have hy0 := hyu (u, inst) (by simp [observe])
          have hys : ∀ z ∈ observe (X86.step inst u) (ys.map Prod.snd),
              isCall z.2 = false ∧ isReturn z.2 = false := fun z hz => hyu z (by simp [observe]; exact Or.inr hz)
          rw [List.cons_append, closes_prefix_noncall_nonret hy0.1 hy0.2]
          exact ih _ hrys hys
    have hobsMid_nc : ∀ x ∈ observe s (trMid.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false := by
      intro x hx; rw [hobs_mid, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨(hobsA x hx).1, (hobsA x hx).2.1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨rfl, rfl⟩
    refine ⟨trMid ++ trEp, f, run_append hrMid hrEp, by rw [hfold_nc trMid s hrMid hobsMid_nc, hclEp],
      hmsEp, by rw [hraxEp, hst1.2.2.2.2.1], fun q hq => by rw [hmemEp, hm_ep, hmem q hq], hretEp,
      ?_, ?_, ?_, ?_, ?_⟩
    · have h61 : accessOf i61 st = [] := rfl
      have ha_nil : accessList (observe s (trA.map Prod.snd)) = [] := by
        unfold accessList; rw [List.flatMap_eq_nil_iff]; intro x hx; exact (hobsA x hx).2.2.2
      have hacc_eq : accessList (observe s ((trMid ++ trEp).map Prod.snd)) =
          accessList (observe st1 (trEp.map Prod.snd)) := by
        simp only [hobs_full, accessList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, h61, List.append_nil]
        rw [← accessList, ha_nil, List.nil_append]
      simp only [dataBytes, hacc_eq]; exact hreadsEp
    · have h61 : accessOf i61 st = [] := rfl
      have ha_nil : accessList (observe s (trA.map Prod.snd)) = [] := by
        unfold accessList; rw [List.flatMap_eq_nil_iff]; intro x hx; exact (hobsA x hx).2.2.2
      have hacc_eq : accessList (observe s ((trMid ++ trEp).map Prod.snd)) =
          accessList (observe st1 (trEp.map Prod.snd)) := by
        simp only [hobs_full, accessList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, h61, List.append_nil]
        rw [← accessList, ha_nil, List.nil_append]
      simp only [dataBytes, hacc_eq]; exact hwritesEp
    · have hnc : ∀ x ∈ observe s (trMid.map Prod.snd), callName e x.1 x.2 = none := by
        intro x hx; have := hobsMid_nc x hx
        cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
      have hne_ep : (observe st1 (trEp.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro x hx
        have := (hobsEp x hx).1
        cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
      simp only [calls, List.map_append, observe_append, run_foldl_eq hrMid, List.filterMap_append]
      rw [List.filterMap_eq_nil_iff.mpr hnc, hne_ep]; rfl
    · intro x hx; rw [hobs_full, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact (hobsA x hx).2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rw [hst_sp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · exact (hobsEp x hx).2
    · simp [trMid, List.length_append, hlenEp]
  by_cases hov_add : 2 ^ 64 ≤ a.epoch + 1
  · have heq0 : a.epoch + 1 = 2 ^ 64 := by omega
    have hzf_t : s2.flags.zf = true := by rw [hzf2, heq0]; decide
    have hrip3 : s3.rip = e.base + 0x61#64 := by
      change (X86.step i40 s2).rip = _
      rw [hs3.2.2.2.2, hzf_t]; simp only [↓reduceIte, hrip2, BitVec.add_assoc]; rfl
    let trA := [(s.rip, i39), (s1.rip, i3d), (s2.rip, i40)]
    have hrA : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s trA s3 :=
      .step hlive hf39 (.step hs1.1 hf3d (.step hs2.1 hf40 (.nil _)))
    have hobsA : ∀ x ∈ observe s (trA.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = [] := by
      intro x hx; simp only [observe, trA, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs1.2.2.2.2.2 _ (by decide), hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs2.2.2.2.2.2, hs1.2.2.2.2.2 _ (by decide), hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
    obtain ⟨tr, f, hr, hcl, hms, hrax, hmem_out, hret, hreads, hwrites, hcalls, hstk, hlen⟩ :=
      hret_zero s3 trA hrA hobsA hs3.1 hrip3 hdf3 hrsp3 hm3_eq
    have hnc : ¬(a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) := by omega
    refine ⟨tr, f, hr, hcl, hms, by rw [hrax]; simp only [hnc, ↓reduceIte]; rfl, hmem_out, hret,
      by simp [hov_add, hreads], hwrites, by simp [hov_add, hcalls], hstk,
      by simp [hov_add, hlen, trA]⟩
  · have hep1_lt : a.epoch + 1 < 2 ^ 64 := Nat.lt_of_not_le hov_add
    have hzf_f : s2.flags.zf = false := by
      rw [hzf2, decide_eq_false_iff_not]
      intro h
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep1_lt] at h1
      change a.epoch + 1 = 0 at h1; omega
    have hrip3 : s3.rip = e.base + 0x42#64 := by
      change (X86.step i40 s2).rip = _
      rw [hs3.2.2.2.2, hzf_f]; simp only [Bool.false_eq_true, ↓reduceIte, hrip2, BitVec.add_assoc]; rfl
    have hrsi3 : s3.regs.get .rsi = BitVec.ofNat 64 (a.epoch + 1) := by rw [hs3.2.2.2.1, hs2.2.2.2.2.2, hrsi1]
    have hrbx3 : s3.regs.get .rbx = addr a.store := by
      rw [hs3.2.2.2.1, hs2.2.2.2.2.2, hs1.2.2.2.2.2 _ (by decide), hrbx]
    have hr12_3 : s3.regs.get .r12 = addr a.current_time_ms := by
      rw [hs3.2.2.2.1, hs2.2.2.2.2.2, hs1.2.2.2.2.2 _ (by decide), hr12]
    have hf42 := hfetch_step s3 0x42 i42 hmem3 hrip3 rfl (by decide)
    let s4 := X86.step i42 s3; have hs4 := step_mov_rr .rax .rsi 3 s3 hs3.1
    have hrip4 : s4.rip = e.base + 0x45#64 := by change (X86.step i42 s3).rip = _; rw [hs4.2.2.1, hrip3, BitVec.add_assoc]; rfl
    have hrax4 : s4.regs.get .rax = BitVec.ofNat 64 (a.epoch + 1) := by
      change (X86.step i42 s3).regs.get .rax = _; rw [hs4.2.2.2.2.1, hrsi3]
    have hf45 := hfetch_step s4 0x45 (i45 a.preset) (hs4.2.1 ▸ hmem3) hrip4 rfl (by cases a.preset <;> decide)
    have hamt45 : 0 < Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) ∧
        Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) < 64 := by
      cases a.preset <;> decide
    let s5 := X86.step (i45 a.preset) s4; have hs5 := step_shift_shr .rax _ hamt45 s4 hs4.1
    have hrip5 : s5.rip = e.base + 0x49#64 := by change (X86.step (i45 a.preset) s4).rip = _; rw [hs5.2.2.1, hrip4, BitVec.add_assoc]; rfl
    have hcnt45 : Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) = 64 - log2SlotsPerEpoch a.preset := by
      cases a.preset <;> decide
    have hzf5 : s5.flags.zf = decide ((a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) := by
      change (X86.step (i45 a.preset) s4).flags.zf = _
      rw [hs5.2.2.2.2.1, hcnt45, hrax4]
      have hsh : (BitVec.ofNat 64 (a.epoch + 1) >>> (64 - log2SlotsPerEpoch a.preset) = 0#64) ↔
          (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 := by
        rw [← shift_zero_iff_mul_lt hep1_lt]
        constructor
        · intro h
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep1_lt] at h1
          exact h1
        · intro h
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep1_lt]
          exact h
      exact decide_eq_decide.mpr hsh
    have hf49 := hfetch_step s5 0x49 i49 (hs5.2.1 ▸ hs4.2.1 ▸ hmem3) hrip5 rfl (by decide)
    let s6 := X86.step i49 s5
    have hcan49 : s5.flags.zf = false → canonical (s5.rip + 2#64 + 0x16#64) = true := fun _ => by
      rw [hrip5, BitVec.add_assoc, BitVec.add_assoc, show (0x49#64 + (2#64 + 0x16#64) : Val) = 0x61#64 from rfl]
      exact bytesLoaded_canonical_at hload0 0x61 (by rw [linkedBytes_size]; decide)
    have hs6 := step_jcc_ne 0x16#64 s5 hs5.1 hcan49
    have hm6_eq : s6.mem = s.mem := by rw [hs6.2.1, hs5.2.1, hs4.2.1, hm3_eq]
    have hrsp6 : s6.regs.get .rsp = rsp0 - 88#64 := by
      rw [hs6.2.2.2.1, hs5.2.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hrsp3]
    have hdf6 : s6.flags.df = false := by
      rw [hs6.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hdf3]
    let trB := [(s.rip, i39), (s1.rip, i3d), (s2.rip, i40), (s3.rip, i42), (s4.rip, i45 a.preset), (s5.rip, i49)]
    have hrB : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s trB s6 :=
      .step hlive hf39 (.step hs1.1 hf3d (.step hs2.1 hf40 (.step hs3.1 hf42 (.step hs4.1 hf45 (.step hs5.1 hf49 (.nil _))))))
    have hobsB : ∀ x ∈ observe s (trB.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = [] := by
      intro x hx; simp only [observe, trB, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs1.2.2.2.2.2 _ (by decide), hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs2.2.2.2.2.2, hs1.2.2.2.2.2 _ (by decide), hrsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hrsp3]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs4.2.2.2.2.2 _ (by decide), hrsp3]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs5.2.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hrsp3]; exact bv_sub_off_le _ 88 hge hle (by decide)
    by_cases hov_mul : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset
    · have hzf_f5 : s5.flags.zf = false := by rw [hzf5]; exact decide_eq_false (by omega)
      have hrip6 : s6.rip = e.base + 0x61#64 := by
        change (X86.step i49 s5).rip = _
        rw [hs6.2.2.2.2, hzf_f5]; simp only [↓reduceIte, hrip5, BitVec.add_assoc]; rfl
      obtain ⟨tr, f, hr, hcl, hms, hrax, hmem_out, hret, hreads, hwrites, hcalls, hstk, hlen⟩ :=
        hret_zero s6 trB hrB hobsB hs6.1 hrip6 hdf6 hrsp6 hm6_eq
      have hnc : ¬(a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) := by omega
      refine ⟨tr, f, hr, hcl, hms, by rw [hrax]; simp only [hnc, ↓reduceIte]; rfl, hmem_out, hret,
        by simp [hov_add, hov_mul, hreads], hwrites, by simp [hov_add, hov_mul, hcalls], hstk,
        by simp [hov_add, hov_mul, hlen, trB]⟩
    · have hmul_lt : (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 := Nat.lt_of_not_le hov_mul
      have hzf_t5 : s5.flags.zf = true := by rw [hzf5]; exact decide_eq_true hmul_lt
      have hrip6 : s6.rip = e.base + 0x4b#64 := by
        change (X86.step i49 s5).rip = _
        rw [hs6.2.2.2.2, hzf_t5]; simp only [Bool.true_eq_false, ↓reduceIte, hrip5, BitVec.add_assoc]; rfl
      have hmem6 : ∀ q, ¬stack e q → s6.mem.read q = e.cpu.mem.read q := fun q hq => by rw [hm6_eq]; exact hmem q hq
      have hrbx6 : s6.regs.get .rbx = addr a.store := by
        rw [hs6.2.2.2.1, hs5.2.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hrbx3]
      have hrsi6 : s6.regs.get .rsi = BitVec.ofNat 64 (a.epoch + 1) := by
        rw [hs6.2.2.2.1, hs5.2.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hrsi3]
      have hr12_6 : s6.regs.get .r12 = addr a.current_time_ms := by
        rw [hs6.2.2.2.1, hs5.2.2.2.2.2.2 _ (by decide), hs4.2.2.2.2.2 _ (by decide), hr12_3]
      have hf4b := hfetch_step s6 0x4b i4b hmem6 hrip6 rfl (by decide)
      let s7 := X86.step i4b s6; have hs7 := step_mov_rr .rdi .rbx 3 s6 hs6.1
      have hrip7 : s7.rip = e.base + 0x4e#64 := by change (X86.step i4b s6).rip = _; rw [hs7.2.2.1, hrip6, BitVec.add_assoc]; rfl
      have hf4e := hfetch_step s7 0x4e (i4e a.preset) (hs7.2.1 ▸ hmem6) hrip7 rfl (by cases a.preset <;> decide)
      have hamt4e : 0 < Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) ∧
          Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) < 64 := by
        cases a.preset <;> decide
      let s8 := X86.step (i4e a.preset) s7; have hs8 := step_shift_shl .rsi _ hamt4e s7 hs7.1
      have hrip8 : s8.rip = e.base + 0x52#64 := by change (X86.step (i4e a.preset) s7).rip = _; rw [hs8.2.2.1, hrip7, BitVec.add_assoc]; rfl
      have hf52 := hfetch_step s8 0x52 (i52 a.preset) (hs8.2.1 ▸ hs7.2.1 ▸ hmem6) hrip8 rfl (by cases a.preset <;> decide)
      let s9 := X86.step (i52 a.preset) s8; have hs9 := step_mov_d_imm .rdx (if a.preset = .mainnet then 31#64 else 7#64) 5 s8 hs8.1
      have hrip9 : s9.rip = e.base + 0x57#64 := by change (X86.step (i52 a.preset) s8).rip = _; rw [hs9.2.2.1, hrip8, BitVec.add_assoc]; rfl
      have hf57 := hfetch_step s9 0x57 i57 (hs9.2.1 ▸ hs8.2.1 ▸ hs7.2.1 ▸ hmem6) hrip9 rfl (by decide)
      let s10 := X86.step i57 s9; have hs10 := step_mov_rr .rcx .r12 3 s9 hs9.1
      have hrip10 : s10.rip = e.base + 0x5a#64 := by change (X86.step i57 s9).rip = _; rw [hs10.2.2.1, hrip9, BitVec.add_assoc]; rfl
      have hm10_eq : s10.mem = s.mem := by rw [hs10.2.1, hs9.2.1, hs8.2.1, hs7.2.1, hm6_eq]
      have hmem10 : ∀ q, ¬stack e q → s10.mem.read q = e.cpu.mem.read q := fun q hq => by rw [hm10_eq]; exact hmem q hq
      have hdf10 : s10.flags.df = false := by rw [hs10.2.2.2.1, hs9.2.2.2.1, hs8.2.2.2.1, hs7.2.2.2.1, hdf6]
      have hrsp10 : s10.regs.get .rsp = rsp0 - 88#64 := by
        rw [hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide),
          hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide), hrsp6]
      have hrdi10 : s10.regs.get .rdi = addr a.store := by
        rw [hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide)]
        change (X86.step i4b s6).regs.get .rdi = _; rw [hs7.2.2.2.2.1, hrbx6]
      have hrsi10 : s10.regs.get .rsi = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by
        rw [hs10.2.2.2.2.2 _ (by decide), hs9.2.2.2.2.2 _ (by decide)]
        change (X86.step (i4e a.preset) s7).regs.get .rsi = _
        rw [hs8.2.2.2.2.1, hs7.2.2.2.2.2 _ (by decide), hrsi6]
        apply BitVec.eq_of_toNat_eq
        have hcnt4e : Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) = log2SlotsPerEpoch a.preset := by
          cases a.preset <;> decide
        rw [hcnt4e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep1_lt]
        unfold addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt, slotsPerEpoch_eq_pow, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by rw [← slotsPerEpoch_eq_pow]; exact hmul_lt)
      have hrdx10 : s10.regs.get .rdx = addr (slotsPerEpoch a.preset - 1) := by
        rw [hs10.2.2.2.2.2 _ (by decide)]
        change (X86.step (i52 a.preset) s8).regs.get .rdx = _
        rw [hs9.2.2.2.2.1]; cases a.preset <;> decide
      have hrcx10 : s10.regs.get .rcx = addr a.current_time_ms := by
        change (X86.step i57 s9).regs.get .rcx = _
        rw [hs10.2.2.2.2.1, hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide),
          hs7.2.2.2.2.2 _ (by decide), hr12_6]
      obtain ⟨sc1, trC1, sRet, hfCall, hsc1_eq, hrunC1, hclC1, hret_l, hret_rip, hret_df, hret_rsp,
          hret_rax, _, hret_mem_out, hret_mem_saved, hret_mem_ret, hlenC1, hcallsC1, hstkC1, hreadsC1, hwritesC1⟩ :=
        call_iwsr e m a ((a.epoch + 1) * slotsPerEpoch a.preset)
          hbound htext hload0 hload1 hdisj01 hnostk0 hnostk1 hapart hC1Auth hstackPerm hreadPerm hc1Name
          haligned hfits hstore_align hstore_fit hdur_nz hclk hmul_lt hcur hmem_store
          0x5a 0x5f disp2 rfl (by decide) (by decide) hdisp2 rfl
          s10 hs10.1 hrip10 hdf10 hrsp10 hmem10 hrdi10 hrsi10 hrdx10 hrcx10
      have hf5f := hfetch_step sRet 0x5f i5f hret_mem_out hret_rip rfl (by decide)
      have hcan5f : canonical (sRet.rip + 2#64 + 2#64) = true := by
        rw [hret_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x5f#64 + (2#64 + 2#64) : Val) = 0x63#64 from rfl]
        exact bytesLoaded_canonical_at hload0 0x63 (by rw [linkedBytes_size]; decide)
      let s11 := X86.step i5f sRet; have hs11 := step_jmp_rel 2#64 2 sRet hret_l hcan5f
      have hrip11 : s11.rip = e.base + 0x63#64 := by
        change (X86.step i5f sRet).rip = _; rw [hs11.2.2.2.2, hret_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hmem11 : ∀ q, ¬stack e q → s11.mem.read q = e.cpu.mem.read q := fun q hq => by rw [hs11.2.1]; exact hret_mem_out q hq
      have hsaved11 : ∀ off : Nat, 8 ≤ off → off ≤ 48 →
          s11.mem.readSize .q (rsp0 - BitVec.ofNat 64 off) = s.mem.readSize .q (rsp0 - BitVec.ofNat 64 off) := by
        intro off ho1 ho2; rw [hs11.2.1, hret_mem_saved off ho1 ho2, hm10_eq]
      obtain ⟨trEp, f, hrEp, hclEp, hlenEp, hmsEp, hmemEp, hraxEp, hretEp, hobsEp, hreadsEp, hwritesEp⟩ :=
        caller_epilogue e s11 hbound htext hload0 hnostk0 hcanRet hfits hs11.1 hrip11
          (by rw [hs11.2.2.1, hret_df]) (by rw [hs11.2.2.2.1, hret_rsp])
          hmem11 (by rw [hsaved11 8 (by decide) (by decide)]; exact hsaved_rbx)
          (by rw [hsaved11 16 (by decide) (by decide)]; exact hsaved_rbp)
          (by rw [hsaved11 24 (by decide) (by decide)]; exact hsaved_r12)
          (by rw [hsaved11 32 (by decide) (by decide)]; exact hsaved_r13)
          (by rw [hsaved11 40 (by decide) (by decide)]; exact hsaved_r14)
          (by rw [hsaved11 48 (by decide) (by decide)]; exact hsaved_r15)
          (by rw [hs11.2.1, hret_mem_ret, hm10_eq]; exact hsaved_ret)
      let trPrep2 := [(s6.rip, i4b), (s7.rip, i4e a.preset), (s8.rip, i52 a.preset), (s9.rip, i57)]
      have hrPrep2 : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s6 trPrep2 s10 :=
        .step hs6.1 hf4b (.step hs7.1 hf4e (.step hs8.1 hf52 (.step hs9.1 hf57 (.nil _))))
      let trPre := trB ++ trPrep2
      have hrPre : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s trPre s10 := run_append hrB hrPrep2
      let trTail := (sRet.rip, i5f) :: trEp
      have hrTail : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) sRet trTail f := .step hret_l hf5f hrEp
      have hclTail : closes 0 trTail = true := by rw [closes_prefix_noncall_nonret rfl rfl]; exact hclEp
      let trCallPart := (s10.rip, i5a disp2) :: (trC1 ++ trTail)
      have hrCallPart : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s10 trCallPart f :=
        .step hs10.1 hfCall (hsc1_eq ▸ run_append hrunC1 hrTail)
      have hclCallPart : closes 0 trCallPart = true := closes_call_append rfl rfl hclC1 hclTail
      have hfold_nc : ∀ (l : List (Val × Instr)) (u : Cpu),
          Run (combinedFetch a.preset disp1 disp2 e.base c1Base) u l s10 →
          (∀ x ∈ observe u (l.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false) →
          closes 0 (l ++ trCallPart) = closes 0 trCallPart := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons _ ys ih =>
          intro u hru hyu
          match hru with
          | .step (i := inst) _ _ hrys =>
            have hy0 := hyu (u, inst) (by simp [observe])
            have hys : ∀ z ∈ observe (X86.step inst u) (ys.map Prod.snd),
                isCall z.2 = false ∧ isReturn z.2 = false := fun z hz => hyu z (by simp [observe]; exact Or.inr hz)
            rw [List.cons_append, closes_prefix_noncall_nonret hy0.1 hy0.2]
            exact ih _ hrys hys
      have hobsPrep2 : ∀ x ∈ observe s6 (trPrep2.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
          (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = [] := by
        intro x hx; simp only [observe, trPrep2, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hrsp6]; exact bv_sub_off_le _ 88 hge hle (by decide)
        · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs7.2.2.2.2.2 _ (by decide), hrsp6]; exact bv_sub_off_le _ 88 hge hle (by decide)
        · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide), hrsp6]; exact bv_sub_off_le _ 88 hge hle (by decide)
        · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs9.2.2.2.2.2 _ (by decide), hs8.2.2.2.2.2 _ (by decide), hs7.2.2.2.2.2 _ (by decide), hrsp6]; exact bv_sub_off_le _ 88 hge hle (by decide)
      have hobsPre_eq : observe s (trPre.map Prod.snd) = observe s (trB.map Prod.snd) ++ observe s6 (trPrep2.map Prod.snd) := by
        simp only [trPre, List.map_append, observe_append, run_foldl_eq hrB]
      have hobsPre : ∀ x ∈ observe s (trPre.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
          (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = [] := by
        intro x hx; rw [hobsPre_eq, List.mem_append] at hx
        rcases hx with hx | hx; exact hobsB x hx; exact hobsPrep2 x hx
      have hobs_full : observe s ((trPre ++ trCallPart).map Prod.snd) =
          observe s (trPre.map Prod.snd) ++ observe s10 (i5a disp2 :: trC1.map Prod.snd) ++
          [(sRet, i5f)] ++ observe s11 (trEp.map Prod.snd) := by
        have hstep_c : observe (X86.step (i5a disp2) s10) (trC1.map Prod.snd ++ (i5f :: trEp.map Prod.snd)) =
            observe (X86.step (i5a disp2) s10) (trC1.map Prod.snd) ++ observe sRet (i5f :: trEp.map Prod.snd) := by
          rw [observe_append, ← hsc1_eq, run_foldl_eq hrunC1]
        simp only [trCallPart, trTail, List.map_append, List.map_cons, observe_append, run_foldl_eq hrPre,
          observe, hstep_c, List.append_assoc]
        rfl
      have hf_rax : (f.regs.get .rax).toNat =
          IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ := by
        rw [hraxEp]; change (s11.regs.get .rax).toNat = _
        rw [hs11.2.2.2.1, hret_rax, BitVec.toNat_ofNat]
        have hlt : IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ < 2 ^ 64 := by
          unfold IsWithinSlotRange.expectedFlag
          cases IsWithinSlotRange.ref m _ with
          | ok b => cases b <;> dsimp only <;> decide
          | error _ => cases IsWithinSlotRange.isWithinSlotRangeNat m _ <;> dsimp only <;> decide
        exact Nat.mod_eq_of_lt hlt
      have haccPre_nil : accessList (observe s (trPre.map Prod.snd)) = [] := by
        unfold accessList; rw [List.flatMap_eq_nil_iff]; intro x hx; exact (hobsPre x hx).2.2.2
      have hreadsPre_nil : dataBytes e false (observe s (trPre.map Prod.snd)) = [] := by
        unfold dataBytes; rw [haccPre_nil]; rfl
      have hwritesPre_nil : dataBytes e true (observe s (trPre.map Prod.snd)) = [] := by
        unfold dataBytes; rw [haccPre_nil]; rfl
      have hreads5f : dataBytes e false [(sRet, i5f)] = [] := rfl
      have hwrites5f : dataBytes e true [(sRet, i5f)] = [] := rfl
      have hreads_full : dataBytes e false (observe s ((trPre ++ trCallPart).map Prod.snd)) =
          (((iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
            (fun q => !(decide (stack e q)) && !(decide (code e q)))) := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append,
          hreadsPre_nil, hreadsC1, hreads5f, hreadsEp]; simp
      have hwrites_full : dataBytes e true (observe s ((trPre ++ trCallPart).map Prod.snd)) = [] := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append,
          hwritesPre_nil, hwritesC1, hwrites5f, hwritesEp]; rfl
      have hcalls_full : calls e (observe s ((trPre ++ trCallPart).map Prod.snd)) = ["lantern_is_within_slot_range"] := by
        have hncPre : (observe s (trPre.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
          rw [List.filterMap_eq_nil_iff]; intro x hx; have := hobsPre x hx
          cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
        have hncEp : (observe s11 (trEp.map Prod.snd)).filterMap (fun x => callName e x.1 x.2) = [] := by
          rw [List.filterMap_eq_nil_iff]; intro x hx; have := (hobsEp x hx).1
          cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
        have hcPre : calls e (observe s (trPre.map Prod.snd)) = [] := by rw [calls, hncPre]
        have hcEp : calls e (observe s11 (trEp.map Prod.snd)) = [] := by rw [calls, hncEp]
        have hc5f : calls e [(sRet, i5f)] = [] := rfl
        rw [hobs_full, calls_append, calls_append, calls_append, hcPre, hcallsC1, hc5f, hcEp]; rfl
      have hstk_full : ∀ x ∈ observe s ((trPre ++ trCallPart).map Prod.snd), (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
        intro x hx; rw [hobs_full, List.mem_append, List.mem_append, List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact (hobsPre x hx).2.2.1
        · exact hstkC1 x hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rw [hret_rsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
        · exact (hobsEp x hx).2
      have hrax_goal : (f.regs.get .rax).toNat =
          (if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
            IsWithinSlotRange.expectedFlag m
              ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
           else 0) := by
        rw [hf_rax]; simp only [hep1_lt, hmul_lt, and_self, ↓reduceIte]
      have hreads_goal : dataBytes e false (observe s ((trPre ++ trCallPart).map Prod.snd)) =
          (((if 2 ^ 64 ≤ a.epoch + 1 then []
             else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
             else iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
               (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
            (fun q => !(decide (stack e q)) && !(decide (code e q)))) := by
        simp only [hov_add, hov_mul, ↓reduceIte]
        exact hreads_full
      have hcalls_goal : calls e (observe s ((trPre ++ trCallPart).map Prod.snd)) =
          (if 2 ^ 64 ≤ a.epoch + 1 then []
           else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
           else ["lantern_is_within_slot_range"]) := by
        simp only [hov_add, hov_mul, ↓reduceIte]
        exact hcalls_full
      have hlen_goal : (trPre ++ trCallPart).length =
          (if 2 ^ 64 ≤ a.epoch + 1 then 3 + 1 + 8
           else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then 6 + 1 + 8
           else 6 + 5 + iwsrSteps m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
             (slotsPerEpoch a.preset - 1) a.current_time_ms + 1 + 8) := by
        simp only [hov_add, hov_mul, ↓reduceIte, trPre, trB, trPrep2, trCallPart, trTail,
          List.length_append, List.length_cons, List.length_nil, hlenC1, hlenEp]
        omega
      exact ⟨trPre ++ trCallPart, f, run_append hrPre hrCallPart,
        by rw [hfold_nc trPre s hrPre (fun x hx => ⟨(hobsPre x hx).1, (hobsPre x hx).2.1⟩), hclCallPart],
        hmsEp, hrax_goal, fun q hq => by rw [hmemEp, hmem11 q hq], hretEp,
        hreads_goal, hwrites_full, hcalls_goal, hstk_full, hlen_goal⟩

set_option maxHeartbeats 1600000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length ≤ stepBound m a ∧
      (f.regs.get .rax).toNat = expectedFlag m a ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((expectedReads (addr a.store) m a).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) = [] ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = expectedCalls m a ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 104 ∧
      trace.length = expectedSteps m a := by
  rcases hentry with ⟨hstore_align, hstore_fit, hep, hcur, hdur_nz, hclk⟩
  rcases hCalleePreset with ⟨htext, heo, _, c1Base, hdisp1, hdisp2, hc1Name, hfetch, hload, hdisj01, hC1Auth⟩
  have hb104 : e.bound = 104 := by rw [hbound]; cases a.preset <;> rfl
  have hpc0 : e.cpu.rip = e.base := by simpa [heo] using hBaseAdm.pc
  have hrdi0 : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.epoch := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.current_time_ms := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, sysvArgRegs] using hBaseAdm.argValues 2 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hloadAll : bytesLoaded (linkedBytes a.preset (c1Base - (e.base + 52#64)) (c1Base - (e.base + 95#64)))
      e.base e.cpu.mem ∧ bytesLoaded c1Bytes c1Base e.cpu.mem := by
    simpa [hload] using hBaseAdm.loaded
  obtain ⟨hload0, hload1⟩ := hloadAll
  have hnostk0 : ∀ q, code e q → ¬stack e q := fun q hc hs => (hBaseAdm.stackApart q hs).1 hc
  have hnostk1 : ∀ q, (q - c1Base).toNat < c1Bytes.size → ¬stack e q := fun q h1 hs =>
    (hC1Auth q h1).2.2 (hBaseAdm.stackPerm q hs).2
  have hmem_store : ∀ q, Within a.store STORE_FIXED q → e.cpu.mem.read q = m q := fun q _ => hBaseAdm.memory q
  have hdisj_base : ∀ q, (q - e.base).toNat < bytes0.size → ¬((q - c1Base).toNat < c1Bytes.size) :=
    fun q hq => hdisj01 q (by simpa [code, htext, bytes0_size] using hq)
  have hstackUse_of_bound : ∀ {tr : List (Val × Instr)},
      (∀ x ∈ observe e.cpu (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) →
      stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 104 := by
    intro tr h
    unfold stackUse
    have hfold : ∀ (l : List (Cpu × Instr)) (acc : Nat), acc ≤ 104 →
        (∀ x ∈ l, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104) →
        l.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc ≤ 104 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons y ys ih =>
        intro acc hacc hy
        simp only [List.foldl_cons]
        apply ih
        · exact Nat.max_le.mpr ⟨hacc, hy y (by simp)⟩
        · intro z hz; exact hy z (by simp [hz])
    exact hfold _ 0 (by decide) h
  have hexp_eq : expectedFlag m a =
      if a.epoch * slotsPerEpoch a.preset < 2 ^ 64 then
        let f1 := IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
        if f1 ≠ 0 then f1
        else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
          IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
        else 0
      else if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
        IsWithinSlotRange.expectedFlag m
          ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
      else 0 :=
    expectedFlag_eq_shortCircuit hep hcur hdur_nz (by omega)
  let disp1 := c1Base - (e.base + 52#64)
  let disp2 := c1Base - (e.base + 95#64)
  obtain ⟨trPro, s11, hrPro, hs11_l, hrip11, hdf11, hrsp11, hrdi11, hrbx11, hrbp11, hr12_11, hrax11, hm11,
      hsaved_rbx, hsaved_rbp, hsaved_r12, hsaved_r13, hsaved_r14, hsaved_r15, hsaved_ret, hlenPro,
      hobsPro, hreadsPro, hwritesPro⟩ :=
    caller_prologue e a hb104 htext hload0 hnostk0 hBaseAdm.live hpc0 hrdi0 hrsi0 hrdx0
      hBaseAdm.direction hBaseAdm.stackFits
  have hfetch_step : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      (∀ q, ¬stack e q → st.mem.read q = e.cpu.mem.read q) →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt a.preset disp1 disp2 off = some ins → off + ins.len ≤ 114 →
      combinedFetch a.preset disp1 disp2 e.base c1Base st = some ins := by
    intro st off ins hm hr hi hfit
    apply fetchAt_caller_lift
    apply fetchAt_of_loaded (linkedBytes a.preset disp1 disp2) (instrAt a.preset disp1 disp2) e.base st off ins
      (caller_bytesLoaded_of_mem_eq hload0 htext hnostk0 hm) hr hi (by rw [linkedBytes_size]; exact hfit)
  have hf1a := hfetch_step s11 0x1a (i1a a.preset) hm11 hrip11 rfl (by cases a.preset <;> decide)
  have hamt1a : 0 < Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) ∧
      Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) < 64 := by
    cases a.preset <;> decide
  let s12 := X86.step (i1a a.preset) s11; have hs12 := step_shift_shr .rax _ hamt1a s11 hs11_l
  have hrip12 : s12.rip = e.base + 0x1e#64 := by change (X86.step (i1a a.preset) s11).rip = _; rw [hs12.2.2.1, hrip11, BitVec.add_assoc]; rfl
  have hcnt1a : Flags.shiftCount .q (if a.preset = .mainnet then 59#8 else 61#8) = 64 - log2SlotsPerEpoch a.preset := by
    cases a.preset <;> decide
  have hzf12 : s12.flags.zf = decide (a.epoch * slotsPerEpoch a.preset < 2 ^ 64) := by
    change (X86.step (i1a a.preset) s11).flags.zf = _
    rw [hs12.2.2.2.2.1, hcnt1a, hrax11]
    have hsh : (addr a.epoch >>> (64 - log2SlotsPerEpoch a.preset) = 0#64) ↔
        a.epoch * slotsPerEpoch a.preset < 2 ^ 64 := by
      rw [← shift_zero_iff_mul_lt hep]
      unfold addr
      constructor
      · intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep] at h1
        exact h1
      · intro h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep]
        exact h
    exact decide_eq_decide.mpr hsh
  have hf1e := hfetch_step s12 0x1e i1e (hs12.2.1 ▸ hm11) hrip12 rfl (by decide)
  let s13 := X86.step i1e s12
  have hcan1e : s12.flags.zf = false → canonical (s12.rip + 2#64 + 0x19#64) = true := fun _ => by
    rw [hrip12, BitVec.add_assoc, BitVec.add_assoc, show (0x1e#64 + (2#64 + 0x19#64) : Val) = 0x39#64 from rfl]
    exact bytesLoaded_canonical_at hload0 0x39 (by rw [linkedBytes_size]; decide)
  have hs13 := step_jcc_ne 0x19#64 s12 hs12.1 hcan1e
  have hm13 : ∀ q, ¬stack e q → s13.mem.read q = e.cpu.mem.read q := by rw [hs13.2.1, hs12.2.1]; exact hm11
  have hrsp13 : s13.regs.get .rsp = e.cpu.regs.get .rsp - 88#64 := by
    rw [hs13.2.2.2.1, hs12.2.2.2.2.2.2 _ (by decide), hrsp11]
  have hdf13 : s13.flags.df = false := by rw [hs13.2.2.1, hs12.2.2.2.1, hdf11]
  have hrbx13 : s13.regs.get .rbx = addr a.store := by
    rw [hs13.2.2.2.1, hs12.2.2.2.2.2.2 _ (by decide), hrbx11]
  have hrbp13 : s13.regs.get .rbp = addr a.epoch := by
    rw [hs13.2.2.2.1, hs12.2.2.2.2.2.2 _ (by decide), hrbp11]
  have hr12_13 : s13.regs.get .r12 = addr a.current_time_ms := by
    rw [hs13.2.2.2.1, hs12.2.2.2.2.2.2 _ (by decide), hr12_11]
  have hmem13_eq : s13.mem = s11.mem := by rw [hs13.2.1, hs12.2.1]
  let trChk1 := [(s11.rip, i1a a.preset), (s12.rip, i1e)]
  have hrChk1 : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s11 trChk1 s13 :=
    .step hs11_l hf1a (.step hs12.1 hf1e (.nil _))
  have hobsChk1 : ∀ x ∈ observe s11 (trChk1.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
    intro x hx; simp only [observe, trChk1, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb104]; exact hBaseAdm.stackFits.1
    have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hBaseAdm.stackFits.2
    rcases hx with rfl | rfl
    · refine ⟨rfl, rfl, ?_⟩; rw [hrsp11]; exact bv_sub_off_le _ 88 hge hle (by decide)
    · refine ⟨rfl, rfl, ?_⟩; rw [hs12.2.2.2.2.2.2 _ (by decide), hrsp11]; exact bv_sub_off_le _ 88 hge hle (by decide)
  have hfold_nc : ∀ (l : List (Val × Instr)) (u v : Cpu) (trRest : List (Val × Instr)),
      Run (combinedFetch a.preset disp1 disp2 e.base c1Base) u l v →
      (∀ x ∈ observe u (l.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false) →
      closes 0 (l ++ trRest) = closes 0 trRest := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _; rfl
    | cons _ ys ih =>
      intro u v trRest hru hyu
      match hru with
      | .step (i := inst) _ _ hrys =>
        have hy0 := hyu (u, inst) (by simp [observe])
        have hys : ∀ z ∈ observe (X86.step inst u) (ys.map Prod.snd),
            isCall z.2 = false ∧ isReturn z.2 = false := fun z hz => hyu z (by simp [observe]; exact Or.inr hz)
        rw [List.cons_append, closes_prefix_noncall_nonret hy0.1 hy0.2]
        exact ih _ _ trRest hrys hys
  by_cases hov1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset
  · have hzf_f12 : s12.flags.zf = false := by rw [hzf12]; exact decide_eq_false (by omega)
    have hrip13 : s13.rip = e.base + 0x39#64 := by
      change (X86.step i1e s12).rip = _
      rw [hs13.2.2.2.2, hzf_f12]; simp only [↓reduceIte, hrip12, BitVec.add_assoc]; rfl
    obtain ⟨trRest, f, hrRest, hclRest, hmsF, hraxF, hmemF, hretF, hreadsF, hwritesF, hcallsF, hstkF, hlenRest⟩ :=
      check2_and_epilogue e m a hb104 htext hload0 hload1 hdisj_base hnostk0 hnostk1 hBaseAdm.stackApart
        hC1Auth hBaseAdm.stackPerm hBaseAdm.readPerm hc1Name hBaseAdm.aligned hBaseAdm.returnCanonical
        hBaseAdm.stackFits rfl rfl hstore_align hstore_fit hdur_nz hclk hep hcur hmem_store s13 hs13.1 hrip13 hdf13
        hrsp13 hrbx13 hrbp13 hr12_13 hm13
        (by rw [hmem13_eq]; exact hsaved_rbx) (by rw [hmem13_eq]; exact hsaved_rbp)
        (by rw [hmem13_eq]; exact hsaved_r12) (by rw [hmem13_eq]; exact hsaved_r13)
        (by rw [hmem13_eq]; exact hsaved_r14) (by rw [hmem13_eq]; exact hsaved_r15) (by rw [hmem13_eq]; exact hsaved_ret)
    let trPre := trPro ++ trChk1
    have hrPre : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) e.cpu trPre s13 :=
      run_append hrPro hrChk1
    have hobsPre_eq : observe e.cpu (trPre.map Prod.snd) =
        observe e.cpu (trPro.map Prod.snd) ++ observe s11 (trChk1.map Prod.snd) := by
      simp only [trPre, List.map_append, observe_append, run_foldl_eq hrPro]
    have hobsPre_nc : ∀ x ∈ observe e.cpu (trPre.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false := by
      intro x hx; rw [hobsPre_eq, List.mem_append] at hx
      rcases hx with hx | hx
      · have := hobsPro x hx; exact ⟨this.1, this.2.1⟩
      · have := hobsChk1 x hx; exact ⟨this.1, this.2.1⟩
    have hobs_full : observe e.cpu ((trPre ++ trRest).map Prod.snd) =
        observe e.cpu (trPro.map Prod.snd) ++ observe s11 (trChk1.map Prod.snd) ++ observe s13 (trRest.map Prod.snd) := by
      simp only [List.map_append, observe_append, run_foldl_eq hrPre, hobsPre_eq]
    have hreads_chk1 : dataBytes e false (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hwrites_chk1 : dataBytes e true (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hcalls_chk1 : calls e (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hcalls_pro : calls e (observe e.cpu (trPro.map Prod.snd)) = [] := by
      rw [calls, List.filterMap_eq_nil_iff]; intro x hx; have := (hobsPro x hx).1
      cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
    have hreads_all : dataBytes e false (observe e.cpu ((trPre ++ trRest).map Prod.snd)) =
        ((expectedReads (addr a.store) m a).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hobs_full, dataBytes_append, dataBytes_append, hreadsPro, hreads_chk1, hreadsF]
      simp [expectedReads, hov1]
    have hwrites_all : dataBytes e true (observe e.cpu ((trPre ++ trRest).map Prod.snd)) = [] := by
      rw [hobs_full, dataBytes_append, dataBytes_append, hwritesPro, hwrites_chk1, hwritesF]
      rfl
    have hcalls_all : calls e (observe e.cpu ((trPre ++ trRest).map Prod.snd)) = expectedCalls m a := by
      simp only [calls, hobs_full, List.filterMap_append]
      change calls e (observe e.cpu (trPro.map Prod.snd)) ++
          calls e (observe s11 (trChk1.map Prod.snd)) ++
          calls e (observe s13 (trRest.map Prod.snd)) = _
      rw [hcalls_pro, hcalls_chk1, hcallsF]; simp [expectedCalls, hov1]
    have hstk_all : stackUse e (observe e.cpu ((trPre ++ trRest).map Prod.snd)) ≤ 104 := by
      apply hstackUse_of_bound
      intro x hx; rw [hobs_full, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact (hobsPro x hx).2.2
      · exact (hobsChk1 x hx).2.2
      · exact hstkF x hx
    have hlen_all : (trPre ++ trRest).length = expectedSteps m a := by
      simp only [trPre, trChk1, List.length_append, List.length_cons, List.length_nil, hlenPro, hlenRest,
        expectedSteps, hov1, ↓reduceIte]
      by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
      · simp [h1]
      · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2] <;> omega
    refine ⟨f, trPre ++ trRest, hfetch ▸ run_append hrPre hrRest,
      by rw [hfold_nc trPre e.cpu s13 trRest hrPre hobsPre_nc, hclRest],
      by rw [hlen_all]; exact expectedSteps_le m a hclk,
      by rw [hraxF, hexp_eq]; have hnot : ¬(a.epoch * slotsPerEpoch a.preset < 2 ^ 64) := Nat.not_lt_of_le hov1; exact Eq.symm (by split; contradiction; rfl),
      fun q hnw hnst => by rw [hmemF q hnst]; exact hBaseAdm.memory q,
      hretF, hreads_all, hwrites_all, hcalls_all, hstk_all, hlen_all⟩
  · have hmul1_lt : a.epoch * slotsPerEpoch a.preset < 2 ^ 64 := Nat.lt_of_not_le hov1
    have hzf_t12 : s12.flags.zf = true := by rw [hzf12]; exact decide_eq_true hmul1_lt
    have hrip13 : s13.rip = e.base + 0x20#64 := by
      change (X86.step i1e s12).rip = _
      rw [hs13.2.2.2.2, hzf_t12]; simp only [Bool.true_eq_false, ↓reduceIte, hrip12, BitVec.add_assoc]; rfl
    have hf20 := hfetch_step s13 0x20 i20 hm13 hrip13 rfl (by decide)
    let s14 := X86.step i20 s13; have hs14 := step_mov_rr .rsi .rbp 3 s13 hs13.1
    have hrip14 : s14.rip = e.base + 0x23#64 := by change (X86.step i20 s13).rip = _; rw [hs14.2.2.1, hrip13, BitVec.add_assoc]; rfl
    have hf23 := hfetch_step s14 0x23 (i23 a.preset) (hs14.2.1 ▸ hm13) hrip14 rfl (by cases a.preset <;> decide)
    have hamt23 : 0 < Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) ∧
        Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) < 64 := by
      cases a.preset <;> decide
    let s15 := X86.step (i23 a.preset) s14; have hs15 := step_shift_shl .rsi _ hamt23 s14 hs14.1
    have hrip15 : s15.rip = e.base + 0x27#64 := by change (X86.step (i23 a.preset) s14).rip = _; rw [hs15.2.2.1, hrip14, BitVec.add_assoc]; rfl
    have hf27 := hfetch_step s15 0x27 (i27 a.preset) (hs15.2.1 ▸ hs14.2.1 ▸ hm13) hrip15 rfl (by cases a.preset <;> decide)
    let s16 := X86.step (i27 a.preset) s15; have hs16 := step_mov_d_imm .rdx (if a.preset = .mainnet then 31#64 else 7#64) 5 s15 hs15.1
    have hrip16 : s16.rip = e.base + 0x2c#64 := by change (X86.step (i27 a.preset) s15).rip = _; rw [hs16.2.2.1, hrip15, BitVec.add_assoc]; rfl
    have hf2c := hfetch_step s16 0x2c i2c (hs16.2.1 ▸ hs15.2.1 ▸ hs14.2.1 ▸ hm13) hrip16 rfl (by decide)
    let s17 := X86.step i2c s16; have hs17 := step_mov_rr .rcx .r12 3 s16 hs16.1
    have hrip17 : s17.rip = e.base + 0x2f#64 := by change (X86.step i2c s16).rip = _; rw [hs17.2.2.1, hrip16, BitVec.add_assoc]; rfl
    have hm17_eq : s17.mem = s11.mem := by rw [hs17.2.1, hs16.2.1, hs15.2.1, hs14.2.1, hmem13_eq]
    have hmem17 : ∀ q, ¬stack e q → s17.mem.read q = e.cpu.mem.read q := fun q hq => by rw [hm17_eq]; exact hm11 q hq
    have hdf17 : s17.flags.df = false := by rw [hs17.2.2.2.1, hs16.2.2.2.1, hs15.2.2.2.1, hs14.2.2.2.1, hdf13]
    have hrsp17 : s17.regs.get .rsp = e.cpu.regs.get .rsp - 88#64 := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide),
        hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hrsp13]
    have hrdi17 : s17.regs.get .rdi = addr a.store := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide),
        hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide),
        hs13.2.2.2.1, hs12.2.2.2.2.2.2 _ (by decide), hrdi11]
    have hrsi17 : s17.regs.get .rsi = addr (a.epoch * slotsPerEpoch a.preset) := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide)]
      change (X86.step (i23 a.preset) s14).regs.get .rsi = _
      rw [hs15.2.2.2.2.1]
      change (X86.step i20 s13).regs.get .rsi <<< _ = _
      rw [hs14.2.2.2.2.1, hrbp13]
      apply BitVec.eq_of_toNat_eq
      have hcnt23 : Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) = log2SlotsPerEpoch a.preset := by
        cases a.preset <;> decide
      rw [hcnt23, BitVec.toNat_shiftLeft]
      unfold addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul1_lt,
        slotsPerEpoch_eq_pow, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by rw [← slotsPerEpoch_eq_pow]; exact hmul1_lt)
    have hrdx17 : s17.regs.get .rdx = addr (slotsPerEpoch a.preset - 1) := by
      rw [hs17.2.2.2.2.2 _ (by decide)]
      change (X86.step (i27 a.preset) s15).regs.get .rdx = _
      rw [hs16.2.2.2.2.1]; cases a.preset <;> decide
    have hrcx17 : s17.regs.get .rcx = addr a.current_time_ms := by
      change (X86.step i2c s16).regs.get .rcx = _
      rw [hs17.2.2.2.2.1, hs16.2.2.2.2.2 _ (by decide), hs15.2.2.2.2.2 _ (by decide),
        hs14.2.2.2.2.2 _ (by decide), hr12_13]
    have hrbx17 : s17.regs.get .rbx = addr a.store := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide),
        hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hrbx13]
    have hrbp17 : s17.regs.get .rbp = addr a.epoch := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide),
        hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hrbp13]
    have hr12_17 : s17.regs.get .r12 = addr a.current_time_ms := by
      rw [hs17.2.2.2.2.2 _ (by decide), hs16.2.2.2.2.2 _ (by decide),
        hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hr12_13]
    obtain ⟨sc1, trC1, sRet, hfCall, hsc1_eq, hrunC1, hclC1, hret_l, hret_rip, hret_df, hret_rsp,
        hret_rax, hret_cs, hret_mem_out, hret_mem_saved, hret_mem_ret, hlenC1, hcallsC1, hstkC1, hreadsC1, hwritesC1⟩ :=
      call_iwsr e m a (a.epoch * slotsPerEpoch a.preset)
        hb104 htext hload0 hload1 hdisj_base hnostk0 hnostk1 hBaseAdm.stackApart
        hC1Auth hBaseAdm.stackPerm hBaseAdm.readPerm hc1Name
        hBaseAdm.aligned hBaseAdm.stackFits hstore_align hstore_fit hdur_nz hclk hmul1_lt hcur hmem_store
        0x2f 0x34 disp1 rfl (by decide) (by decide) rfl rfl
        s17 hs17.1 hrip17 hdf17 hrsp17 hmem17 hrdi17 hrsi17 hrdx17 hrcx17
    have hf34 := hfetch_step sRet 0x34 i34 hret_mem_out hret_rip rfl (by decide)
    let s18 := X86.step i34 sRet; have hs18 := step_test_rr .rax 3 sRet hret_l
    have hrip18 : s18.rip = e.base + 0x37#64 := by
      change (X86.step i34 sRet).rip = _; rw [hs18.2.2.1, hret_rip, BitVec.add_assoc]; rfl
    have hzf18 : s18.flags.zf =
        decide (IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = 0) := by
      change (X86.step i34 sRet).flags.zf = _
      rw [hs18.2.2.2.2.1, hret_rax]
      have hlt : IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ < 2 ^ 64 := by
        unfold IsWithinSlotRange.expectedFlag; cases IsWithinSlotRange.ref m _ with | ok b => cases b <;> dsimp only <;> decide | error _ => cases IsWithinSlotRange.isWithinSlotRangeNat m _ <;> dsimp only <;> decide
      exact decide_eq_decide.mpr ⟨fun h => by
        have h1 := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1,
        fun h => by rw [h]⟩
    have hf37 := hfetch_step s18 0x37 i37 (hs18.2.1 ▸ hret_mem_out) hrip18 rfl (by decide)
    let s19 := X86.step i37 s18
    have hcan37 : s18.flags.zf = false → canonical (s18.rip + 2#64 + 0x2a#64) = true := fun _ => by
      rw [hrip18, BitVec.add_assoc, BitVec.add_assoc, show (0x37#64 + (2#64 + 0x2a#64) : Val) = 0x63#64 from rfl]
      exact bytesLoaded_canonical_at hload0 0x63 (by rw [linkedBytes_size]; decide)
    have hs19 := step_jcc_ne 0x2a#64 s18 hs18.1 hcan37
    have hm19_eq : s19.mem = sRet.mem := hs19.2.1.trans hs18.2.1
    have hm19 : ∀ q, ¬stack e q → s19.mem.read q = e.cpu.mem.read q := fun q hq => by
      rw [hm19_eq]; exact hret_mem_out q hq
    have hrsp19 : s19.regs.get .rsp = e.cpu.regs.get .rsp - 88#64 := by
      rw [hs19.2.2.2.1, hs18.2.2.2.2.2, hret_rsp]
    have hdf19 : s19.flags.df = false := by rw [hs19.2.2.1, hs18.2.2.2.1, hret_df]
    have hsaved19 : ∀ off : Nat, 8 ≤ off → off ≤ 48 →
        s19.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) =
          s11.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) := by
      intro off ho1 ho2; rw [hm19_eq, hret_mem_saved off ho1 ho2, hm17_eq]
    let trPrep1 := [(s13.rip, i20), (s14.rip, i23 a.preset), (s15.rip, i27 a.preset), (s16.rip, i2c)]
    have hrPrep1 : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s13 trPrep1 s17 :=
      .step hs13.1 hf20 (.step hs14.1 hf23 (.step hs15.1 hf27 (.step hs16.1 hf2c (.nil _))))
    let trPre := trPro ++ trChk1 ++ trPrep1
    have hrPre : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) e.cpu trPre s17 :=
      run_append (run_append hrPro hrChk1) hrPrep1
    have hobsPre_eq : observe e.cpu (trPre.map Prod.snd) =
        observe e.cpu (trPro.map Prod.snd) ++ observe s11 (trChk1.map Prod.snd) ++ observe s13 (trPrep1.map Prod.snd) := by
      have hfold13 : (trPro.map Prod.snd ++ trChk1.map Prod.snd).foldl (fun st i => X86.step i st) e.cpu = s13 := by
        rw [← List.map_append]; exact run_foldl_eq (run_append hrPro hrChk1)
      simp only [trPre, List.map_append, observe_append, run_foldl_eq hrPro, hfold13]
    have hobsPrep1 : ∀ x ∈ observe s13 (trPrep1.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 ∧ accessOf x.2 x.1 = [] := by
      intro x hx; simp only [observe, trPrep1, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb104]; exact hBaseAdm.stackFits.1
      have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hBaseAdm.stackFits.2
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hrsp13]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs14.2.2.2.2.2 _ (by decide), hrsp13]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hrsp13]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_, rfl⟩; rw [hs16.2.2.2.2.2 _ (by decide), hs15.2.2.2.2.2 _ (by decide), hs14.2.2.2.2.2 _ (by decide), hrsp13]; exact bv_sub_off_le _ 88 hge hle (by decide)
    have hobsPre_nc : ∀ x ∈ observe e.cpu (trPre.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
      intro x hx; rw [hobsPre_eq, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hobsPro x hx
      · exact hobsChk1 x hx
      · have := hobsPrep1 x hx; exact ⟨this.1, this.2.1, this.2.2.1⟩
    have hreads_chk1 : dataBytes e false (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hwrites_chk1 : dataBytes e true (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hcalls_chk1 : calls e (observe s11 (trChk1.map Prod.snd)) = [] := rfl
    have hreads_prep1 : dataBytes e false (observe s13 (trPrep1.map Prod.snd)) = [] := rfl
    have hwrites_prep1 : dataBytes e true (observe s13 (trPrep1.map Prod.snd)) = [] := rfl
    have hcalls_prep1 : calls e (observe s13 (trPrep1.map Prod.snd)) = [] := rfl
    have hcalls_pro : calls e (observe e.cpu (trPro.map Prod.snd)) = [] := by
      rw [calls, List.filterMap_eq_nil_iff]; intro x hx; have := (hobsPro x hx).1
      cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
    let trPost1 := [(sRet.rip, i34), (s18.rip, i37)]
    have hrPost1 : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) sRet trPost1 s19 :=
      .step hret_l hf34 (.step hs18.1 hf37 (.nil _))
    have hobsPost1 : ∀ x ∈ observe sRet (trPost1.map Prod.snd), isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
      intro x hx; simp only [observe, trPost1, List.map, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hge : 104 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb104]; exact hBaseAdm.stackFits.1
      have hle : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hBaseAdm.stackFits.2
      rcases hx with rfl | rfl
      · refine ⟨rfl, rfl, ?_⟩; rw [hret_rsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
      · refine ⟨rfl, rfl, ?_⟩; rw [hs18.2.2.2.2.2, hret_rsp]; exact bv_sub_off_le _ 88 hge hle (by decide)
    have hreads_post1 : dataBytes e false (observe sRet (trPost1.map Prod.snd)) = [] := rfl
    have hwrites_post1 : dataBytes e true (observe sRet (trPost1.map Prod.snd)) = [] := rfl
    have hcalls_post1 : calls e (observe sRet (trPost1.map Prod.snd)) = [] := rfl
    by_cases hr1 : IsWithinSlotRange.expectedFlag m
        ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0
    · have hzf_f18 : s18.flags.zf = false := by rw [hzf18]; exact decide_eq_false hr1
      have hrip19 : s19.rip = e.base + 0x63#64 := by
        change (X86.step i37 s18).rip = _
        rw [hs19.2.2.2.2, hzf_f18]; simp only [↓reduceIte, hrip18, BitVec.add_assoc]; rfl
      obtain ⟨trEp, f, hrEp, hclEp, hlenEp, _, hmemEp, hraxEp, hretEp, hobsEp, hreadsEp, hwritesEp⟩ :=
        caller_epilogue e s19 hb104 htext hload0 hnostk0 hBaseAdm.returnCanonical hBaseAdm.stackFits
          hs19.1 hrip19 hdf19 hrsp19 hm19
          (by rw [hsaved19 8 (by decide) (by decide)]; exact hsaved_rbx)
          (by rw [hsaved19 16 (by decide) (by decide)]; exact hsaved_rbp)
          (by rw [hsaved19 24 (by decide) (by decide)]; exact hsaved_r12)
          (by rw [hsaved19 32 (by decide) (by decide)]; exact hsaved_r13)
          (by rw [hsaved19 40 (by decide) (by decide)]; exact hsaved_r14)
          (by rw [hsaved19 48 (by decide) (by decide)]; exact hsaved_r15)
          (by rw [hm19_eq, hret_mem_ret, hm17_eq]; exact hsaved_ret)
      let trTail := trPost1 ++ trEp
      have hrTail : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) sRet trTail f := run_append hrPost1 hrEp
      have hclTail : closes 0 trTail = true := by
        rw [hfold_nc trPost1 sRet s19 trEp hrPost1 (fun x hx => ⟨(hobsPost1 x hx).1, (hobsPost1 x hx).2.1⟩), hclEp]
      let trCall := (s17.rip, i2f disp1) :: (trC1 ++ trTail)
      have hrCall : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s17 trCall f :=
        .step hs17.1 hfCall (hsc1_eq ▸ run_append hrunC1 hrTail)
      have hclCall : closes 0 trCall = true := closes_call_append rfl rfl hclC1 hclTail
      have hobs_full : observe e.cpu ((trPre ++ trCall).map Prod.snd) =
          observe e.cpu (trPro.map Prod.snd) ++ observe s11 (trChk1.map Prod.snd) ++
          observe s13 (trPrep1.map Prod.snd) ++ observe s17 (i2f disp1 :: trC1.map Prod.snd) ++
          observe sRet (trPost1.map Prod.snd) ++ observe s19 (trEp.map Prod.snd) := by
        have h1 : observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trEp.map Prod.snd)) =
            observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd) ++
            observe sRet (trPost1.map Prod.snd) ++ observe s19 (trEp.map Prod.snd) := by
          rw [← hsc1_eq, observe_append, run_foldl_eq hrunC1, observe_append, run_foldl_eq hrPost1, List.append_assoc]
        simp only [trCall, trTail, List.map_append, List.map_cons, observe_append, run_foldl_eq hrPre, hobsPre_eq]
        rw [show observe s17 (i2f disp1 :: (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trEp.map Prod.snd))) =
            (s17, i2f disp1) :: observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trEp.map Prod.snd)) from rfl,
          h1]
        simp only [observe, List.cons_append, List.append_assoc]
      have hf_rax : (f.regs.get .rax).toNat = expectedFlag m a := by
        rw [hraxEp]; change (s19.regs.get .rax).toNat = _
        rw [hs19.2.2.2.1, hs18.2.2.2.2.2, hret_rax, BitVec.toNat_ofNat]
        have hlt : IsWithinSlotRange.expectedFlag m
            ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ < 2 ^ 64 :=
          iwsr_expectedFlag_lt m _
        simp only [Nat.mod_eq_of_lt hlt, hexp_eq, hmul1_lt, hr1, ne_eq, not_false_eq_true, ↓reduceIte]
      have hcalls_ep : calls e (observe s19 (trEp.map Prod.snd)) = [] := by
        rw [calls, List.filterMap_eq_nil_iff]; intro x hx; have := (hobsEp x hx).1
        cases hop : x.2.op <;> simp [callName, isCall, hop] at this ⊢
      have hreads_all : dataBytes e false (observe e.cpu ((trPre ++ trCall).map Prod.snd)) =
          ((expectedReads (addr a.store) m a).flatMap DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hreadsPro, hreads_chk1, hreads_prep1, hreadsC1, hreads_post1, hreadsEp]
        simp [expectedReads, hov1, hr1]
      have hwrites_all : dataBytes e true (observe e.cpu ((trPre ++ trCall).map Prod.snd)) = [] := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hwritesPro, hwrites_chk1, hwrites_prep1, hwritesC1, hwrites_post1, hwritesEp]; rfl
      have hcalls_all : calls e (observe e.cpu ((trPre ++ trCall).map Prod.snd)) = expectedCalls m a := by
        rw [hobs_full, calls_append, calls_append, calls_append, calls_append, calls_append,
          hcalls_pro, hcalls_chk1, hcalls_prep1, hcallsC1, hcalls_post1, hcalls_ep]
        simp [expectedCalls, hov1, hr1]
      have hstk_all : stackUse e (observe e.cpu ((trPre ++ trCall).map Prod.snd)) ≤ 104 := by
        apply hstackUse_of_bound
        intro x hx; rw [hobs_full, List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · exact (hobsPro x hx).2.2
        · exact (hobsChk1 x hx).2.2
        · exact (hobsPrep1 x hx).2.2.1
        · exact hstkC1 x hx
        · exact (hobsPost1 x hx).2.2
        · exact (hobsEp x hx).2
      have hlen_all : (trPre ++ trCall).length = expectedSteps m a := by
        simp only [trPre, trChk1, trPrep1, trCall, trTail, trPost1,
          List.length_append, List.length_cons, List.length_nil, hlenPro, hlenC1, hlenEp,
          expectedSteps, hov1, hr1, ne_eq, not_false_eq_true, ↓reduceIte]
        omega
      refine ⟨f, trPre ++ trCall, hfetch ▸ run_append hrPre hrCall,
        by rw [hfold_nc trPre e.cpu s17 trCall hrPre (fun x hx => ⟨(hobsPre_nc x hx).1, (hobsPre_nc x hx).2.1⟩), hclCall],
        by rw [hlen_all]; exact expectedSteps_le m a hclk,
        hf_rax,
        fun q hnw hnst => by rw [hmemEp, hm19 q hnst]; exact hBaseAdm.memory q,
        hretEp, hreads_all, hwrites_all, hcalls_all, hstk_all, hlen_all⟩
    · have hr1_eq : IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = 0 :=
        Classical.byContradiction hr1
      have hzf_t18 : s18.flags.zf = true := by rw [hzf18, hr1_eq]; rfl
      have hrip19 : s19.rip = e.base + 0x39#64 := by
        change (X86.step i37 s18).rip = _
        rw [hs19.2.2.2.2, hzf_t18]; simp only [Bool.true_eq_false, ↓reduceIte, hrip18, BitVec.add_assoc]; rfl
      have hrbx19 : s19.regs.get .rbx = addr a.store := by
        rw [hs19.2.2.2.1, hs18.2.2.2.2.2, hret_cs .rbx (by simp [sysvCalleeSaved]), hrbx17]
      have hrbp19 : s19.regs.get .rbp = addr a.epoch := by
        rw [hs19.2.2.2.1, hs18.2.2.2.2.2, hret_cs .rbp (by simp [sysvCalleeSaved]), hrbp17]
      have hr12_19 : s19.regs.get .r12 = addr a.current_time_ms := by
        rw [hs19.2.2.2.1, hs18.2.2.2.2.2, hret_cs .r12 (by simp [sysvCalleeSaved]), hr12_17]
      obtain ⟨trRest, f, hrRest, hclRest, _, hraxF, hmemF, hretF, hreadsF, hwritesF, hcallsF, hstkF, hlenRest⟩ :=
        check2_and_epilogue e m a hb104 htext hload0 hload1 hdisj_base hnostk0 hnostk1 hBaseAdm.stackApart
          hC1Auth hBaseAdm.stackPerm hBaseAdm.readPerm hc1Name hBaseAdm.aligned hBaseAdm.returnCanonical
          hBaseAdm.stackFits rfl rfl hstore_align hstore_fit hdur_nz hclk hep hcur hmem_store s19 hs19.1 hrip19 hdf19
          hrsp19 hrbx19 hrbp19 hr12_19 hm19
          (by rw [hsaved19 8 (by decide) (by decide)]; exact hsaved_rbx)
          (by rw [hsaved19 16 (by decide) (by decide)]; exact hsaved_rbp)
          (by rw [hsaved19 24 (by decide) (by decide)]; exact hsaved_r12)
          (by rw [hsaved19 32 (by decide) (by decide)]; exact hsaved_r13)
          (by rw [hsaved19 40 (by decide) (by decide)]; exact hsaved_r14)
          (by rw [hsaved19 48 (by decide) (by decide)]; exact hsaved_r15)
          (by rw [hm19_eq, hret_mem_ret, hm17_eq]; exact hsaved_ret)
      let trTail := trPost1 ++ trRest
      have hrTail : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) sRet trTail f := run_append hrPost1 hrRest
      have hclTail : closes 0 trTail = true := by
        rw [hfold_nc trPost1 sRet s19 trRest hrPost1 (fun x hx => ⟨(hobsPost1 x hx).1, (hobsPost1 x hx).2.1⟩), hclRest]
      let trCall := (s17.rip, i2f disp1) :: (trC1 ++ trTail)
      have hrCall : Run (combinedFetch a.preset disp1 disp2 e.base c1Base) s17 trCall f :=
        .step hs17.1 hfCall (hsc1_eq ▸ run_append hrunC1 hrTail)
      have hclCall : closes 0 trCall = true := closes_call_append rfl rfl hclC1 hclTail
      have hobs_full : observe e.cpu ((trPre ++ trCall).map Prod.snd) =
          observe e.cpu (trPro.map Prod.snd) ++ observe s11 (trChk1.map Prod.snd) ++
          observe s13 (trPrep1.map Prod.snd) ++ observe s17 (i2f disp1 :: trC1.map Prod.snd) ++
          observe sRet (trPost1.map Prod.snd) ++ observe s19 (trRest.map Prod.snd) := by
        have h1 : observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trRest.map Prod.snd)) =
            observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd) ++
            observe sRet (trPost1.map Prod.snd) ++ observe s19 (trRest.map Prod.snd) := by
          rw [← hsc1_eq, observe_append, run_foldl_eq hrunC1, observe_append, run_foldl_eq hrPost1, List.append_assoc]
        simp only [trCall, trTail, List.map_append, List.map_cons, observe_append, run_foldl_eq hrPre, hobsPre_eq]
        rw [show observe s17 (i2f disp1 :: (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trRest.map Prod.snd))) =
            (s17, i2f disp1) :: observe (X86.step (i2f disp1) s17) (trC1.map Prod.snd ++ (trPost1.map Prod.snd ++ trRest.map Prod.snd)) from rfl,
          h1]
        simp only [observe, List.cons_append, List.append_assoc]
      have hreads_all : dataBytes e false (observe e.cpu ((trPre ++ trCall).map Prod.snd)) =
          ((expectedReads (addr a.store) m a).flatMap DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hreadsPro, hreads_chk1, hreads_prep1, hreadsC1, hreads_post1, hreadsF]
        simp only [expectedReads, hov1, hr1_eq, ↓reduceIte, ne_eq, not_true_eq_false]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2, List.flatMap_append, List.filter_append]
      have hwrites_all : dataBytes e true (observe e.cpu ((trPre ++ trCall).map Prod.snd)) = [] := by
        rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hwritesPro, hwrites_chk1, hwrites_prep1, hwritesC1, hwrites_post1, hwritesF]; rfl
      have hcalls_all : calls e (observe e.cpu ((trPre ++ trCall).map Prod.snd)) = expectedCalls m a := by
        rw [hobs_full, calls_append, calls_append, calls_append, calls_append, calls_append,
          hcalls_pro, hcalls_chk1, hcalls_prep1, hcallsC1, hcalls_post1, hcallsF]
        simp only [expectedCalls, hov1, hr1_eq, ↓reduceIte, ne_eq, not_true_eq_false]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2]
      have hstk_all : stackUse e (observe e.cpu ((trPre ++ trCall).map Prod.snd)) ≤ 104 := by
        apply hstackUse_of_bound
        intro x hx; rw [hobs_full, List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · exact (hobsPro x hx).2.2
        · exact (hobsChk1 x hx).2.2
        · exact (hobsPrep1 x hx).2.2.1
        · exact hstkC1 x hx
        · exact (hobsPost1 x hx).2.2
        · exact hstkF x hx
      have hlen_all : (trPre ++ trCall).length = expectedSteps m a := by
        simp only [trPre, trChk1, trPrep1, trCall, trTail, trPost1,
          List.length_append, List.length_cons, List.length_nil, hlenPro, hlenC1, hlenRest,
          expectedSteps, hov1, hr1_eq, ↓reduceIte, ne_eq, not_true_eq_false]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]; omega
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2] <;> omega
      refine ⟨f, trPre ++ trCall, hfetch ▸ run_append hrPre hrCall,
        by rw [hfold_nc trPre e.cpu s17 trCall hrPre (fun x hx => ⟨(hobsPre_nc x hx).1, (hobsPre_nc x hx).2.1⟩), hclCall],
        by rw [hlen_all]; exact expectedSteps_le m a hclk,
        by rw [hraxF, hexp_eq]; simp only [hmul1_lt, hr1_eq, ↓reduceIte, ne_eq, not_true_eq_false],
        fun q hnw hnst => by rw [hmemF q hnst]; exact hBaseAdm.memory q,
        hretF, hreads_all, hwrites_all, hcalls_all, hstk_all, hlen_all⟩

/-! ### Exported Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry ⟨⟨_, hBaseAdm, hbound⟩, hCalleePreset⟩
  obtain ⟨f, trace, hrun, hcl, hlen, hRax, hUnch, hRet, hReads, hWrites, hCalls, hStack, _⟩ :=
    eval_fn e m a hBaseAdm hbound hCalleePreset hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  refine ⟨⟨hRax, ?_, ?_, fun p hnw _ hnst => hUnch p hnw hnst, fun _ _ hp => False.elim hp,
    fun _ => rfl, ?_, ?_, hlen, rfl⟩, hRet⟩
  · intro p hp
    change p ∈ dataBytes e true (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hWrites] at hp; cases hp
  · intro p hp
    left
    change p ∈ dataBytes e false (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hReads, List.mem_filter] at hp
    obtain ⟨da, hda, hq⟩ := List.mem_flatMap.mp hp.1
    exact expectedReads_within m a hentry.2.1 da hda p hq
  · intro c hc
    change c ∈ calls e (observe e.cpu (trace.map Prod.snd)) at hc
    rw [hCalls] at hc
    exact expectedCalls_subset m a c hc
  · change stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ spec.stackBound .x86_64 m a
    rw [← hbound]
    have hb104 : e.bound = 104 := by rw [hbound]; cases a.preset <;> rfl
    rw [hb104]; exact hStack

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ent1 ent2 adm1 adm2 hpub hnonsec hexec1 hexec2
  change Env at e1 e2
  rcases adm1 with ⟨⟨_, hadm1, hbound1⟩, hCP1⟩
  rcases adm2 with ⟨⟨_, hadm2, hbound2⟩, hCP2⟩
  obtain ⟨f1', trace1, hrun1, hcl1, _, _, _, _, hreads1, hwrites1, hcalls1, _, hlen1⟩ :=
    eval_fn e1 m1 a hadm1 hbound1 hCP1 ent1
  obtain ⟨f2', trace2, hrun2, hcl2, _, _, _, _, hreads2, hwrites2, hcalls2, _, hlen2⟩ :=
    eval_fn e2 m2 a hadm2 hbound2 hCP2 ent2
  rcases hexec1 with ⟨tr1, htr1, htrc1, rfl⟩
  rcases hexec2 with ⟨tr2, htr2, htrc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htr1 htrc1 hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique htr2 htrc2 hrun2 hcl2
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, hargs⟩
  have hsame_rdi : e1.cpu.regs.get .rdi = e2.cpu.regs.get .rdi :=
    hargs .rdi (by simp [sysvArgRegs])
  have hm_eq : ∀ q, Within a.store STORE_FIXED q → m1 q = m2 q := fun q hq =>
    hnonsec q hq (by simp [spec, IsCurrentOrPreviousEpoch.spec])
  have hdur_eq : slotDurationMs m1 a.store = slotDurationMs m2 a.store := by
    unfold slotDurationMs
    exact u64At_of_sameMem m1 m2 (a.store + STORE_SLOT_DURATION_MS)
      (by have := ent1.2.1; simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at this ⊢; omega)
      (fun j hj => hm_eq _ (by
        have := ent1.2.1; simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at this ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hgen_eq : genesisTimeMs m1 a.store = genesisTimeMs m2 a.store := by
    unfold genesisTimeMs
    exact u64At_of_sameMem m1 m2 (a.store + STORE_GENESIS_TIME_MS)
      (by have := ent1.2.1; simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at this ⊢; omega)
      (fun j hj => hm_eq _ (by
        have := ent1.2.1; simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_GENESIS_TIME_MS] at this ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hdisp_eq : disparity m1 a.store = disparity m2 a.store := by
    unfold disparity
    exact u64At_of_sameMem m1 m2 (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
      (by have := ent1.2.1; simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at this ⊢; omega)
      (fun j hj => hm_eq _ (by
        have := ent1.2.1; simp only [Within, addr, Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] at this ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hflag_eq : ∀ sVal,
      IsWithinSlotRange.expectedFlag m1 ⟨a.store, sVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ =
      IsWithinSlotRange.expectedFlag m2 ⟨a.store, sVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ := by
    intro sVal
    have hdur' : u64At m1 (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) =
        u64At m2 (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) := hdur_eq
    have hgen' : u64At m1 (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) =
        u64At m2 (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) := hgen_eq
    have hdisp' : u64At m1 (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) =
        u64At m2 (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := hdisp_eq
    unfold IsWithinSlotRange.expectedFlag IsWithinSlotRange.ref IsWithinSlotRange.configAt
      IsWithinSlotRange.storeAt IsWithinSlotRange.isWithinSlotRangeNat
      IsWithinSlotRange.slotDurationMs IsWithinSlotRange.genesisTimeMs IsWithinSlotRange.disparity
    dsimp only
    rw [hdur', hgen', hdisp']
  have hreads_list_eq : expectedReads (addr a.store) m1 a = expectedReads (addr a.store) m2 a := by
    unfold expectedReads iwsrReads iwsrSlotTimeReads
    simp only [hdur_eq, hgen_eq, hdisp_eq, hflag_eq]
  have hcalls_list_eq : expectedCalls m1 a = expectedCalls m2 a := by
    unfold expectedCalls; simp only [hflag_eq]
  have hsteps_eq : expectedSteps m1 a = expectedSteps m2 a := by
    unfold expectedSteps iwsrSteps iwsrSlotTimeSteps iwsrWithDisp2Steps satSlotTime
    simp only [hdur_eq, hgen_eq, hdisp_eq, hflag_eq]
  have hfilt_eq : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e1 p) = decide (code e2 p) := by
      rw [decide_eq_decide]; simp [code, hbase, hts]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hreads_list_eq]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2]
  · simp only [project, hcalls1, hcalls2, hcalls_list_eq]
  · simp only [project, hlen1, hlen2, hsteps_eq]

/-! ### Non-vacuity Witness -/

private def wBase : Val := 0x1000#64
private def wC1Base : Val := 0x2000#64
private def wDisp1 : Val := wC1Base - (wBase + 52#64)
private def wDisp2 : Val := wC1Base - (wBase + 95#64)
private def wArgs : Args := ⟨.minimal, 0x10000, 0, 1000⟩
private def wRsp : Val := 0x800008#64

private def wCode0 : Mem := mkCodeMem wBase (linkedBytes .minimal wDisp1 wDisp2)
private def wCode1 : Mem := mkCodeMem wC1Base c1Bytes
private def wCode01 : Mem := { bytes := wCode0.bytes ++ wCode1.bytes }
private def wMem : Mem := wCode01.write (addr (wArgs.store + STORE_SLOT_DURATION_MS)) 1#8

private def wCpu : Cpu :=
  { regs := ((({} : Regs).set .rsp wRsp).set .rdi (addr wArgs.store))
              |>.set .rsi (addr wArgs.epoch) |>.set .rdx (addr wArgs.current_time_ms)
    flags := {}
    rip := wBase
    mem := wMem
    ms := none }

private def wEnv : Env :=
  { base := wBase
    textSize := bytes0.size
    entryOffset := 0
    fetch := combinedFetch .minimal wDisp1 wDisp2 wBase wC1Base
    loaded := fun mem => bytesLoaded (linkedBytes .minimal wDisp1 wDisp2) wBase mem ∧
                         bytesLoaded c1Bytes wC1Base mem
    valid := True
    calleeName := fun p => if p = wC1Base then "lantern_is_within_slot_range" else "?"
    authority :=
      { readable := fun _ => True
        writable := fun q => (q - (wRsp + 8#64 - 104#64)).toNat < 104
        executable := fun q => (q - wBase).toNat < bytes0.size ∨ (q - wC1Base).toNat < c1Bytes.size }
    cpu := wCpu
    bound := 104 }

private theorem wCode0_none_at (p : Val) (hp : ¬((p - wBase).toNat < 114)) :
    wCode0.bytes.find? (fun q => q.1 == p) = none := by
  rw [List.find?_eq_none]
  intro q hq heq
  simp only [wCode0, mkCodeMem, List.mem_map] at hq
  obtain ⟨i, _, rfl⟩ := hq
  have hq' : wBase + BitVec.ofNat 64 i.val = p := beq_iff_eq.mp heq
  have hi_lt : i.val < 114 := by simpa [linkedBytes_size] using i.isLt
  apply hp; rw [← hq', BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi_lt

private theorem wCode01_none_at (p : Val) (hp0 : ¬((p - wBase).toNat < 114))
    (hp1 : ¬((p - wC1Base).toNat < 127)) :
    wCode01.read p = 0#8 := by
  have h0 := wCode0_none_at p hp0
  have h1 : wCode1.bytes.find? (fun q => q.1 == p) = none := by
    rw [List.find?_eq_none]
    intro q hq heq
    simp only [wCode1, mkCodeMem, List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    have hq' : wC1Base + BitVec.ofNat 64 i.val = p := beq_iff_eq.mp heq
    have hi_lt : i.val < 127 := by simpa [c1Bytes_size] using i.isLt
    apply hp1; rw [← hq', BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hi_lt
  unfold wCode01 Mem.read
  rw [List.find?_append, h0]; simp [h1]

private theorem wLoaded :
    bytesLoaded (linkedBytes .minimal wDisp1 wDisp2) wBase wMem ∧
    bytesLoaded c1Bytes wC1Base wMem := by
  have hload0 := mkCodeMem_bytesLoaded wBase (linkedBytes .minimal wDisp1 wDisp2)
    (by decide) (by rw [linkedBytes_size]; decide)
  have hload1 := mkCodeMem_bytesLoaded wC1Base c1Bytes
    (by decide) (by rw [c1Bytes_size]; decide)
  refine ⟨⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩, ⟨hload1.1, fun k => ⟨(hload1.2 k).1, ?_⟩⟩⟩
  · have hk : k.val < 114 := Nat.lt_of_lt_of_eq k.isLt (linkedBytes_size .minimal wDisp1 wDisp2)
    have hne : wBase + BitVec.ofNat 64 k.val ≠ addr (wArgs.store + STORE_SLOT_DURATION_MS) := by
      simp only [wBase, wArgs, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS, addr]
      bv_omega
    change (wCode01.write (addr (wArgs.store + STORE_SLOT_DURATION_MS)) 1#8).read (wBase + BitVec.ofNat 64 k.val) = _
    rw [Mem.read_write_ne _ _ _ _ hne]
    have h0 := (hload0.2 k).2
    unfold wCode0 Mem.read at h0
    unfold wCode01 Mem.read
    rw [List.find?_append]
    cases hfind : wCode0.bytes.find? (fun q => q.1 == wBase + BitVec.ofNat 64 k.val) with
    | some v =>
      have hfind' : (mkCodeMem wBase (linkedBytes .minimal wDisp1 wDisp2)).bytes.find?
          (fun q => q.1 == wBase + BitVec.ofNat 64 k.val) = some v := hfind
      simp [hfind'] at h0
      simp [h0]
    | none =>
      exfalso
      rw [List.find?_eq_none] at hfind
      exact hfind (wBase + BitVec.ofNat 64 k.val, BitVec.ofNat 8 (linkedBytes .minimal wDisp1 wDisp2)[k.val].toNat)
        (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩) (by simp)
  · have hk : k.val < 127 := Nat.lt_of_lt_of_eq k.isLt c1Bytes_size
    have hne : wC1Base + BitVec.ofNat 64 k.val ≠ addr (wArgs.store + STORE_SLOT_DURATION_MS) := by
      simp only [wC1Base, wArgs, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS, addr]
      bv_omega
    change (wCode01.write (addr (wArgs.store + STORE_SLOT_DURATION_MS)) 1#8).read (wC1Base + BitVec.ofNat 64 k.val) = _
    rw [Mem.read_write_ne _ _ _ _ hne]
    have hno0 : ¬((wC1Base + BitVec.ofNat 64 k.val - wBase).toNat < 114) := by
      unfold wBase wC1Base; bv_omega
    have h1 := (hload1.2 k).2
    unfold Mem.read at h1
    unfold wCode01 Mem.read
    rw [List.find?_append, wCode0_none_at _ hno0]
    exact h1

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, by decide, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro q hq
    change (q - wBase).toNat < bytes0.size at hq
    rw [bytes0_size] at hq
    rw [c1Bytes_size]; unfold wBase wC1Base at *; bv_omega
  · intro q hq
    rw [c1Bytes_size] at hq
    refine ⟨trivial, Or.inr (by simpa [c1Bytes_size] using hq), ?_⟩
    change ¬stack wEnv q
    change ¬((q - (wRsp + 8#64 - 104#64)).toNat < 104)
    unfold wC1Base wRsp at *; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hdur_nz : 0 < slotDurationMs wMem.read wArgs.store := by
    unfold slotDurationMs u64At
    have h0 : (byteAt wMem.read (wArgs.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      unfold byteAt wMem
      simp only [Mem.read, Mem.write, List.find?_cons, beq_self_eq_true]; decide
    unfold readLE; omega
  have hdisp_zero : disparity wMem.read wArgs.store = 0 := by
    unfold disparity u64At
    have hbyte : ∀ k < 8, (byteAt wMem.read (wArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0 := by
      intro k hk
      unfold byteAt
      have hne : addr (wArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (wArgs.store + STORE_SLOT_DURATION_MS) := by
        simp only [wArgs, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS, addr]
        bv_omega
      have ha1 : ¬((addr (wArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) - wBase).toNat < 114) := by
        simp only [wArgs, wBase, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, addr]
        bv_omega
      have ha2 : ¬((addr (wArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) - wC1Base).toNat < 127) := by
        simp only [wArgs, wC1Base, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, addr]
        bv_omega
      rw [show wMem = wCode01.write (addr (wArgs.store + STORE_SLOT_DURATION_MS)) 1#8 from rfl,
        Mem.read_write_ne _ _ _ _ hne, wCode01_none_at _ ha1 ha2]; rfl
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE wMem.read (wArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE; rw [hbyte k (by omega)]
        have ht := ih (k + 1) (by omega); rw [← Nat.add_assoc] at ht; rw [ht]
    exact hstep 8 0 (by omega)
  have hclk_lt : wArgs.current_time_ms + disparity wMem.read wArgs.store < 2 ^ 64 - 1 := by
    rw [hdisp_zero]; decide
  refine ⟨wEnv, wMem.read, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · refine ⟨by decide, ?_, by decide, by decide, hdur_nz, hclk_lt⟩
    simp only [Fits, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE, wArgs]; decide
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by simp [argsList, IsCurrentOrPreviousEpoch.argsList]
        argFit := fun x hx => by
          simp only [argsList, IsCurrentOrPreviousEpoch.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | _ + 3 => simp [argsList, IsCurrentOrPreviousEpoch.argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := fun q hq => by
          change (q - (wRsp + 8#64 - 104#64)).toNat < 104 at hq
          refine ⟨?_, ?_, False.elim⟩
          · change ¬(q - wBase).toNat < bytes0.size; rw [bytes0_size]; unfold wBase wRsp at *; bv_omega
          · change ¬Within wArgs.store STORE_FIXED q
            simp only [Within, wArgs, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE]
            unfold wRsp at hq; bv_omega
        dataApart := fun _ h => False.elim h
        codePerm := fun q hq => ⟨trivial, Or.inl hq⟩
        stackPerm := fun q hq => ⟨trivial, hq⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ h => False.elim h }

end Lantern.X86_64.lantern_is_current_or_previous_epoch
