import LanternReference.IsActiveValidator
import LanternReference.GetActiveValidatorIndices
import LanternModels.X86_64.lantern_is_active_validatorImage
import LanternModels.X86_64.lantern_get_active_validator_indicesImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_is_active_validator.Equal
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_active_validator_indices` (`fork` object, 178 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes
`linux`/`windows`/`macos`), composing `Lantern.X86_64.lantern_is_active_validator.equal`
across the `callq` at `+0x5c`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_active_validator_indices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_active_validator_indices
open Lantern.Reference
open Lantern.Reference.GetActiveValidatorIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetActiveValidatorIndices.spec
abbrev argsList := Lantern.Reference.GetActiveValidatorIndices.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  36 + 22 * validatorsCount m a

private abbrev cBytes : ByteArray := Lantern.X86_64.lantern_is_active_validator.bytes
private abbrev cDecodeAt := Lantern.X86_64.lantern_is_active_validator.decodeAt
private abbrev cFetchFn := Lantern.X86_64.lantern_is_active_validator.fetchFn

private theorem cBytes_size : cBytes.size = 24 := by decide

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 178 := by
  cases p <;> rfl

def linkedBytes (p : Preset) (disp : Val) : ByteArray :=
  let b0 := UInt8.ofNat disp.toNat
  let b1 := UInt8.ofNat (disp.toNat >>> 8)
  let b2 := UInt8.ofNat (disp.toNat >>> 16)
  let b3 := UInt8.ofNat (disp.toNat >>> 24)
  match p with
  | .mainnet => ByteArray.mk #[
      0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x38, 0x48, 0x89,
      0xfb, 0x48, 0x89, 0xf5, 0x49, 0x89, 0xd4, 0x48, 0x8b, 0x83, 0x30, 0x01, 0x08, 0x00, 0x4c, 0x8b,
      0xab, 0x28, 0x01, 0x08, 0x00, 0x49, 0x01, 0xdd, 0x48, 0x89, 0x04, 0x24, 0x48, 0x8d, 0x0c, 0xc5,
      0x18, 0x00, 0x00, 0x00, 0x49, 0x39, 0x0c, 0x24, 0x72, 0x64, 0x49, 0xc7, 0x44, 0x24, 0x08, 0x18,
      0x00, 0x00, 0x00, 0x4d, 0x8d, 0x7c, 0x24, 0x18, 0x45, 0x31, 0xf6, 0x4c, 0x3b, 0x34, 0x24, 0x73,
      0x2b, 0x4c, 0x89, 0xef, 0x48, 0x89, 0xee, 0x48, 0x8d, 0x54, 0x24, 0x20, 0xe8, b0, b1, b2,
      b3, 0x48, 0x83, 0x7c, 0x24, 0x20, 0x00, 0x74, 0x07, 0x4d, 0x89, 0x37, 0x49, 0x83, 0xc7, 0x08,
      0x49, 0x81, 0xc5, 0x80, 0x00, 0x00, 0x00, 0x49, 0xff, 0xc6, 0xeb, 0xcf, 0x49, 0x8d, 0x44, 0x24,
      0x18, 0x49, 0x29, 0xc7, 0x49, 0xc1, 0xef, 0x03, 0x4d, 0x89, 0x7c, 0x24, 0x10, 0x31, 0xc0, 0x48,
      0x83, 0xc4, 0x38, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0xb8, 0x01,
      0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x38, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d,
      0x5b, 0xc3
    ]
  | .minimal => ByteArray.mk #[
      0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x38, 0x48, 0x89,
      0xfb, 0x48, 0x89, 0xf5, 0x49, 0x89, 0xd4, 0x48, 0x8b, 0x83, 0x30, 0x11, 0x00, 0x00, 0x4c, 0x8b,
      0xab, 0x28, 0x11, 0x00, 0x00, 0x49, 0x01, 0xdd, 0x48, 0x89, 0x04, 0x24, 0x48, 0x8d, 0x0c, 0xc5,
      0x18, 0x00, 0x00, 0x00, 0x49, 0x39, 0x0c, 0x24, 0x72, 0x64, 0x49, 0xc7, 0x44, 0x24, 0x08, 0x18,
      0x00, 0x00, 0x00, 0x4d, 0x8d, 0x7c, 0x24, 0x18, 0x45, 0x31, 0xf6, 0x4c, 0x3b, 0x34, 0x24, 0x73,
      0x2b, 0x4c, 0x89, 0xef, 0x48, 0x89, 0xee, 0x48, 0x8d, 0x54, 0x24, 0x20, 0xe8, b0, b1, b2,
      b3, 0x48, 0x83, 0x7c, 0x24, 0x20, 0x00, 0x74, 0x07, 0x4d, 0x89, 0x37, 0x49, 0x83, 0xc7, 0x08,
      0x49, 0x81, 0xc5, 0x80, 0x00, 0x00, 0x00, 0x49, 0xff, 0xc6, 0xeb, 0xcf, 0x49, 0x8d, 0x44, 0x24,
      0x18, 0x49, 0x29, 0xc7, 0x49, 0xc1, 0xef, 0x03, 0x4d, 0x89, 0x7c, 0x24, 0x10, 0x31, 0xc0, 0x48,
      0x83, 0xc4, 0x38, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3, 0xb8, 0x01,
      0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x38, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d,
      0x5b, 0xc3
    ]

private theorem linkedBytes_size (p : Preset) (disp : Val) : (linkedBytes p disp).size = 178 := by
  cases p <;> rfl

private theorem linkedBytes_zero :
    linkedBytes .mainnet 0#64 = bytes0 ∧ linkedBytes .minimal 0#64 = bytes1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private abbrev i00 : Instr := ⟨.push .q (.reg .rbx false), 1⟩
private abbrev i01 : Instr := ⟨.push .q (.reg .rbp false), 1⟩
private abbrev i02 : Instr := ⟨.push .q (.reg .r12 false), 2⟩
private abbrev i04 : Instr := ⟨.push .q (.reg .r13 false), 2⟩
private abbrev i06 : Instr := ⟨.push .q (.reg .r14 false), 2⟩
private abbrev i08 : Instr := ⟨.push .q (.reg .r15 false), 2⟩
private abbrev i0a : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i0e : Instr := ⟨.mov .q (.reg .rbx false) (.reg .rdi false), 3⟩
private abbrev i11 : Instr := ⟨.mov .q (.reg .rbp false) (.reg .rsi false), 3⟩
private abbrev i14 : Instr := ⟨.mov .q (.reg .r12 false) (.reg .rdx false), 3⟩
private def i17 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rax false) (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private def i1e (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r13 false) (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset p) }), 7⟩
private abbrev i25 : Instr := ⟨.bin .add .q (.reg .r13 false) (.reg .rbx false), 3⟩
private abbrev i28 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax false), 4⟩
private abbrev i2c : Instr :=
  ⟨.lea .q .rcx { base := none, index := some .rax, scale := .s8, disp := 24#64 }, 8⟩
private abbrev i34 : Instr := ⟨.bin .cmp .q (.mem { base := some .r12 }) (.reg .rcx false), 4⟩
private abbrev i38 : Instr := ⟨.jcc .b 0x64#64, 2⟩
private abbrev i3a : Instr := ⟨.mov .q (.mem { base := some .r12, disp := 8#64 }) (.imm 24#64), 9⟩
private abbrev i43 : Instr := ⟨.lea .q .r15 { base := some .r12, disp := 24#64 }, 5⟩
private abbrev i48 : Instr := ⟨.bin .xor .d (.reg .r14 false) (.reg .r14 false), 3⟩
private abbrev i4b : Instr := ⟨.bin .cmp .q (.reg .r14 false) (.mem { base := some .rsp }), 4⟩
private abbrev i4f : Instr := ⟨.jcc .ae 0x2b#64, 2⟩
private abbrev i51 : Instr := ⟨.mov .q (.reg .rdi false) (.reg .r13 false), 3⟩
private abbrev i54 : Instr := ⟨.mov .q (.reg .rsi false) (.reg .rbp false), 3⟩
private abbrev i57 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 32#64 }, 5⟩
private def i5c (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i61 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 32#64 }) (.imm 0#64), 6⟩
private abbrev i67 : Instr := ⟨.jcc .e 7#64, 2⟩
private abbrev i69 : Instr := ⟨.mov .q (.mem { base := some .r15 }) (.reg .r14 false), 3⟩
private abbrev i6c : Instr := ⟨.bin .add .q (.reg .r15 false) (.imm 8#64), 4⟩
private abbrev i70 : Instr := ⟨.bin .add .q (.reg .r13 false) (.imm 128#64), 7⟩
private abbrev i77 : Instr := ⟨.un .inc .q (.reg .r14 false), 3⟩
private abbrev i7a : Instr := ⟨.jmp (.rel 0xffffffffffffffcf#64), 2⟩
private abbrev i7c : Instr := ⟨.lea .q .rax { base := some .r12, disp := 24#64 }, 5⟩
private abbrev i81 : Instr := ⟨.bin .sub .q (.reg .r15 false) (.reg .rax false), 3⟩
private abbrev i84 : Instr := ⟨.shift .shr .q (.reg .r15 false) (.imm8 3#8), 4⟩
private abbrev i88 : Instr := ⟨.mov .q (.mem { base := some .r12, disp := 16#64 }) (.reg .r15 false), 5⟩
private abbrev i8d : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i8f : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i93 : Instr := ⟨.pop .q (.reg .r15 false), 2⟩
private abbrev i95 : Instr := ⟨.pop .q (.reg .r14 false), 2⟩
private abbrev i97 : Instr := ⟨.pop .q (.reg .r13 false), 2⟩
private abbrev i99 : Instr := ⟨.pop .q (.reg .r12 false), 2⟩
private abbrev i9b : Instr := ⟨.pop .q (.reg .rbp false), 1⟩
private abbrev i9c : Instr := ⟨.pop .q (.reg .rbx false), 1⟩
private abbrev i9d : Instr := ⟨.ret, 1⟩
private abbrev i9e : Instr := ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩
private abbrev ia3 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev ia7 : Instr := ⟨.pop .q (.reg .r15 false), 2⟩
private abbrev ia9 : Instr := ⟨.pop .q (.reg .r14 false), 2⟩
private abbrev iab : Instr := ⟨.pop .q (.reg .r13 false), 2⟩
private abbrev iad : Instr := ⟨.pop .q (.reg .r12 false), 2⟩
private abbrev iaf : Instr := ⟨.pop .q (.reg .rbp false), 1⟩
private abbrev ib0 : Instr := ⟨.pop .q (.reg .rbx false), 1⟩
private abbrev ib1 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp : Val) : Nat → Option Instr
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
  | 0x17 => some (i17 p)
  | 0x1e => some (i1e p)
  | 0x25 => some i25
  | 0x28 => some i28
  | 0x2c => some i2c
  | 0x34 => some i34
  | 0x38 => some i38
  | 0x3a => some i3a
  | 0x43 => some i43
  | 0x48 => some i48
  | 0x4b => some i4b
  | 0x4f => some i4f
  | 0x51 => some i51
  | 0x54 => some i54
  | 0x57 => some i57
  | 0x5c => some (i5c disp)
  | 0x61 => some i61
  | 0x67 => some i67
  | 0x69 => some i69
  | 0x6c => some i6c
  | 0x70 => some i70
  | 0x77 => some i77
  | 0x7a => some i7a
  | 0x7c => some i7c
  | 0x81 => some i81
  | 0x84 => some i84
  | 0x88 => some i88
  | 0x8d => some i8d
  | 0x8f => some i8f
  | 0x93 => some i93
  | 0x95 => some i95
  | 0x97 => some i97
  | 0x99 => some i99
  | 0x9b => some i9b
  | 0x9c => some i9c
  | 0x9d => some i9d
  | 0x9e => some i9e
  | 0xa3 => some ia3
  | 0xa7 => some ia7
  | 0xa9 => some ia9
  | 0xab => some iab
  | 0xad => some iad
  | 0xaf => some iaf
  | 0xb0 => some ib0
  | 0xb1 => some ib1
  | _    => none

def combinedFetch (p : Preset) (disp base cBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp) (instrAt p disp) base s with
  | some i => some i
  | none => cFetchFn cBase s

def cBytesLoaded (cBase : Val) (mem : Mem) : Prop :=
  ∀ i < cBytes.size, mem.read (cBase + BitVec.ofNat 64 i) = cBytes[i]!.toBitVec

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = 178 ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ cBase : Val,
    let disp := cBase - (e.base + 97#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    cBase.toNat + 24 ≤ 2 ^ 64 ∧
    (∀ i < 24, canonical (cBase + BitVec.ofNat 64 i) = true) ∧
    e.calleeName cBase = "lantern_is_active_validator" ∧
    (∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - cBase).toNat < 24)) ∧
    e.fetch = combinedFetch p disp e.base cBase ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes p disp) e.base mem ∧
      cBytesLoaded cBase mem)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧
      HasCalleePreset e a.preset ∧ StackApartState (stack e) m a }

/-! ## Fetch & Trace Helpers -/

private theorem run_append {fetch : Cpu → Option Instr} {a b c : Cpu}
    {tr1 tr2 : List (Val × Instr)}
    (h1 : Run fetch a tr1 b) (h2 : Run fetch b tr2 c) :
    Run fetch a (tr1 ++ tr2) c :=
  match h1 with
  | .nil _ => h2
  | .step hlive hf hrest => .step hlive hf (run_append hrest h2)

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {p : Preset} {disp : Val} {n : Nat} {i : Instr}
    (h : instrAt p disp n = some i) : n < 178 := by
  by_cases hlt : n < 178
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem fetchAt_caller_agree (p : Preset) (disp base cBase : Val) (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes p disp) (instrAt p disp) base s = some i) :
    combinedFetch p disp base cBase s = some i := by
  dsimp only [combinedFetch]; rw [hf]

private theorem fetchAt_callee_agree (p : Preset) (disp base cBase : Val)
    (hDisj : ∀ q, (q - base).toNat < 178 → ¬((q - cBase).toNat < 24))
    (s : Cpu) (i : Instr) (hf : cFetchFn cBase s = some i) :
    combinedFetch p disp base cBase s = some i := by
  have hc_lt : (s.rip - cBase).toNat < 24 := by
    by_cases hlt : (s.rip - cBase).toNat < 24
    · exact hlt
    · exfalso
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
      dsimp only [cFetchFn, Lantern.X86_64.lantern_is_active_validator.fetchFn,
        Bind.bind, Option.bind] at hf
      change (cDecodeAt cBytes (s.rip - cBase).toNat >>= fun _ => _) = some i at hf
      rw [hm] at hf
      simp [cDecodeAt, Lantern.X86_64.lantern_is_active_validator.decodeAt] at hf
  have hnone : fetchAt (linkedBytes p disp) (instrAt p disp) base s = none := by
    dsimp only [fetchAt]
    cases hin : instrAt p disp (s.rip - base).toNat with
    | none => rfl
    | some ins =>
      exfalso
      exact hDisj s.rip (instrAt_lt hin) hc_lt
  dsimp only [combinedFetch]; rw [hnone, hf]

/-! ## Step & Flag Lemmas -/

private theorem step_push_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.push .q (.reg r false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.regs.get r) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hst := step_push_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, ?_, rfl, rfl, ?_, ?_⟩
  · simp [Mem.writeSize, Size.bytes, getReg_q]
  · simp [Size.bytes]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_pop_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) (hr : r ≠ .rsp) :
    let s' := X86.step ⟨.pop .q (.reg r false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsp → g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_pop_reg .q r (s := s) (len := len) (by simp [Live, hlive]) hr.symm
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [regs_set_ne _ _ _ hr, regs_set_same]
    rfl
  · rw [regs_set_same, Value.writeView_q]
  · intro g h1 h2; rw [regs_set_ne _ _ _ h2.symm, regs_set_ne _ _ _ h1.symm]

private theorem step_mov_mem_imm_q (s : Cpu) (ea : Ea) (v : Val) (len : Nat) (hlive : s.ms = none)
    (hl : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (ea.addr s (s.rip + BitVec.ofNat 64 len)) v 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s =
      { s with
        mem := s.mem.writeN (ea.addr s (s.rip + BitVec.ofNat 64 len)) (Value.trunc .q v) 8,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setRip, Mem.writeSize, hl]
  rw [heq, trunc_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat) (hlive : s.ms = none)
    (hl : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.mem ea) (.reg r false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
      (s.regs.get r) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem ea) (.reg r false), len⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
          (s.regs.get r) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
      Cpu.setFlags, Cpu.setRip, Cpu.getReg, hl]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat) (hlive : s.ms = none)
    (hl : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r false) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.sub .q (s.regs.get r)
      (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r false) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub .q (s.regs.get r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
      Cpu.setFlags, Cpu.setRip, Cpu.getReg, hl]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_add_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r false) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg r false) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r + v),
        flags := Flags.add .q (s.regs.get r) v s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.getReg, Value.writeView_q, Flags.addResult]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [regs_set_same]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_inc_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .inc .q (.reg r false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_inc_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_shr_reg_3_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.shift .shr .q (.reg r false) (.imm8 3#8), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = (s.regs.get r) >>> 3 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hc : Flags.shiftCount .q 3#8 = 3 := by decide
  have hne : Flags.shiftCount .q 3#8 ≠ 0 := by rw [hc]; decide
  have hst := step_shift_reg_nonzero .shr .q r 3#8 (s := s) (len := len) (by simp [Live, hlive]) hne
  rw [hst, hc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Flags.shiftFlags; simp [Flags.fromResult]
  · simp [Value.writeView_q, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_xor_self_d (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r false) (.reg r false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.getReg]; rfl
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem cc_b_sub_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]

private theorem cc_ae_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  by_cases h : b.toNat ≤ a.toNat
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

private theorem cc_e_sub_q (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h0 : (a - b).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_sub] at h0
    have ha := a.isLt; have hb := b.isLt
    omega
  · intro h; rw [h, BitVec.sub_self]; rfl

private theorem readN_congr {mem1 mem2 : Mem} :
    ∀ n (p : Val), (∀ j < n, mem1.read (p + BitVec.ofNat 64 j) = mem2.read (p + BitVec.ofNat 64 j)) →
      mem1.readN p n = mem2.readN p n
  | 0, _, _ => rfl
  | n + 1, p, h => by
    unfold Mem.readN
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at h0
    have hrest : mem1.readN (p + 1) n = mem2.readN (p + 1) n := by
      apply readN_congr n (p + 1)
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have hadd : (p + 1) + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rwa [hadd]
    rw [h0, hrest]

private theorem readSize_q_congr {mem1 mem2 : Mem} {p : Val}
    (h : ∀ j < 8, mem1.read (p + BitVec.ofNat 64 j) = mem2.read (p + BitVec.ofNat 64 j)) :
    mem1.readSize .q p = mem2.readSize .q p :=
  readN_congr 8 p h

private theorem readSize_q_writeN_same (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    (mem.writeN (addr a) v 8).readSize .q (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  have hr := readN_toNat_eq_readLE (mem.writeN (addr a) v 8) (mem.writeN (addr a) v 8).read a 8
    (fun _ => rfl) hfit (by omega)
  rw [readLE_write8 _ _ _ hfit] at hr
  simpa [Mem.readSize, Size.bytes] using hr

private theorem readSize_q_writeN_outside (mem : Mem) (a b : Nat) (v : Val)
    (hfitA : Fits a 8) (hfitB : Fits b 8) (hap : Apart a 8 b 8) :
    (mem.writeN (addr a) v 8).readSize .q (addr b) = mem.readSize .q (addr b) := by
  apply readSize_q_congr
  intro j hj
  apply writeN_read_outside_within mem v 8 a hfitA _
  intro hw
  have hb := within_of_add hfitB hj
  rcases hap with h1 | h2 <;> unfold Within at hw hb <;> omega

/-! ## Callee Trace Lemma (`lantern_is_active_validator`) -/

private theorem callee_trace_info (cBase : Val) (sC : Cpu) (mC : Lantern.Reference.Memory)
    (cArgs : Lantern.Reference.IsActiveValidator.Args)
    (hloadC : cBytesLoaded cBase sC.mem)
    (hvalidC : cBase.toNat + 24 ≤ 2 ^ 64 ∧ ∀ i < 24, canonical (cBase + BitVec.ofNat 64 i) = true)
    (eC : Env) (heC_base : eC.base = cBase) (heC_cpu : eC.cpu = sC) (heC_bound : eC.bound = 8)
    (heC_text : eC.textSize = 24) (heC_entry : eC.entryOffset = 0)
    (hadmC : Admissible (Lantern.Reference.IsActiveValidator.argsList cArgs)
      (Lantern.Reference.IsActiveValidator.spec.readable mC cArgs)
      (Lantern.Reference.IsActiveValidator.spec.writable mC cArgs) eC mC)
    (hEntC : Lantern.Reference.IsActiveValidator.spec.entry mC cArgs)
    {fc : Cpu} {trC : List (Val × Instr)}
    (hrunC : Run (cFetchFn cBase) sC trC fc) (hclC : closes 0 trC = true) :
    fc.ms = none ∧
    trC.length = (if u64At mC cArgs.epoch < u64At mC (cArgs.validator + 104) then 7 else 9) ∧
    (∀ obs, obs = observe sC (trC.map Prod.snd) →
      (∀ x ∈ obs, x.1.regs.get .rsp = sC.regs.get .rsp ∧ isCall x.2 = false) ∧
      ((obs.flatMap fun x => ((dataAccesses x.2 x.1).getD []).filter (·.write == false)).flatMap
          DataAccess.addresses).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
        ((List.range 8).map (fun k => addr cArgs.epoch + BitVec.ofNat 64 k)) ++
        ((List.range 8).map (fun k => addr (cArgs.validator + 104) + BitVec.ofNat 64 k)) ++
        (if u64At mC cArgs.epoch < u64At mC (cArgs.validator + 104) then []
         else (List.range 8).map (fun k => addr (cArgs.validator + 112) + BitVec.ofNat 64 k)) ∧
      (obs.flatMap fun x => ((dataAccesses x.2 x.1).getD []).filter (·.write == true)).flatMap
          DataAccess.addresses =
        (List.range 8).map (fun k => addr cArgs.out + BitVec.ofNat 64 k)) := by
  have hc_fetch : ∀ s off ins, cBytesLoaded cBase s.mem → s.rip = cBase + BitVec.ofNat 64 off →
      cDecodeAt cBytes off = some ins → off + ins.len ≤ 24 → cFetchFn cBase s = some ins := by
    intro s off ins hmem hrip hdec hfit
    have hsub : (s.rip - cBase).toNat = off := by
      rw [hrip, BitVec.add_comm cBase, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hall : ((List.range ins.len).all fun k =>
        s.mem.read (s.rip + BitVec.ofNat 64 k) == cBytes[off + k]!.toBitVec) = true := by
      rw [List.all_eq_true]
      intro k hk
      simp only [List.mem_range] at hk
      rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add, hmem (off + k) (by rw [cBytes_size]; omega)]
      simp
    dsimp only [cFetchFn, Lantern.X86_64.lantern_is_active_validator.fetchFn,
      Bind.bind, Option.bind]
    change (cDecodeAt cBytes (s.rip - cBase).toNat >>= fun i => _) = some ins
    rw [hsub, hdec, cBytes_size]
    simp only [Bind.bind, Option.bind, Pure.pure, guard, pure, hfit, hall, ↓reduceIte]
  have hpc0 : sC.rip = cBase + 0#64 := by
    simpa [heC_base, heC_cpu, heC_entry] using hadmC.pc
  have hlive0 : sC.ms = none := by simpa [heC_cpu] using hadmC.live
  have hrdi : sC.regs.get .rdi = addr cArgs.validator := by
    simpa [heC_cpu, Lantern.Reference.IsActiveValidator.argsList, sysvArgRegs, addr] using
      hadmC.argValues 0 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hrsi : sC.regs.get .rsi = addr cArgs.epoch := by
    simpa [heC_cpu, Lantern.Reference.IsActiveValidator.argsList, sysvArgRegs, addr] using
      hadmC.argValues 1 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hrdx : sC.regs.get .rdx = addr cArgs.out := by
    simpa [heC_cpu, Lantern.Reference.IsActiveValidator.argsList, sysvArgRegs, addr] using
      hadmC.argValues 2 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hmem0 : ∀ p, sC.mem.read p = mC p := by
    intro p; simpa [heC_cpu] using hadmC.memory p
  have hretCanon : canonical (sC.mem.readSize .q (sC.regs.get .rsp)) = true := by
    simpa [heC_cpu] using hadmC.returnCanonical
  let ci0 : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi }), 3⟩
  let ci3 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let ci5 : Instr := ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 104#64 }), 4⟩
  let ci9 : Instr := ⟨.jcc .b 7#64, 2⟩
  let ci11 : Instr := ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 112#64 }), 4⟩
  let ci15 : Instr := ⟨.setcc .b (.reg .rax false), 3⟩
  let ci18 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
  let ci21 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let ci23 : Instr := ⟨.ret, 1⟩
  have hf0 : cFetchFn cBase sC = some ci0 := hc_fetch sC 0 ci0 hloadC hpc0 (by decide) (by decide)
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = X86.step ci0 sC := ⟨_, rfl⟩
  have hu1_eq : u1 = { sC with
      regs := sC.regs.set .rcx (BitVec.ofNat 64 (u64At mC cArgs.epoch)),
      rip := cBase + 3#64 } := by
    rw [hu1]; dsimp only [ci0]
    rw [step_mov_reg_mem .q .rcx _ (by simp [Live, hlive0]) rfl]
    have hEa : Ea.addr { base := some .rsi } sC (sC.rip + 3#64) = addr cArgs.epoch := by
      simp [Ea.addr, Ea.offset, hrsi]
    rw [hEa, readSize_q_eq_ofNat_u64At sC.mem mC cArgs.epoch hmem0 hEntC.2.2.2.1,
      Value.writeView_q, hpc0, BitVec.add_assoc]
    rfl
  have hload1 : cBytesLoaded cBase u1.mem := by rw [hu1_eq]; exact hloadC
  have hf3 : cFetchFn cBase u1 = some ci3 :=
    hc_fetch u1 3 ci3 hload1 (by rw [hu1_eq]) (by decide) (by decide)
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = X86.step ci3 u1 := ⟨_, rfl⟩
  have hu2_live : u2.ms = none := by
    rw [hu2]; exact (step_xor_self_d u1 .rax 2 (by rw [hu1_eq]; exact hlive0)).1
  have hu2_mem : u2.mem = sC.mem := by
    rw [hu2, (step_xor_self_d u1 .rax 2 (by rw [hu1_eq]; exact hlive0)).2.1, hu1_eq]
  have hload2 : cBytesLoaded cBase u2.mem := by rw [hu2_mem]; exact hloadC
  have hu2_rip : u2.rip = cBase + 5#64 := by
    rw [hu2, (step_xor_self_d u1 .rax 2 (by rw [hu1_eq]; exact hlive0)).2.2.1, hu1_eq,
      BitVec.add_assoc]; rfl
  have hu2_regs : u2.regs.get .rcx = BitVec.ofNat 64 (u64At mC cArgs.epoch) ∧
      u2.regs.get .rdi = addr cArgs.validator ∧ u2.regs.get .rdx = addr cArgs.out ∧
      u2.regs.get .rsp = sC.regs.get .rsp ∧ u2.regs.get .rax = 0#64 := by
    have hstep := step_xor_self_d u1 .rax 2 (by rw [hu1_eq]; exact hlive0)
    rw [← hu2] at hstep
    refine ⟨?_, ?_, ?_, ?_, hstep.2.2.2.2.1⟩
    · rw [hstep.2.2.2.2.2 .rcx (by decide), hu1_eq, regs_set_same]
    · rw [hstep.2.2.2.2.2 .rdi (by decide), hu1_eq, regs_set_ne _ _ _ (by decide), hrdi]
    · rw [hstep.2.2.2.2.2 .rdx (by decide), hu1_eq, regs_set_ne _ _ _ (by decide), hrdx]
    · rw [hstep.2.2.2.2.2 .rsp (by decide), hu1_eq, regs_set_ne _ _ _ (by decide)]
  have hf5 : cFetchFn cBase u2 = some ci5 :=
    hc_fetch u2 5 ci5 hload2 hu2_rip (by decide) (by decide)
  obtain ⟨u3, hu3⟩ : ∃ u3, u3 = X86.step ci5 u2 := ⟨_, rfl⟩
  have hu3_st := step_cmp_reg_mem_q u2 .rcx { base := some .rdi, disp := 104#64 } 4 hu2_live rfl
  rw [← hu3] at hu3_st
  have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
  have hVal104 : addr cArgs.validator + 104#64 = addr (cArgs.validator + 104) := by
    simp [addr, ← BitVec.ofNat_add]
  have hVal112 : addr cArgs.validator + 112#64 = addr (cArgs.validator + 112) := by
    simp [addr, ← BitVec.ofNat_add]
  have hEa104 : Ea.addr { base := some .rdi, disp := 104#64 } u2 (u2.rip + 4#64) =
      addr (cArgs.validator + 104) := by
    simp [Ea.addr, Ea.offset, hu2_regs.2.1, addr, ← BitVec.ofNat_add]
  have hRead104 : u2.mem.readSize .q (addr (cArgs.validator + 104)) =
      BitVec.ofNat 64 (u64At mC (cArgs.validator + 104)) := by
    rw [hu2_mem]
    have hfit104 : Fits (cArgs.validator + 104) 8 := by
      have hf := hEntC.2.1; unfold Fits at hf ⊢; omega
    exact readSize_q_eq_ofNat_u64At sC.mem mC _ hmem0 hfit104
  have hload3 : cBytesLoaded cBase u3.mem := by rw [hu3_st.2.1]; exact hload2
  have hu3_rip : u3.rip = cBase + 9#64 := by
    rw [hu3_st.2.2.1, hu2_rip, BitVec.add_assoc]; rfl
  have hf9 : cFetchFn cBase u3 = some ci9 :=
    hc_fetch u3 9 ci9 hload3 hu3_rip (by decide) (by decide)
  have hcan18 : canonical (u3.rip + 2#64 + 7#64) = true := by
    rw [hu3_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact hvalidC.2 18 (by decide)
  have hcc9 : Cc.eval .b u3.flags =
      decide (u64At mC cArgs.epoch < u64At mC (cArgs.validator + 104)) := by
    rw [hu3_st.2.2.2.1, hEa104, hRead104, hu2_regs.1, cc_b_sub_q]
    have h1 := Mem.u64At_lt mC cArgs.epoch
    have h2 := Mem.u64At_lt mC (cArgs.validator + 104)
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hLoad_after_out : ∀ (mem : Mem) (v : Val),
      cBytesLoaded cBase mem → cBytesLoaded cBase (mem.writeN (addr cArgs.out) v 8) := by
    intro mem v hm i hi
    rw [writeN_read_outside_within mem v 8 cArgs.out hEntC.2.2.2.2.2.1 _]
    · exact hm i hi
    · intro hw
      have hc : code eC (cBase + BitVec.ofNat 64 i) := by
        rw [cBytes_size] at hi
        unfold code
        rw [heC_base, heC_text, BitVec.add_comm cBase, BitVec.add_sub_cancel,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hi
      exact hadmC.dataApart _ hw hc
  have hMemRsp_after_out : ∀ (mem : Mem) (v : Val),
      (mem.writeN (addr cArgs.out) v 8).readSize .q (sC.regs.get .rsp) =
        mem.readSize .q (sC.regs.get .rsp) := by
    intro mem v
    apply readSize_q_congr
    intro j hj
    apply writeN_read_outside_within mem v 8 cArgs.out hEntC.2.2.2.2.2.1 _
    intro hw
    have hst : stack eC (sC.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow
      rw [heC_cpu, heC_bound,
        show sC.regs.get .rsp + 8 - BitVec.ofNat 64 8 = sC.regs.get .rsp from BitVec.add_sub_cancel _ _,
        BitVec.add_comm (sC.regs.get .rsp), BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadmC.stackApart _ hst).2.2 hw
  have hNotRspOfApart : ∀ (a : Nat) (hfit : Fits a 8)
      (hR : ∀ p, Within a 8 p →
        Lantern.Reference.IsActiveValidator.spec.readable mC cArgs p),
      ∀ j < 8, ¬((addr a + BitVec.ofNat 64 j - sC.regs.get .rsp).toNat < 8) := by
    intro a hfit hR j hj hlt_rsp
    have hst : stack eC (addr a + BitVec.ofNat 64 j) := by
      unfold stack stackLow
      rw [heC_cpu, heC_bound,
        show sC.regs.get .rsp + 8 - BitVec.ofNat 64 8 = sC.regs.get .rsp from BitVec.add_sub_cancel _ _]
      exact hlt_rsp
    exact (hadmC.stackApart _ hst).2.1 (hR _ (within_of_add hfit hj))
  by_cases hlt : u64At mC cArgs.epoch < u64At mC (cArgs.validator + 104)
  · simp only [hlt, ↓reduceIte]
    obtain ⟨u4, hu4⟩ : ∃ u4, u4 = X86.step ci9 u3 := ⟨_, rfl⟩
    have hu4_eq : u4 = { u3 with rip := cBase + 18#64 } := by
      rw [hu4]; dsimp only [ci9]
      rw [step_jcc .b 7#64 (by simp [Live, hu3_st.1]) (fun _ => hcan18), hcc9]
      simp only [hlt, decide_true, ↓reduceIte, hu3_rip, BitVec.add_assoc]
      rfl
    have hload4 : cBytesLoaded cBase u4.mem := by rw [hu4_eq]; exact hload3
    have hf18 : cFetchFn cBase u4 = some ci18 :=
      hc_fetch u4 18 ci18 hload4 (by rw [hu4_eq]) (by decide) (by decide)
    obtain ⟨u5, hu5⟩ : ∃ u5, u5 = X86.step ci18 u4 := ⟨_, rfl⟩
    have hu5_st := step_mov_mem_reg .q { base := some .rdx } .rax (s := u4) (len := 3)
      (by rw [hu4_eq]; simp [Live, hu3_st.1]) rfl
    rw [← hu5] at hu5_st
    have hEa18 : Ea.addr { base := some .rdx } u4 (u4.rip + 3#64) = addr cArgs.out := by
      simp [Ea.addr, Ea.offset, hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.2.1]
    have hu5_mem : u5.mem = sC.mem.writeN (addr cArgs.out) (u4.getReg .q .rax) 8 := by
      rw [hu5_st]; dsimp only; rw [hEa18, hu4_eq, hu3_st.2.1, hu2_mem, Mem.writeSize, Size.bytes]
    have hload5 : cBytesLoaded cBase u5.mem := by
      rw [hu5_mem]; exact hLoad_after_out sC.mem _ hloadC
    have hu5_rip : u5.rip = cBase + 21#64 := by
      rw [hu5_st]; dsimp only; rw [hu4_eq, BitVec.add_assoc]; rfl
    have hf21 : cFetchFn cBase u5 = some ci21 :=
      hc_fetch u5 21 ci21 hload5 hu5_rip (by decide) (by decide)
    obtain ⟨u6, hu6⟩ : ∃ u6, u6 = X86.step ci21 u5 := ⟨_, rfl⟩
    have hu6_st := step_xor_self_d u5 .rax 2 (by rw [hu5_st, hu4_eq]; exact hu3_st.1)
    rw [← hu6] at hu6_st
    have hload6 : cBytesLoaded cBase u6.mem := by rw [hu6_st.2.1]; exact hload5
    have hu6_rip : u6.rip = cBase + 23#64 := by
      rw [hu6_st.2.2.1, hu5_rip, BitVec.add_assoc]; rfl
    have hf23 : cFetchFn cBase u6 = some ci23 :=
      hc_fetch u6 23 ci23 hload6 hu6_rip (by decide) (by decide)
    have hu6_rsp : u6.regs.get .rsp = sC.regs.get .rsp := by
      rw [hu6_st.2.2.2.2.2 .rsp (by decide), hu5_st, hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.2.2.1]
    have hu6_mem_rsp : u6.mem.readSize .q (u6.regs.get .rsp) = sC.mem.readSize .q (sC.regs.get .rsp) := by
      rw [hu6_rsp, hu6_st.2.1, hu5_mem]
      exact hMemRsp_after_out sC.mem _
    obtain ⟨u7, hu7⟩ : ∃ u7, u7 = X86.step ci23 u6 := ⟨_, rfl⟩
    have hu7_st : u7 = { u6.setReg .q .rsp (u6.regs.get .rsp + 8#64) with
        rip := u6.mem.readSize .q (u6.regs.get .rsp) } := by
      rw [hu7]; dsimp only [ci23]
      exact step_ret_taken (by simp [Live, hu6_st.1]) (by
        dsimp only [Cpu.readMem]; rw [hu6_mem_rsp]; exact hretCanon)
    have hr7 : Run (cFetchFn cBase) u6 [(u6.rip, ci23)] u7 :=
      .step hu6_st.1 hf23 (hu7 ▸ .nil u7)
    have hr6 : Run (cFetchFn cBase) u5 [(u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step (by rw [hu5_st, hu4_eq]; exact hu3_st.1) hf21 (hu6 ▸ hr7)
    have hr5 : Run (cFetchFn cBase) u4 [(u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step (by rw [hu4_eq]; exact hu3_st.1) hf18 (hu5 ▸ hr6)
    have hr4 : Run (cFetchFn cBase) u3 [(u3.rip, ci9), (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step hu3_st.1 hf9 (hu4 ▸ hr5)
    have hr3 : Run (cFetchFn cBase) u2
        [(u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step hu2_live hf5 (hu3 ▸ hr4)
    have hr2 : Run (cFetchFn cBase) u1
        [(u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step (by rw [hu1_eq]; exact hlive0) hf3 (hu2 ▸ hr3)
    have hrunBuilt : Run (cFetchFn cBase) sC
        [(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] u7 :=
      .step hlive0 hf0 (hu1 ▸ hr2)
    have hclBuilt : closes 0
        [(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)] = true := by
      dsimp only [closes, isReturn, isCall, ci0, ci3, ci5, ci9, ci18, ci21, ci23]; rfl
    obtain ⟨htr_eq, hfc_eq⟩ := closes_unique hrunC hclC hrunBuilt hclBuilt
    subst htr_eq; subst hfc_eq
    refine ⟨by rw [hu7_st]; exact hu6_st.1, by simp, fun obs hobs => ?_⟩
    subst hobs
    have hobs_eq : observe sC ([(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9),
          (u4.rip, ci18), (u5.rip, ci21), (u6.rip, ci23)].map Prod.snd) =
        [(sC, ci0), (u1, ci3), (u2, ci5), (u3, ci9), (u4, ci18), (u5, ci21), (u6, ci23)] := by
      simp [observe, ← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6]
    rw [hobs_eq]
    have hrsp1 : u1.regs.get .rsp = sC.regs.get .rsp := by rw [hu1_eq, regs_set_ne _ _ _ (by decide)]
    have hrsp3 : u3.regs.get .rsp = sC.regs.get .rsp := by rw [hu3_st.2.2.2.2, hu2_regs.2.2.2.1]
    have hrsp4 : u4.regs.get .rsp = sC.regs.get .rsp := by rw [hu4_eq, hrsp3]
    have hrsp5 : u5.regs.get .rsp = sC.regs.get .rsp := by rw [hu5_st, hrsp4]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hrsp1, rfl⟩
      · exact ⟨hu2_regs.2.2.2.1, rfl⟩
      · exact ⟨hrsp3, rfl⟩
      · exact ⟨hrsp4, rfl⟩
      · exact ⟨hrsp5, rfl⟩
      · exact ⟨hu6_rsp, rfl⟩
    · have hEa0 : Ea.addr { base := some .rsi } sC (sC.rip + 3#64) = addr cArgs.epoch := by
        simp [Ea.addr, Ea.offset, hrsi]
      have hf_ep : ((List.range 8).map fun j => addr cArgs.epoch + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
          ((List.range 8).map fun j => addr cArgs.epoch + BitVec.ofNat 64 j) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hNotRspOfApart cArgs.epoch hEntC.2.2.2.1 (fun p hp => Or.inr hp) j hj
      have hf_v104 : ((List.range 8).map fun j => addr (cArgs.validator + 104) + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
          ((List.range 8).map fun j => addr (cArgs.validator + 104) + BitVec.ofNat 64 j) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        have hfit104 : Fits (cArgs.validator + 104) 8 := by
          have hf := hEntC.2.1; unfold Fits at hf ⊢; omega
        have hR104 : ∀ p, Within (cArgs.validator + 104) 8 p →
            Lantern.Reference.IsActiveValidator.spec.readable mC cArgs p := fun p hp =>
          Or.inl (by unfold Within at hp ⊢; omega)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hNotRspOfApart (cArgs.validator + 104) hfit104 hR104 j hj
      have hf_rsp : ((List.range 8).map fun j => u6.regs.get .rsp + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hu6_rsp, BitVec.add_comm (sC.regs.get .rsp), BitVec.add_sub_cancel,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp [hj]
      simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil,
        dataAccesses, ci0, ci3, ci5, ci9, ci18, ci21, ci23, operandAccess, Size.bytes,
        Ea.addr, Ea.offset, hAddZ, hrsi, hu2_regs.2.1, hVal104, Option.getD_some,
        List.filter_cons, List.filter_nil, List.nil_append,
        show (false == false) = true from rfl, show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, DataAccess.addresses, List.filter_append,
        hf_ep, hf_v104, hf_rsp, List.append_assoc]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccesses, ci0, ci3, ci5, ci9,
        ci18, ci21, ci23, operandAccess, Size.bytes, Ea.addr, Ea.offset, hAddZ,
        hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.2.1, Option.getD_some,
        List.filter_cons, List.filter_nil, List.append_nil, List.nil_append,
        show (false == true) = false from rfl, show (true == true) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, DataAccess.addresses]
  · simp only [hlt, ↓reduceIte]
    obtain ⟨u4, hu4⟩ : ∃ u4, u4 = X86.step ci9 u3 := ⟨_, rfl⟩
    have hu4_eq : u4 = { u3 with rip := cBase + 11#64 } := by
      rw [hu4]; dsimp only [ci9]
      rw [step_jcc .b 7#64 (by simp [Live, hu3_st.1]) (fun _ => hcan18), hcc9]
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hu3_rip, BitVec.add_assoc]
      rfl
    have hload4 : cBytesLoaded cBase u4.mem := by rw [hu4_eq]; exact hload3
    have hf11 : cFetchFn cBase u4 = some ci11 :=
      hc_fetch u4 11 ci11 hload4 (by rw [hu4_eq]) (by decide) (by decide)
    obtain ⟨u5, hu5⟩ : ∃ u5, u5 = X86.step ci11 u4 := ⟨_, rfl⟩
    have hu5_st := step_cmp_reg_mem_q u4 .rcx { base := some .rdi, disp := 112#64 } 4
      (by rw [hu4_eq]; exact hu3_st.1) rfl
    rw [← hu5] at hu5_st
    have hEa112 : Ea.addr { base := some .rdi, disp := 112#64 } u4 (u4.rip + 4#64) =
        addr (cArgs.validator + 112) := by
      simp [Ea.addr, Ea.offset, hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.1, addr, ← BitVec.ofNat_add]
    have hload5 : cBytesLoaded cBase u5.mem := by rw [hu5_st.2.1]; exact hload4
    have hu5_rip : u5.rip = cBase + 15#64 := by
      rw [hu5_st.2.2.1, hu4_eq, BitVec.add_assoc]; rfl
    have hf15 : cFetchFn cBase u5 = some ci15 :=
      hc_fetch u5 15 ci15 hload5 hu5_rip (by decide) (by decide)
    obtain ⟨u6, hu6⟩ : ∃ u6, u6 = X86.step ci15 u5 := ⟨_, rfl⟩
    have hu6_st : u6.ms = none ∧ u6.mem = u5.mem ∧ u6.rip = cBase + 18#64 ∧
        u6.regs.get .rdx = addr cArgs.out ∧ u6.regs.get .rsp = sC.regs.get .rsp := by
      have hstop : u5.stopped = false := by simp [Cpu.stopped, hu5_st.1]
      have heq : X86.step ci15 u5 =
          (u5.setReg .b .rax (if Cc.eval .b u5.flags then 1#64 else 0#64)).setRip (u5.rip + 3#64) := by
        simp [ci15, X86.step, hstop, Op.lockIllegal, Cpu.writeOperand,
          Cpu.setReg, Cpu.setRip]
      rw [hu6, heq]
      refine ⟨hu5_st.1, rfl, ?_, ?_, ?_⟩
      · rw [hu5_rip, BitVec.add_assoc]; rfl
      · rw [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ _ _ (by decide),
          hu5_st.2.2.2.2, hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.2.1]
      · rw [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ _ _ (by decide),
          hu5_st.2.2.2.2, hu4_eq, hu3_st.2.2.2.2, hu2_regs.2.2.2.1]
    have hload6 : cBytesLoaded cBase u6.mem := by rw [hu6_st.2.1]; exact hload5
    have hf18 : cFetchFn cBase u6 = some ci18 :=
      hc_fetch u6 18 ci18 hload6 hu6_st.2.2.1 (by decide) (by decide)
    obtain ⟨u7, hu7⟩ : ∃ u7, u7 = X86.step ci18 u6 := ⟨_, rfl⟩
    have hu7_st := step_mov_mem_reg .q { base := some .rdx } .rax (s := u6) (len := 3)
      (by simp [Live, hu6_st.1]) rfl
    rw [← hu7] at hu7_st
    have hEa18 : Ea.addr { base := some .rdx } u6 (u6.rip + 3#64) = addr cArgs.out := by
      simp [Ea.addr, Ea.offset, hu6_st.2.2.2.1]
    have hu7_mem : u7.mem = sC.mem.writeN (addr cArgs.out) (u6.getReg .q .rax) 8 := by
      rw [hu7_st]; dsimp only; rw [hEa18, hu6_st.2.1, hu5_st.2.1, hu4_eq, hu3_st.2.1, hu2_mem,
        Mem.writeSize, Size.bytes]
    have hload7 : cBytesLoaded cBase u7.mem := by
      rw [hu7_mem]; exact hLoad_after_out sC.mem _ hloadC
    have hu7_rip : u7.rip = cBase + 21#64 := by
      rw [hu7_st]; dsimp only; rw [hu6_st.2.2.1, BitVec.add_assoc]; rfl
    have hf21 : cFetchFn cBase u7 = some ci21 :=
      hc_fetch u7 21 ci21 hload7 hu7_rip (by decide) (by decide)
    obtain ⟨u8, hu8⟩ : ∃ u8, u8 = X86.step ci21 u7 := ⟨_, rfl⟩
    have hu8_st := step_xor_self_d u7 .rax 2 (by rw [hu7_st]; exact hu6_st.1)
    rw [← hu8] at hu8_st
    have hload8 : cBytesLoaded cBase u8.mem := by rw [hu8_st.2.1]; exact hload7
    have hu8_rip : u8.rip = cBase + 23#64 := by
      rw [hu8_st.2.2.1, hu7_rip, BitVec.add_assoc]; rfl
    have hf23 : cFetchFn cBase u8 = some ci23 :=
      hc_fetch u8 23 ci23 hload8 hu8_rip (by decide) (by decide)
    have hu8_rsp : u8.regs.get .rsp = sC.regs.get .rsp := by
      rw [hu8_st.2.2.2.2.2 .rsp (by decide), hu7_st, hu6_st.2.2.2.2]
    have hu8_mem_rsp : u8.mem.readSize .q (u8.regs.get .rsp) = sC.mem.readSize .q (sC.regs.get .rsp) := by
      rw [hu8_rsp, hu8_st.2.1, hu7_mem]
      exact hMemRsp_after_out sC.mem _
    obtain ⟨u9, hu9⟩ : ∃ u9, u9 = X86.step ci23 u8 := ⟨_, rfl⟩
    have hu9_st : u9 = { u8.setReg .q .rsp (u8.regs.get .rsp + 8#64) with
        rip := u8.mem.readSize .q (u8.regs.get .rsp) } := by
      rw [hu9]; dsimp only [ci23]
      exact step_ret_taken (by simp [Live, hu8_st.1]) (by
        dsimp only [Cpu.readMem]; rw [hu8_mem_rsp]; exact hretCanon)
    have hr9 : Run (cFetchFn cBase) u8 [(u8.rip, ci23)] u9 :=
      .step hu8_st.1 hf23 (hu9 ▸ .nil u9)
    have hr8 : Run (cFetchFn cBase) u7 [(u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step (by rw [hu7_st]; exact hu6_st.1) hf21 (hu8 ▸ hr9)
    have hr7 : Run (cFetchFn cBase) u6 [(u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step hu6_st.1 hf18 (hu7 ▸ hr8)
    have hr6 : Run (cFetchFn cBase) u5
        [(u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step hu5_st.1 hf15 (hu6 ▸ hr7)
    have hr5 : Run (cFetchFn cBase) u4
        [(u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step (by rw [hu4_eq]; exact hu3_st.1) hf11 (hu5 ▸ hr6)
    have hr4 : Run (cFetchFn cBase) u3
        [(u3.rip, ci9), (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step hu3_st.1 hf9 (hu4 ▸ hr5)
    have hr3 : Run (cFetchFn cBase) u2
        [(u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step hu2_live hf5 (hu3 ▸ hr4)
    have hr2 : Run (cFetchFn cBase) u1
        [(u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step (by rw [hu1_eq]; exact hlive0) hf3 (hu2 ▸ hr3)
    have hrunBuilt : Run (cFetchFn cBase) sC
        [(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] u9 :=
      .step hlive0 hf0 (hu1 ▸ hr2)
    have hclBuilt : closes 0
        [(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9), (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)] = true := by
      dsimp only [closes, isReturn, isCall, ci0, ci3, ci5, ci9, ci11, ci15, ci18, ci21, ci23]; rfl
    obtain ⟨htr_eq, hfc_eq⟩ := closes_unique hrunC hclC hrunBuilt hclBuilt
    subst htr_eq; subst hfc_eq
    refine ⟨by rw [hu9_st]; exact hu8_st.1, by simp, fun obs hobs => ?_⟩
    subst hobs
    have hobs_eq : observe sC ([(sC.rip, ci0), (u1.rip, ci3), (u2.rip, ci5), (u3.rip, ci9),
          (u4.rip, ci11), (u5.rip, ci15), (u6.rip, ci18), (u7.rip, ci21), (u8.rip, ci23)].map Prod.snd) =
        [(sC, ci0), (u1, ci3), (u2, ci5), (u3, ci9),
         (u4, ci11), (u5, ci15), (u6, ci18), (u7, ci21), (u8, ci23)] := by
      simp [observe, ← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6, ← hu7, ← hu8]
    rw [hobs_eq]
    have hrsp1 : u1.regs.get .rsp = sC.regs.get .rsp := by rw [hu1_eq, regs_set_ne _ _ _ (by decide)]
    have hrsp3 : u3.regs.get .rsp = sC.regs.get .rsp := by rw [hu3_st.2.2.2.2, hu2_regs.2.2.2.1]
    have hrsp4 : u4.regs.get .rsp = sC.regs.get .rsp := by rw [hu4_eq, hrsp3]
    have hrsp5 : u5.regs.get .rsp = sC.regs.get .rsp := by rw [hu5_st.2.2.2.2, hrsp4]
    have hrsp7 : u7.regs.get .rsp = sC.regs.get .rsp := by rw [hu7_st, hu6_st.2.2.2.2]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hrsp1, rfl⟩
      · exact ⟨hu2_regs.2.2.2.1, rfl⟩
      · exact ⟨hrsp3, rfl⟩
      · exact ⟨hrsp4, rfl⟩
      · exact ⟨hrsp5, rfl⟩
      · exact ⟨hu6_st.2.2.2.2, rfl⟩
      · exact ⟨hrsp7, rfl⟩
      · exact ⟨hu8_rsp, rfl⟩
    · have hEa0 : Ea.addr { base := some .rsi } sC (sC.rip + 3#64) = addr cArgs.epoch := by
        simp [Ea.addr, Ea.offset, hrsi]
      have hf_ep : ((List.range 8).map fun j => addr cArgs.epoch + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
          ((List.range 8).map fun j => addr cArgs.epoch + BitVec.ofNat 64 j) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hNotRspOfApart cArgs.epoch hEntC.2.2.2.1 (fun p hp => Or.inr hp) j hj
      have hf_v104 : ((List.range 8).map fun j => addr (cArgs.validator + 104) + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
          ((List.range 8).map fun j => addr (cArgs.validator + 104) + BitVec.ofNat 64 j) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        have hfit104 : Fits (cArgs.validator + 104) 8 := by
          have hf := hEntC.2.1; unfold Fits at hf ⊢; omega
        have hR104 : ∀ p, Within (cArgs.validator + 104) 8 p →
            Lantern.Reference.IsActiveValidator.spec.readable mC cArgs p := fun p hp =>
          Or.inl (by unfold Within at hp ⊢; omega)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hNotRspOfApart (cArgs.validator + 104) hfit104 hR104 j hj
      have hf_v112 : ((List.range 8).map fun j => addr (cArgs.validator + 112) + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) =
          ((List.range 8).map fun j => addr (cArgs.validator + 112) + BitVec.ofNat 64 j) := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        have hfit112 : Fits (cArgs.validator + 112) 8 := by
          have hf := hEntC.2.1; unfold Fits at hf ⊢; omega
        have hR112 : ∀ p, Within (cArgs.validator + 112) 8 p →
            Lantern.Reference.IsActiveValidator.spec.readable mC cArgs p := fun p hp =>
          Or.inl (by unfold Within at hp ⊢; omega)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hNotRspOfApart (cArgs.validator + 112) hfit112 hR112 j hj
      have hf_rsp : ((List.range 8).map fun j => u8.regs.get .rsp + BitVec.ofNat 64 j).filter
          (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hu8_rsp, BitVec.add_comm (sC.regs.get .rsp), BitVec.add_sub_cancel,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp [hj]
      simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil,
        dataAccesses, ci0, ci3, ci5, ci9, ci11, ci15, ci18, ci21, ci23, operandAccess, Size.bytes,
        Ea.addr, Ea.offset, hAddZ, hrsi, hu2_regs.2.1, hu4_eq, hu3_st.2.2.2.2, hVal104, hVal112,
        Option.getD_some, List.filter_cons, List.filter_nil, List.nil_append,
        show (false == false) = true from rfl, show (true == false) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, DataAccess.addresses, List.filter_append,
        hf_ep, hf_v104, hf_v112, hf_rsp, List.append_assoc]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccesses, ci0, ci3, ci5, ci9,
        ci11, ci15, ci18, ci21, ci23, operandAccess, Size.bytes, Ea.addr, Ea.offset, hAddZ,
        hu6_st.2.2.2.1, Option.getD_some,
        List.filter_cons, List.filter_nil, List.append_nil, List.nil_append,
        show (false == true) = false from rfl, show (true == true) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, DataAccess.addresses]

/-! ## Caller Trace, Memory, and Stack Helpers -/

private theorem caller_fetch_of_loaded (p : Preset) (disp base cBase : Val) (s : Cpu)
    (off : Nat) (ins : Instr) (hload : bytesLoaded (linkedBytes p disp) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hin : instrAt p disp off = some ins) (hfit : off + ins.len ≤ 178) :
    combinedFetch p disp base cBase s = some ins := by
  apply fetchAt_caller_agree
  exact fetchAt_of_loaded (linkedBytes p disp) (instrAt p disp) base s off ins hload hrip hin
    (by rw [linkedBytes_size]; exact hfit)

private theorem bytesLoaded_writeN {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a : Nat) (v : Val) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ∀ i < bytes.size, p ≠ base + BitVec.ofNat 64 i) :
    bytesLoaded bytes base (mem.writeN (addr a) v 8) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  rw [writeN_read_outside_within mem v 8 a hfit _ (fun hw => hapart _ hw k.val k.isLt rfl)]
  exact (hload.2 k).2

private theorem bytesLoaded_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a : Nat) (v : Val) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ∀ i < bytes.size, p ≠ base + BitVec.ofNat 64 i) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  simpa [Mem.writeSize, Size.bytes] using bytesLoaded_writeN hload a v hfit hapart

private theorem cBytesLoaded_writeN {cBase : Val} {mem : Mem}
    (hload : cBytesLoaded cBase mem) (a : Nat) (v : Val) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ∀ i < cBytes.size, p ≠ cBase + BitVec.ofNat 64 i) :
    cBytesLoaded cBase (mem.writeN (addr a) v 8) := by
  intro i hi
  rw [writeN_read_outside_within mem v 8 a hfit _ (fun hw => hapart _ hw i hi rfl)]
  exact hload i hi

private theorem cBytesLoaded_writeSize_q {cBase : Val} {mem : Mem}
    (hload : cBytesLoaded cBase mem) (a : Nat) (v : Val) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ∀ i < cBytes.size, p ≠ cBase + BitVec.ofNat 64 i) :
    cBytesLoaded cBase (mem.writeSize .q (addr a) v) := by
  simpa [Mem.writeSize, Size.bytes] using cBytesLoaded_writeN hload a v hfit hapart

private theorem stackOff_eq (rsp0 : Val) {off : Nat} (hoff : off ≤ 112) :
    rsp0 + 8 - BitVec.ofNat 64 (120 - off) = rsp0 - BitVec.ofNat 64 (112 - off) := by
  rw [show (120 - off : Nat) = 8 + (112 - off) by omega, BitVec.ofNat_add,
    ← BitVec.sub_sub, show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]

private theorem bitvec_sub_toNat_of_le {x y : Val} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem stack_slot_within {e : Env} (hbound : e.bound = 120)
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff : off ≤ 112) :
    Fits ((e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat) 8 ∧
    addr ((e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat) =
      e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off) ∧
    (∀ p, Within ((e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat) 8 p →
      stack e p) := by
  let rsp0 := (e.cpu.regs.get .rsp).toNat
  have hge : 112 ≤ rsp0 := by omega
  have hlt : rsp0 < 2 ^ 64 := (e.cpu.regs.get .rsp).isLt
  have hof : (BitVec.ofNat 64 (112 - off)).toNat = 112 - off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat = rsp0 - (112 - off) := by
    rw [bitvec_sub_toNat_of_le (by rw [hof]; change 112 - off ≤ rsp0; omega), hof]
  refine ⟨?_, ?_, ?_⟩
  · unfold Fits; rw [hsub]; omega
  · exact BitVec.eq_of_toNat_eq (by simp [addr])
  · intro p hp
    unfold Within at hp
    rw [hsub] at hp
    unfold stack stackLow
    rw [hbound, stackOff_eq (e.cpu.regs.get .rsp) (by omega : 0 ≤ 112), Nat.sub_zero]
    have hlow : (e.cpu.regs.get .rsp - BitVec.ofNat 64 112).toNat = rsp0 - 112 := by
      have h112 : (BitVec.ofNat 64 112).toNat = 112 := by decide
      rw [bitvec_sub_toNat_of_le (by rw [h112]; exact hge), h112]
    rw [bitvec_sub_toNat_of_le (by rw [hlow]; omega), hlow]
    omega

private theorem write_stack_preserves {e : Env} {p : Preset} {disp cBase : Val}
    {m : Lantern.Reference.Memory} {a : Args}
    (htext : e.textSize = 178)
    (hstackApart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (hCalleeAuth : ∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hstackPerm : ∀ q, stack e q → e.authority.readable q ∧ e.authority.writable q)
    (mem : Mem) (hload : bytesLoaded (linkedBytes p disp) e.base mem)
    (hcload : cBytesLoaded cBase mem)
    (slot : Nat) (hslot_fits : Fits slot 8) (hslot_in : ∀ q, Within slot 8 q → stack e q) (v : Val) :
    bytesLoaded (linkedBytes p disp) e.base (mem.writeN (addr slot) v 8) ∧
    cBytesLoaded cBase (mem.writeN (addr slot) v 8) ∧
    (∀ q, ¬stack e q → (mem.writeN (addr slot) v 8).read q = mem.read q) := by
  refine ⟨?_, ?_, ?_⟩
  · apply bytesLoaded_writeN hload slot v hslot_fits
    intro q hq i hi hqe
    rw [linkedBytes_size] at hi
    have hst := hslot_in q hq
    have hnc := (hstackApart q hst).1
    apply hnc
    unfold code
    rw [htext, hqe, BitVec.add_comm e.base, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · apply cBytesLoaded_writeN hcload slot v hslot_fits
    intro q hq i hi hqe
    rw [cBytes_size] at hi
    have hst := hslot_in q hq
    have hw := (hstackPerm q hst).2
    have hnw := (hCalleeAuth q (by
      rw [hqe, BitVec.add_comm cBase, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi)).2.2
    exact hnw hw
  · intro q hns
    exact writeN_read_outside_within mem v 8 slot hslot_fits q (fun hw => hns (hslot_in q hw))

private theorem write_writable_preserves {e : Env} {p : Preset} {disp cBase : Val}
    {m : Lantern.Reference.Memory} {a : Args}
    (htext : e.textSize = 178)
    (hdataApart : ∀ q, spec.writable m a q → ¬code e q)
    (hCalleeAuth : ∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hwritePerm : ∀ q, spec.writable m a q → e.authority.readable q ∧ e.authority.writable q)
    (hstackApart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    (mem : Mem) (hload : bytesLoaded (linkedBytes p disp) e.base mem)
    (hcload : cBytesLoaded cBase mem)
    (slot : Nat) (hslot_fits : Fits slot 8)
    (hslot_wr : ∀ q, Within slot 8 q → spec.writable m a q) (v : Val) :
    bytesLoaded (linkedBytes p disp) e.base (mem.writeN (addr slot) v 8) ∧
    cBytesLoaded cBase (mem.writeN (addr slot) v 8) ∧
    (∀ q, ¬Within slot 8 q → (mem.writeN (addr slot) v 8).read q = mem.read q) ∧
    (∀ q, stack e q → (mem.writeN (addr slot) v 8).read q = mem.read q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply bytesLoaded_writeN hload slot v hslot_fits
    intro q hq i hi hqe
    rw [linkedBytes_size] at hi
    have hnc := hdataApart q (hslot_wr q hq)
    apply hnc
    unfold code
    rw [htext, hqe, BitVec.add_comm e.base, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · apply cBytesLoaded_writeN hcload slot v hslot_fits
    intro q hq i hi hqe
    rw [cBytes_size] at hi
    have hw := (hwritePerm q (hslot_wr q hq)).2
    have hnw := (hCalleeAuth q (by
      rw [hqe, BitVec.add_comm cBase, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi)).2.2
    exact hnw hw
  · intro q hnw
    exact writeN_read_outside_within mem v 8 slot hslot_fits q hnw
  · intro q hst
    exact writeN_read_outside_within mem v 8 slot hslot_fits q
      (fun hw => (hstackApart q hst).2.2 (hslot_wr q hw))

private theorem stack_slot_disjoint {e : Env}
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (off1 off2 : Nat) (h1 : off1 ≤ 112) (h2 : off2 ≤ 112) (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1)
    (mem : Mem) (v : Val) :
    (mem.writeN (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off1)).toNat) v 8).readSize .q
        (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)) =
      mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)) := by
  let rsp0 := (e.cpu.regs.get .rsp).toNat
  have hlt := (e.cpu.regs.get .rsp).isLt
  have hof1 : (BitVec.ofNat 64 (112 - off1)).toNat = 112 - off1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hof2 : (BitVec.ofNat 64 (112 - off2)).toNat = 112 - off2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off1)).toNat = rsp0 - (112 - off1) := by
    rw [bitvec_sub_toNat_of_le (by rw [hof1]; change 112 - off1 ≤ rsp0; omega), hof1]
  have hs2 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)).toNat = rsp0 - (112 - off2) := by
    rw [bitvec_sub_toNat_of_le (by rw [hof2]; change 112 - off2 ≤ rsp0; omega), hof2]
  have hfit1 : Fits (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off1)).toNat 8 := by
    unfold Fits; rw [hs1]; omega
  apply readSize_q_congr
  intro j hj
  apply writeN_read_outside_within mem v 8 _ hfit1
  intro hw
  unfold Within at hw
  rw [hs1] at hw
  have hj2 : ((e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)) + BitVec.ofNat 64 j).toNat =
      rsp0 - (112 - off2) + j := by
    rw [BitVec.toNat_add, hs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hj2] at hw
  omega

private def addr8 (a : Nat) : List Val :=
  (List.range 8).map fun j => addr a + BitVec.ofNat 64 j

private def pubFilter (e : Env) (q : Val) : Bool :=
  !(decide (stack e q)) && !(decide (code e q))

private def iterReads (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List Val :=
  addr8 a.epoch ++
  addr8 (validatorAddr m a idx + 104) ++
  (if u64At m a.epoch < u64At m (validatorAddr m a idx + 104) then []
   else addr8 (validatorAddr m a idx + 112))

private def loopReads (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Val
  | _, 0 => []
  | idx, rem + 1 => iterReads m a idx ++ loopReads m a (idx + 1) rem

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Val :=
  let head :=
    addr8 (a.state + validatorsCountOffset a.preset) ++
    addr8 (a.state + validatorsOffset a.preset) ++
    addr8 a.out
  let raw :=
    if listSize m a.out < 24 + 8 * validatorsCount m a then head
    else head ++ loopReads m a 0 (validatorsCount m a)
  raw.filter (pubFilter e)

private def loopWrites (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → List Val
  | _, 0, _ => []
  | idx, rem + 1, cursor =>
    if isValidatorActive a.preset m a.state a.epoch idx then
      addr8 (a.out + 24 + 8 * cursor) ++ loopWrites m a (idx + 1) rem (cursor + 1)
    else
      loopWrites m a (idx + 1) rem cursor

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Val :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else
    (addr8 (a.out + 8) ++
      loopWrites m a 0 (validatorsCount m a) 0 ++
      addr8 (a.out + 16)).filter (pubFilter e)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 2
  | idx, rem + 1 =>
    let calleeSteps := if u64At m a.epoch < u64At m (validatorAddr m a idx + 104) then 7 else 9
    let storeSteps := if isValidatorActive a.preset m a.state a.epoch idx then 2 else 0
    6 + calleeSteps + 2 + storeSteps + 3 + loopSteps m a (idx + 1) rem

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then 26
  else 20 + loopSteps m a 0 (validatorsCount m a) + 13

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ idx rem, loopSteps m a idx rem ≤ 2 + 22 * rem
  | _, 0 => by simp [loopSteps]
  | idx, rem + 1 => by
    have ih := loopSteps_le m a (idx + 1) rem
    simp only [loopSteps]
    split <;> split <;> omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  split
  · omega
  · have h := loopSteps_le m a 0 (validatorsCount m a)
    omega

private def expectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else List.replicate (validatorsCount m a) "lantern_is_active_validator"

private theorem addr_add_nat_val (a k : Nat) : addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem dataBytes_eq_of_nil_acc (e : Env) (b : Bool) (s : Cpu) (i : Instr)
    (h : dataAccesses i s = some []) : dataBytes e b [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, h]

private theorem dataBytes_stack_only (e : Env) (s : Cpu) (i : Instr)
    (acc : DataAccess) (h : dataAccesses i s = some [acc])
    (hstk : ∀ q ∈ acc.addresses, stack e q) :
    dataBytes e false [(s, i)] = [] ∧ dataBytes e true [(s, i)] = [] := by
  have hfilt : (acc.addresses.filter fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    simp [hstk q hq]
  cases hw : acc.write <;> simp [dataBytes, accessList, accessOf, h, hw, hfilt]

private theorem stack_slot_filter_nil (e : Env) (hbound : e.bound = 120)
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff : off ≤ 112) :
    (((List.range 8).map fun j =>
      (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) + BitVec.ofNat 64 j).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
  have ⟨hfit, had, hst⟩ := stack_slot_within hbound hsfits hoff
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [List.mem_map, List.mem_range] at hq
  rcases hq with ⟨j, hj, rfl⟩
  rw [← had]
  simp only [hst _ (within_of_add hfit hj), decide_true, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, not_false_eq_true]

private theorem stack_slot_read_eq_8 {e : Env} (hbound : e.bound = 120)
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff : off ≤ 112) :
    let p := e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)
    addr p.toNat = p ∧ Fits p.toNat 8 ∧ (∀ q, Within p.toNat 8 q → stack e q) :=
  ⟨BitVec.eq_of_toNat_eq (by simp [addr]), (stack_slot_within hbound hsfits hoff).1, (stack_slot_within hbound hsfits hoff).2.2⟩

private theorem step_sub_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r false) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_sub_reg_imm .q r v (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r false) (.reg r' false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.reg r false) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hl
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r false) (.reg r' false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_add_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_sub_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r false) (.reg r' false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_sub_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hl : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.mem ea) (.reg r false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs = s.regs := by
  have hst := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hl
  rw [hst]
  refine ⟨hlive, ?_, rfl, rfl, rfl⟩
  simp [Mem.writeSize, Size.bytes, getReg_q]

private theorem step_mov_reg_imm_d (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg r false) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = Value.trunc .d v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_mov_reg_imm .d r v (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

private theorem within_stack_add_lt {e : Env} (hbound : e.bound = 120)
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff : off ≤ 112) (j : Nat) (hj : j < 8) :
    stack e ((e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) + BitVec.ofNat 64 j) := by
  have ⟨hfit, had, hst⟩ := stack_slot_within hbound hsfits hoff
  rw [← had]
  exact hst _ (within_of_add hfit hj)

private theorem stack_use_sub_le (rsp0 : Val) (k : Nat)
    (hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64) (hk : k ≤ 112) :
    (rsp0 + 8 - (rsp0 - BitVec.ofNat 64 k)).toNat ≤ 120 := by
  have hlt := rsp0.isLt
  have hk_nat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (rsp0 - BitVec.ofNat 64 k).toNat = rsp0.toNat - k := by
    rw [bitvec_sub_toNat_of_le (by rw [hk_nat]; omega), hk_nat]
  have h8 : (8 : Val).toNat = 8 := rfl
  have hr8 : (rsp0 + 8).toNat = rsp0.toNat + 8 ∨ (rsp0 + 8 = 0#64 ∧ rsp0.toNat + 8 = 2 ^ 64) := by
    by_cases hwrap : rsp0.toNat + 8 < 2 ^ 64
    · left; rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt hwrap]
    · right
      have h2 : rsp0.toNat + 8 = 2 ^ 64 := by omega
      refine ⟨BitVec.eq_of_toNat_eq ?_, h2⟩
      rw [BitVec.toNat_add, h8, h2]; rfl
  rcases hr8 with hr8 | ⟨hz, h2⟩
  · rw [bitvec_sub_toNat_of_le (by rw [hr8, hsub]; omega), hr8, hsub]; omega
  · rw [hz]
    change (0#64 - (rsp0 - BitVec.ofNat 64 k)).toNat ≤ 120
    rw [BitVec.toNat_sub, hsub]
    have : (0#64 : Val).toNat = 0 := rfl
    rw [this]
    rw [show 2 ^ 64 - (rsp0.toNat - k) + 0 = 8 + k by omega,
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem not_stack_of_readable {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hstackApart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    {base : Nat} (hr : ∀ q, Within base 8 q → spec.readable m a q) :
    ∀ q, Within base 8 q → ¬stack e q :=
  fun q hq hst => (hstackApart q hst).2.1 (hr q hq)

private theorem not_stack_of_writable {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hstackApart : ∀ q, stack e q → ¬code e q ∧ ¬spec.readable m a q ∧ ¬spec.writable m a q)
    {base : Nat} (hw : ∀ q, Within base 8 q → spec.writable m a q) :
    ∀ q, Within base 8 q → ¬stack e q :=
  fun q hq hst => (hstackApart q hst).2.2 (hw q hq)

private theorem readSize_q_eq_ofNat_u64At_within (mem mem0 : Mem) (m : Lantern.Reference.Memory)
    (a : Nat) (hfit : Fits a 8) (hm0 : ∀ p, mem0.read p = m p)
    (hmem : ∀ q, Within a 8 q → mem.read q = m q) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  have hcongr : mem.readSize .q (addr a) = mem0.readSize .q (addr a) := by
    apply readSize_q_congr
    intro j hj
    rw [hmem _ (within_of_add hfit hj), hm0]
  rw [hcongr]
  exact readSize_q_eq_ofNat_u64At mem0 m a hm0 hfit

private theorem eval_prol_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = 178) (heo : e.entryOffset = 0) (hbound : e.bound = 120)
    (cBase disp : Val)
    (hCalleeAuth : ∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem)
    (hloadCallee : cBytesLoaded cBase e.cpu.mem) :
    let rsp0 := e.cpu.regs.get .rsp
    let rspBase := rsp0 - 104#64
    ∃ s16 trP,
      Run (combinedFetch a.preset disp e.base cBase) e.cpu trP s16 ∧
      trP.length = 16 ∧
      s16.ms = none ∧
      s16.rip = e.base + 0x38#64 ∧
      s16.flags.df = false ∧
      Cc.eval .b s16.flags = decide (listSize m a.out < 24 + 8 * validatorsCount m a) ∧
      s16.regs.get .rsp = rspBase ∧
      s16.regs.get .rbx = addr a.state ∧
      s16.regs.get .rbp = addr a.epoch ∧
      s16.regs.get .r12 = addr a.out ∧
      s16.regs.get .r13 = addr (validatorAddr m a 0) ∧
      s16.regs.get .rcx = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) ∧
      s16.mem.readSize .q rspBase = BitVec.ofNat 64 (validatorsCount m a) ∧
      s16.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx ∧
      s16.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp ∧
      s16.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 ∧
      s16.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 ∧
      s16.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 ∧
      s16.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 ∧
      s16.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 ∧
      bytesLoaded (linkedBytes a.preset disp) e.base s16.mem ∧
      cBytesLoaded cBase s16.mem ∧
      (∀ q, ¬stack e q → s16.mem.read q = m q) ∧
      (∀ x ∈ observe e.cpu (trP.map Prod.snd),
        isCall x.2 = false ∧ isReturn x.2 = false ∧
        (rsp0 + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe e.cpu (trP.map Prod.snd)) =
        (addr8 (a.state + validatorsCountOffset a.preset) ++
         addr8 (a.state + validatorsOffset a.preset) ++
         addr8 a.out).filter (pubFilter e) ∧
      dataBytes e true (observe e.cpu (trP.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  let rspBase := rsp0 - 104#64
  have hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hlive0 : e.cpu.ms = none := hadm.live
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heo]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state :=
    hadm.argValues 0 (by simp [argsList, GetActiveValidatorIndices.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.epoch :=
    hadm.argValues 1 (by simp [argsList, GetActiveValidatorIndices.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out :=
    hadm.argValues 2 (by simp [argsList, GetActiveValidatorIndices.argsList])
  have hmem0 : ∀ q, ¬stack e q → e.cpu.mem.read q = m q := fun q _ => hadm.memory q
  -- Step 0: push rbx (0x00, 1B)
  have hf0 : combinedFetch a.preset disp e.base cBase e.cpu = some i00 :=
    caller_fetch_of_loaded a.preset disp e.base cBase e.cpu 0 i00 hloadCaller hpc0 rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have hs1_st := step_push_reg_q e.cpu .rbx 1 hlive0
  rw [← hs1] at hs1_st
  have hSlot104 := stack_slot_read_eq_8 hbound hsfits (off := 104) (by decide)
  have hMem1 : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem ∧ cBytesLoaded cBase s1.mem ∧
      (∀ q, ¬stack e q → s1.mem.read q = m q) := by
    rw [hs1_st.2.1, show rsp0 - 8#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 104)).toNat from
      hSlot104.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      e.cpu.mem hloadCaller hloadCallee _ hSlot104.2.1 hSlot104.2.2 (e.cpu.regs.get .rbx)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hmem0 q hq]⟩
  have hRsp1 : s1.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 104 112 (by decide) (by decide) (Or.inl (by decide))
      e.cpu.mem (e.cpu.regs.get .rbx)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs1_st.2.1, show rsp0 - 8#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 104)).toNat from
      hSlot104.1.symm]
    exact hd
  have hRbxSlot1 : s1.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs1_st.2.1, show rsp0 - 8#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 104)).toNat from
      hSlot104.1.symm]
    exact readSize_q_writeN_same _ _ _ hSlot104.2.1
  -- Step 1: push rbp (0x01, 1B)
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 1 := by
    rw [hs1_st.2.2.1, hpc0, BitVec.add_assoc]; rfl
  have hf1 : combinedFetch a.preset disp e.base cBase s1 = some i01 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s1 1 i01 hMem1.1 hs1_rip rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i01 s1 := ⟨_, rfl⟩
  have hs2_st := step_push_reg_q s1 .rbp 1 hs1_st.1
  rw [← hs2] at hs2_st
  have hSlot96 := stack_slot_read_eq_8 hbound hsfits (off := 96) (by decide)
  have hs1_rsp_16 : s1.regs.get .rsp - 8#64 = rsp0 - 16#64 := by
    rw [hs1_st.2.2.2.2.1, BitVec.sub_sub]; rfl
  have hMem2 : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem ∧ cBytesLoaded cBase s2.mem ∧
      (∀ q, ¬stack e q → s2.mem.read q = m q) := by
    rw [hs2_st.2.1, hs1_rsp_16, show rsp0 - 16#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 96)).toNat from
      hSlot96.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s1.mem hMem1.1 hMem1.2.1 _ hSlot96.2.1 hSlot96.2.2 (s1.regs.get .rbp)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem1.2.2 q hq]⟩
  have hRsp2 : s2.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 96 112 (by decide) (by decide) (Or.inl (by decide))
      s1.mem (s1.regs.get .rbp)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs2_st.2.1, hs1_rsp_16, show rsp0 - 16#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 96)).toNat from
      hSlot96.1.symm, hd, hRsp1]
  have hRbxSlot2 : s2.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs2_st.2.1, hs1_rsp_16, show rsp0 - 16#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 96)).toNat from
      hSlot96.1.symm, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 96 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot1]
  have hRbpSlot2 : s2.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs2_st.2.1, hs1_rsp_16, show rsp0 - 16#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 96)).toNat from
      hSlot96.1.symm, hs1_st.2.2.2.2.2 .rbp (by decide)]
    exact readSize_q_writeN_same _ _ _ hSlot96.2.1
  -- Step 2: push r12 (0x02, 2B)
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 2 := by
    rw [hs2_st.2.2.1, hs1_rip, BitVec.add_assoc]; rfl
  have hf2 : combinedFetch a.preset disp e.base cBase s2 = some i02 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s2 2 i02 hMem2.1 hs2_rip rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i02 s2 := ⟨_, rfl⟩
  have hs3_st := step_push_reg_q s2 .r12 2 hs2_st.1
  rw [← hs3] at hs3_st
  have hSlot88 := stack_slot_read_eq_8 hbound hsfits (off := 88) (by decide)
  have hs2_rsp_24 : s2.regs.get .rsp - 8#64 = rsp0 - 24#64 := by
    rw [hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub]; rfl
  have hMem3 : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem ∧ cBytesLoaded cBase s3.mem ∧
      (∀ q, ¬stack e q → s3.mem.read q = m q) := by
    rw [hs3_st.2.1, hs2_rsp_24, show rsp0 - 24#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 88)).toNat from
      hSlot88.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s2.mem hMem2.1 hMem2.2.1 _ hSlot88.2.1 hSlot88.2.2 (s2.regs.get .r12)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem2.2.2 q hq]⟩
  have hRsp3 : s3.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 88 112 (by decide) (by decide) (Or.inl (by decide))
      s2.mem (s2.regs.get .r12)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs3_st.2.1, hs2_rsp_24, show rsp0 - 24#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 88)).toNat from
      hSlot88.1.symm, hd, hRsp2]
  have hRbxSlot3 : s3.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs3_st.2.1, hs2_rsp_24, show rsp0 - 24#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 88)).toNat from
      hSlot88.1.symm, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 88 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot2]
  have hRbpSlot3 : s3.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs3_st.2.1, hs2_rsp_24, show rsp0 - 24#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 88)).toNat from
      hSlot88.1.symm, show rsp0 - 16#64 = rsp0 - BitVec.ofNat 64 (112 - 96) from rfl]
    rw [stack_slot_disjoint hsfits 88 96 (by decide) (by decide) (Or.inl (by decide)), hRbpSlot2]
  have hR12Slot3 : s3.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs3_st.2.1, hs2_rsp_24, show rsp0 - 24#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 88)).toNat from
      hSlot88.1.symm, hs2_st.2.2.2.2.2 .r12 (by decide), hs1_st.2.2.2.2.2 .r12 (by decide)]
    exact readSize_q_writeN_same _ _ _ hSlot88.2.1
  -- Step 3: push r13 (0x04, 2B)
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 4 := by
    rw [hs3_st.2.2.1, hs2_rip, BitVec.add_assoc]; rfl
  have hf3 : combinedFetch a.preset disp e.base cBase s3 = some i04 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s3 4 i04 hMem3.1 hs3_rip rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i04 s3 := ⟨_, rfl⟩
  have hs4_st := step_push_reg_q s3 .r13 2 hs3_st.1
  rw [← hs4] at hs4_st
  have hSlot80 := stack_slot_read_eq_8 hbound hsfits (off := 80) (by decide)
  have hs3_rsp_32 : s3.regs.get .rsp - 8#64 = rsp0 - 32#64 := by
    rw [hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]; rfl
  have hMem4 : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem ∧ cBytesLoaded cBase s4.mem ∧
      (∀ q, ¬stack e q → s4.mem.read q = m q) := by
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s3.mem hMem3.1 hMem3.2.1 _ hSlot80.2.1 hSlot80.2.2 (s3.regs.get .r13)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem3.2.2 q hq]⟩
  have hRsp4 : s4.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 80 112 (by decide) (by decide) (Or.inl (by decide))
      s3.mem (s3.regs.get .r13)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm, hd, hRsp3]
  have hRbxSlot4 : s4.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 80 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot3]
  have hRbpSlot4 : s4.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm, show rsp0 - 16#64 = rsp0 - BitVec.ofNat 64 (112 - 96) from rfl]
    rw [stack_slot_disjoint hsfits 80 96 (by decide) (by decide) (Or.inl (by decide)), hRbpSlot3]
  have hR12Slot4 : s4.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm, show rsp0 - 24#64 = rsp0 - BitVec.ofNat 64 (112 - 88) from rfl]
    rw [stack_slot_disjoint hsfits 80 88 (by decide) (by decide) (Or.inl (by decide)), hR12Slot3]
  have hR13Slot4 : s4.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs4_st.2.1, hs3_rsp_32, show rsp0 - 32#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 80)).toNat from
      hSlot80.1.symm, hs3_st.2.2.2.2.2 .r13 (by decide), hs2_st.2.2.2.2.2 .r13 (by decide),
      hs1_st.2.2.2.2.2 .r13 (by decide)]
    exact readSize_q_writeN_same _ _ _ hSlot80.2.1
  -- Step 4: push r14 (0x06, 2B)
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 6 := by
    rw [hs4_st.2.2.1, hs3_rip, BitVec.add_assoc]; rfl
  have hf4 : combinedFetch a.preset disp e.base cBase s4 = some i06 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s4 6 i06 hMem4.1 hs4_rip rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i06 s4 := ⟨_, rfl⟩
  have hs5_st := step_push_reg_q s4 .r14 2 hs4_st.1
  rw [← hs5] at hs5_st
  have hSlot72 := stack_slot_read_eq_8 hbound hsfits (off := 72) (by decide)
  have hs4_rsp_40 : s4.regs.get .rsp - 8#64 = rsp0 - 40#64 := by
    rw [hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1,
      BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]; rfl
  have hMem5 : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem ∧ cBytesLoaded cBase s5.mem ∧
      (∀ q, ¬stack e q → s5.mem.read q = m q) := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s4.mem hMem4.1 hMem4.2.1 _ hSlot72.2.1 hSlot72.2.2 (s4.regs.get .r14)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem4.2.2 q hq]⟩
  have hRsp5 : s5.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 72 112 (by decide) (by decide) (Or.inl (by decide))
      s4.mem (s4.regs.get .r14)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, hd, hRsp4]
  have hRbxSlot5 : s5.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 72 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot4]
  have hRbpSlot5 : s5.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, show rsp0 - 16#64 = rsp0 - BitVec.ofNat 64 (112 - 96) from rfl]
    rw [stack_slot_disjoint hsfits 72 96 (by decide) (by decide) (Or.inl (by decide)), hRbpSlot4]
  have hR12Slot5 : s5.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, show rsp0 - 24#64 = rsp0 - BitVec.ofNat 64 (112 - 88) from rfl]
    rw [stack_slot_disjoint hsfits 72 88 (by decide) (by decide) (Or.inl (by decide)), hR12Slot4]
  have hR13Slot5 : s5.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, show rsp0 - 32#64 = rsp0 - BitVec.ofNat 64 (112 - 80) from rfl]
    rw [stack_slot_disjoint hsfits 72 80 (by decide) (by decide) (Or.inl (by decide)), hR13Slot4]
  have hR14Slot5 : s5.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs5_st.2.1, hs4_rsp_40, show rsp0 - 40#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 72)).toNat from
      hSlot72.1.symm, hs4_st.2.2.2.2.2 .r14 (by decide), hs3_st.2.2.2.2.2 .r14 (by decide),
      hs2_st.2.2.2.2.2 .r14 (by decide), hs1_st.2.2.2.2.2 .r14 (by decide)]
    exact readSize_q_writeN_same _ _ _ hSlot72.2.1
  -- Step 5: push r15 (0x08, 2B)
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hs5_st.2.2.1, hs4_rip, BitVec.add_assoc]; rfl
  have hf5 : combinedFetch a.preset disp e.base cBase s5 = some i08 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s5 8 i08 hMem5.1 hs5_rip rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i08 s5 := ⟨_, rfl⟩
  have hs6_st := step_push_reg_q s5 .r15 2 hs5_st.1
  rw [← hs6] at hs6_st
  have hSlot64 := stack_slot_read_eq_8 hbound hsfits (off := 64) (by decide)
  have hs5_rsp_48 : s5.regs.get .rsp - 8#64 = rsp0 - 48#64 := by
    rw [hs5_st.2.2.2.2.1, hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1,
      hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]; rfl
  have hMem6 : bytesLoaded (linkedBytes a.preset disp) e.base s6.mem ∧ cBytesLoaded cBase s6.mem ∧
      (∀ q, ¬stack e q → s6.mem.read q = m q) := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s5.mem hMem5.1 hMem5.2.1 _ hSlot64.2.1 hSlot64.2.2 (s5.regs.get .r15)
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem5.2.2 q hq]⟩
  have hRsp6 : s6.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 64 112 (by decide) (by decide) (Or.inl (by decide))
      s5.mem (s5.regs.get .r15)
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, hd, hRsp5]
  have hRbxSlot6 : s6.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 64 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot5]
  have hRbpSlot6 : s6.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, show rsp0 - 16#64 = rsp0 - BitVec.ofNat 64 (112 - 96) from rfl]
    rw [stack_slot_disjoint hsfits 64 96 (by decide) (by decide) (Or.inl (by decide)), hRbpSlot5]
  have hR12Slot6 : s6.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, show rsp0 - 24#64 = rsp0 - BitVec.ofNat 64 (112 - 88) from rfl]
    rw [stack_slot_disjoint hsfits 64 88 (by decide) (by decide) (Or.inl (by decide)), hR12Slot5]
  have hR13Slot6 : s6.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, show rsp0 - 32#64 = rsp0 - BitVec.ofNat 64 (112 - 80) from rfl]
    rw [stack_slot_disjoint hsfits 64 80 (by decide) (by decide) (Or.inl (by decide)), hR13Slot5]
  have hR14Slot6 : s6.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, show rsp0 - 40#64 = rsp0 - BitVec.ofNat 64 (112 - 72) from rfl]
    rw [stack_slot_disjoint hsfits 64 72 (by decide) (by decide) (Or.inl (by decide)), hR14Slot5]
  have hR15Slot6 : s6.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 := by
    rw [hs6_st.2.1, hs5_rsp_48, show rsp0 - 48#64 = addr (rsp0 - BitVec.ofNat 64 (112 - 64)).toNat from
      hSlot64.1.symm, hs5_st.2.2.2.2.2 .r15 (by decide), hs4_st.2.2.2.2.2 .r15 (by decide),
      hs3_st.2.2.2.2.2 .r15 (by decide), hs2_st.2.2.2.2.2 .r15 (by decide), hs1_st.2.2.2.2.2 .r15 (by decide)]
    exact readSize_q_writeN_same _ _ _ hSlot64.2.1
  -- Step 6: sub $56, rsp (0x0a, 4B)
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 10 := by
    rw [hs6_st.2.2.1, hs5_rip, BitVec.add_assoc]; rfl
  have hf6 : combinedFetch a.preset disp e.base cBase s6 = some i0a :=
    caller_fetch_of_loaded a.preset disp e.base cBase s6 10 i0a hMem6.1 hs6_rip rfl (by decide)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i0a s6 := ⟨_, rfl⟩
  have hs7_st := step_sub_reg_imm_q s6 .rsp 56#64 4 hs6_st.1
  rw [← hs7] at hs7_st
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 14 := by
    rw [hs7_st.2.2.1, hs6_rip, BitVec.add_assoc]; rfl
  have hs7_rsp : s7.regs.get .rsp = rspBase := by
    rw [hs7_st.2.2.2.2.1, hs6_st.2.2.2.2.1, hs5_rsp_48, BitVec.sub_sub]; rfl
  have hs7_rdi : s7.regs.get .rdi = addr a.state := by
    rw [hs7_st.2.2.2.2.2 .rdi (by decide), hs6_st.2.2.2.2.2 .rdi (by decide),
      hs5_st.2.2.2.2.2 .rdi (by decide), hs4_st.2.2.2.2.2 .rdi (by decide),
      hs3_st.2.2.2.2.2 .rdi (by decide), hs2_st.2.2.2.2.2 .rdi (by decide),
      hs1_st.2.2.2.2.2 .rdi (by decide), hrdi0]
  have hs7_rsi : s7.regs.get .rsi = addr a.epoch := by
    rw [hs7_st.2.2.2.2.2 .rsi (by decide), hs6_st.2.2.2.2.2 .rsi (by decide),
      hs5_st.2.2.2.2.2 .rsi (by decide), hs4_st.2.2.2.2.2 .rsi (by decide),
      hs3_st.2.2.2.2.2 .rsi (by decide), hs2_st.2.2.2.2.2 .rsi (by decide),
      hs1_st.2.2.2.2.2 .rsi (by decide), hrsi0]
  have hs7_rdx : s7.regs.get .rdx = addr a.out := by
    rw [hs7_st.2.2.2.2.2 .rdx (by decide), hs6_st.2.2.2.2.2 .rdx (by decide),
      hs5_st.2.2.2.2.2 .rdx (by decide), hs4_st.2.2.2.2.2 .rdx (by decide),
      hs3_st.2.2.2.2.2 .rdx (by decide), hs2_st.2.2.2.2.2 .rdx (by decide),
      hs1_st.2.2.2.2.2 .rdx (by decide), hrdx0]
  -- Step 7: mov rdi, rbx (0x0e, 3B)
  have hf7 : combinedFetch a.preset disp e.base cBase s7 = some i0e :=
    caller_fetch_of_loaded a.preset disp e.base cBase s7 14 i0e (by rw [hs7_st.2.1]; exact hMem6.1) hs7_rip rfl (by decide)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i0e s7 := ⟨_, rfl⟩
  have hs8_st := step_mov_reg_reg_q s7 .rbx .rdi 3 hs7_st.1
  rw [← hs8] at hs8_st
  have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 17 := by
    rw [hs8_st.2.2.1, hs7_rip, BitVec.add_assoc]; rfl
  have hs8_rbx : s8.regs.get .rbx = addr a.state := by rw [hs8_st.2.2.2.2.1, hs7_rdi]
  -- Step 8: mov rsi, rbp (0x11, 3B)
  have hf8 : combinedFetch a.preset disp e.base cBase s8 = some i11 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s8 17 i11
      (by rw [hs8_st.2.1, hs7_st.2.1]; exact hMem6.1) hs8_rip rfl (by decide)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = X86.step i11 s8 := ⟨_, rfl⟩
  have hs9_st := step_mov_reg_reg_q s8 .rbp .rsi 3 hs8_st.1
  rw [← hs9] at hs9_st
  have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 20 := by
    rw [hs9_st.2.2.1, hs8_rip, BitVec.add_assoc]; rfl
  have hs9_rbp : s9.regs.get .rbp = addr a.epoch := by
    rw [hs9_st.2.2.2.2.1, hs8_st.2.2.2.2.2 .rsi (by decide), hs7_rsi]
  -- Step 9: mov rdx, r12 (0x14, 3B)
  have hf9 : combinedFetch a.preset disp e.base cBase s9 = some i14 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s9 20 i14
      (by rw [hs9_st.2.1, hs8_st.2.1, hs7_st.2.1]; exact hMem6.1) hs9_rip rfl (by decide)
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = X86.step i14 s9 := ⟨_, rfl⟩
  have hs10_st := step_mov_reg_reg_q s9 .r12 .rdx 3 hs9_st.1
  rw [← hs10] at hs10_st
  have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 23 := by
    rw [hs10_st.2.2.1, hs9_rip, BitVec.add_assoc]; rfl
  have hs10_mem : s10.mem = s6.mem := by rw [hs10_st.2.1, hs9_st.2.1, hs8_st.2.1, hs7_st.2.1]
  have hs10_rbx : s10.regs.get .rbx = addr a.state := by
    rw [hs10_st.2.2.2.2.2 .rbx (by decide), hs9_st.2.2.2.2.2 .rbx (by decide), hs8_rbx]
  have hs10_rbp : s10.regs.get .rbp = addr a.epoch := by
    rw [hs10_st.2.2.2.2.2 .rbp (by decide), hs9_rbp]
  have hs10_r12 : s10.regs.get .r12 = addr a.out := by
    rw [hs10_st.2.2.2.2.1, hs9_st.2.2.2.2.2 .rdx (by decide), hs8_st.2.2.2.2.2 .rdx (by decide), hs7_rdx]
  have hs10_rsp : s10.regs.get .rsp = rspBase := by
    rw [hs10_st.2.2.2.2.2 .rsp (by decide), hs9_st.2.2.2.2.2 .rsp (by decide),
      hs8_st.2.2.2.2.2 .rsp (by decide), hs7_rsp]
  -- Step 10: mov validatorsCountOffset(rbx), rax (0x17, 7B)
  have hf10 : combinedFetch a.preset disp e.base cBase s10 = some (i17 a.preset) :=
    caller_fetch_of_loaded a.preset disp e.base cBase s10 23 (i17 a.preset)
      (by rw [hs10_mem]; exact hMem6.1) hs10_rip (by simp [instrAt]) (by simp [i17])
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = X86.step (i17 a.preset) s10 := ⟨_, rfl⟩
  have hs11' : s11 = X86.step ⟨.mov .q (.reg .rax false)
      (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) }), 7⟩ s10 := hs11
  have hs11_st := step_mov_reg_mem_q s10 .rax
    { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) } 7 hs10_st.1 rfl
  rw [← hs11'] at hs11_st
  have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 30 := by
    rw [hs11_st.2.2.1, hs10_rip, BitVec.add_assoc]; rfl
  have hvc_le : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hvc_fit : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    have hst_fit := hent.2.1
    unfold Fits at hst_fit ⊢
    omega
  have hvc_ns : ∀ q, Within (a.state + validatorsCountOffset a.preset) 8 q → ¬stack e q := by
    apply not_stack_of_readable hadm.stackApart
    intro q hq
    left
    unfold Within at hq ⊢
    omega
  have hEa10 : ({ base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) } : Ea).addr
      s10 (s10.rip + BitVec.ofNat 64 7) = addr (a.state + validatorsCountOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs10_rbx, addr, ← BitVec.ofNat_add]
  have hs11_rax : s11.regs.get .rax = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs11_st.2.2.2.2.1, hEa10, hs10_mem]
    exact readSize_q_eq_ofNat_u64At_within s6.mem e.cpu.mem m _ hvc_fit hadm.memory
      (fun q hq => hMem6.2.2 q (hvc_ns q hq))
  -- Step 11: mov validatorsOffset(rbx), r13 (0x1e, 7B)
  have hs11_mem : s11.mem = s6.mem := by rw [hs11_st.2.1, hs10_mem]
  have hs11_rbx : s11.regs.get .rbx = addr a.state := by
    rw [hs11_st.2.2.2.2.2 .rbx (by decide), hs10_rbx]
  have hs11_rbp : s11.regs.get .rbp = addr a.epoch := by
    rw [hs11_st.2.2.2.2.2 .rbp (by decide), hs10_rbp]
  have hs11_r12 : s11.regs.get .r12 = addr a.out := by
    rw [hs11_st.2.2.2.2.2 .r12 (by decide), hs10_r12]
  have hs11_rsp : s11.regs.get .rsp = rspBase := by
    rw [hs11_st.2.2.2.2.2 .rsp (by decide), hs10_rsp]
  have hf11 : combinedFetch a.preset disp e.base cBase s11 = some (i1e a.preset) :=
    caller_fetch_of_loaded a.preset disp e.base cBase s11 30 (i1e a.preset)
      (by rw [hs11_mem]; exact hMem6.1) hs11_rip (by simp [instrAt]) (by simp [i1e])
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = X86.step (i1e a.preset) s11 := ⟨_, rfl⟩
  have hs12' : s12 = X86.step ⟨.mov .q (.reg .r13 false)
      (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset a.preset) }), 7⟩ s11 := hs12
  have hs12_st := step_mov_reg_mem_q s11 .r13
    { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset a.preset) } 7 hs11_st.1 rfl
  rw [← hs12'] at hs12_st
  have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 37 := by
    rw [hs12_st.2.2.1, hs11_rip, BitVec.add_assoc]; rfl
  have hvo_le : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hvo_fit : Fits (a.state + validatorsOffset a.preset) 8 := by
    have hst_fit := hent.2.1
    unfold Fits at hst_fit ⊢
    omega
  have hvo_ns : ∀ q, Within (a.state + validatorsOffset a.preset) 8 q → ¬stack e q := by
    apply not_stack_of_readable hadm.stackApart
    intro q hq
    left
    unfold Within at hq ⊢
    omega
  have hEa11 : ({ base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset a.preset) } : Ea).addr
      s11 (s11.rip + BitVec.ofNat 64 7) = addr (a.state + validatorsOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs11_rbx, addr, ← BitVec.ofNat_add]
  have hs12_r13 : s12.regs.get .r13 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs12_st.2.2.2.2.1, hEa11, hs11_mem]
    exact readSize_q_eq_ofNat_u64At_within s6.mem e.cpu.mem m _ hvo_fit hadm.memory
      (fun q hq => hMem6.2.2 q (hvo_ns q hq))
  -- Step 12: add rbx, r13 (0x25, 3B)
  have hs12_mem : s12.mem = s6.mem := by rw [hs12_st.2.1, hs11_mem]
  have hs12_rbx : s12.regs.get .rbx = addr a.state := by
    rw [hs12_st.2.2.2.2.2 .rbx (by decide), hs11_rbx]
  have hs12_rbp : s12.regs.get .rbp = addr a.epoch := by
    rw [hs12_st.2.2.2.2.2 .rbp (by decide), hs11_rbp]
  have hs12_r12 : s12.regs.get .r12 = addr a.out := by
    rw [hs12_st.2.2.2.2.2 .r12 (by decide), hs11_r12]
  have hs12_rsp : s12.regs.get .rsp = rspBase := by
    rw [hs12_st.2.2.2.2.2 .rsp (by decide), hs11_rsp]
  have hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs12_st.2.2.2.2.2 .rax (by decide), hs11_rax]
  have hf12 : combinedFetch a.preset disp e.base cBase s12 = some i25 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s12 37 i25
      (by rw [hs12_mem]; exact hMem6.1) hs12_rip rfl (by decide)
  obtain ⟨s13, hs13⟩ : ∃ s13, s13 = X86.step i25 s12 := ⟨_, rfl⟩
  have hs13_st := step_add_reg_reg_q s12 .r13 .rbx 3 hs12_st.1
  rw [← hs13] at hs13_st
  have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 40 := by
    rw [hs13_st.2.2.1, hs12_rip, BitVec.add_assoc]; rfl
  have hs13_df : s13.flags.df = false := by
    rw [hs13_st.2.2.2.1, hs12_st.2.2.2.1, hs11_st.2.2.2.1, hs10_st.2.2.2.1,
      hs9_st.2.2.2.1, hs8_st.2.2.2.1, hs7_st.2.2.2.1, hs6_st.2.2.2.1,
      hs5_st.2.2.2.1, hs4_st.2.2.2.1, hs3_st.2.2.2.1, hs2_st.2.2.2.1,
      hs1_st.2.2.2.1, hdf0]
  have hs13_r13 : s13.regs.get .r13 = addr (validatorAddr m a 0) := by
    rw [hs13_st.2.2.2.2.1, hs12_r13, hs12_rbx]
    simp [validatorAddr, validatorAddrAt, validatorsPartOffset, addr, ← BitVec.ofNat_add, Nat.add_comm]
  -- Step 13: mov rax, (rsp) (0x28, 4B)
  have hs13_mem : s13.mem = s6.mem := by rw [hs13_st.2.1, hs12_mem]
  have hs13_rbx : s13.regs.get .rbx = addr a.state := by
    rw [hs13_st.2.2.2.2.2 .rbx (by decide), hs12_rbx]
  have hs13_rbp : s13.regs.get .rbp = addr a.epoch := by
    rw [hs13_st.2.2.2.2.2 .rbp (by decide), hs12_rbp]
  have hs13_r12 : s13.regs.get .r12 = addr a.out := by
    rw [hs13_st.2.2.2.2.2 .r12 (by decide), hs12_r12]
  have hs13_rsp : s13.regs.get .rsp = rspBase := by
    rw [hs13_st.2.2.2.2.2 .rsp (by decide), hs12_rsp]
  have hs13_rax : s13.regs.get .rax = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs13_st.2.2.2.2.2 .rax (by decide), hs12_rax]
  have hf13 : combinedFetch a.preset disp e.base cBase s13 = some i28 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s13 40 i28
      (by rw [hs13_mem]; exact hMem6.1) hs13_rip rfl (by decide)
  obtain ⟨s14, hs14⟩ : ∃ s14, s14 = X86.step i28 s13 := ⟨_, rfl⟩
  have hs14_st := step_mov_mem_reg_q s13 { base := some .rsp } .rax 4 hs13_st.1 rfl
  rw [← hs14] at hs14_st
  have hs14_rip : s14.rip = e.base + BitVec.ofNat 64 44 := by
    rw [hs14_st.2.2.1, hs13_rip, BitVec.add_assoc]; rfl
  have hSlot8 := stack_slot_read_eq_8 hbound hsfits (off := 8) (by decide)
  have hEa13 : ({ base := some .rsp } : Ea).addr s13 (s13.rip + BitVec.ofNat 64 4) = rspBase := by
    simp [Ea.addr, Ea.offset, hs13_rsp]
  have hs14_mem_eq : s14.mem = s6.mem.writeN (addr (rsp0 - BitVec.ofNat 64 (112 - 8)).toNat)
      (BitVec.ofNat 64 (validatorsCount m a)) 8 := by
    rw [hs14_st.2.1, hEa13, hs13_mem, hs13_rax,
      show rspBase = addr (rsp0 - BitVec.ofNat 64 (112 - 8)).toNat from hSlot8.1.symm]
  have hMem14 : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem ∧ cBytesLoaded cBase s14.mem ∧
      (∀ q, ¬stack e q → s14.mem.read q = m q) := by
    rw [hs14_mem_eq]
    have hw := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm
      s6.mem hMem6.1 hMem6.2.1 _ hSlot8.2.1 hSlot8.2.2 (BitVec.ofNat 64 (validatorsCount m a))
    exact ⟨hw.1, hw.2.1, fun q hq => by rw [hw.2.2 q hq, hMem6.2.2 q hq]⟩
  have hCount14 : s14.mem.readSize .q rspBase = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs14_mem_eq, show rspBase = addr (rsp0 - BitVec.ofNat 64 (112 - 8)).toNat from hSlot8.1.symm]
    exact readSize_q_writeN_same _ _ _ hSlot8.2.1
  have hRsp14 : s14.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have hd := stack_slot_disjoint hsfits 8 112 (by decide) (by decide) (Or.inl (by decide))
      s6.mem (BitVec.ofNat 64 (validatorsCount m a))
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) = rsp0 from by simp [rsp0]] at hd
    rw [hs14_mem_eq, hd, hRsp6]
  have hRbx14 : s14.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs14_mem_eq, show rsp0 - 8#64 = rsp0 - BitVec.ofNat 64 (112 - 104) from rfl]
    rw [stack_slot_disjoint hsfits 8 104 (by decide) (by decide) (Or.inl (by decide)), hRbxSlot6]
  have hRbp14 : s14.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs14_mem_eq, show rsp0 - 16#64 = rsp0 - BitVec.ofNat 64 (112 - 96) from rfl]
    rw [stack_slot_disjoint hsfits 8 96 (by decide) (by decide) (Or.inl (by decide)), hRbpSlot6]
  have hR12_14 : s14.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs14_mem_eq, show rsp0 - 24#64 = rsp0 - BitVec.ofNat 64 (112 - 88) from rfl]
    rw [stack_slot_disjoint hsfits 8 88 (by decide) (by decide) (Or.inl (by decide)), hR12Slot6]
  have hR13_14 : s14.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs14_mem_eq, show rsp0 - 32#64 = rsp0 - BitVec.ofNat 64 (112 - 80) from rfl]
    rw [stack_slot_disjoint hsfits 8 80 (by decide) (by decide) (Or.inl (by decide)), hR13Slot6]
  have hR14_14 : s14.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs14_mem_eq, show rsp0 - 40#64 = rsp0 - BitVec.ofNat 64 (112 - 72) from rfl]
    rw [stack_slot_disjoint hsfits 8 72 (by decide) (by decide) (Or.inl (by decide)), hR14Slot6]
  have hR15_14 : s14.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 := by
    rw [hs14_mem_eq, show rsp0 - 48#64 = rsp0 - BitVec.ofNat 64 (112 - 64) from rfl]
    rw [stack_slot_disjoint hsfits 8 64 (by decide) (by decide) (Or.inl (by decide)), hR15Slot6]
  -- Step 14: lea 24(,rax,8), rcx (0x2c, 8B)
  have hf14 : combinedFetch a.preset disp e.base cBase s14 = some i2c :=
    caller_fetch_of_loaded a.preset disp e.base cBase s14 44 i2c hMem14.1 hs14_rip rfl (by decide)
  obtain ⟨s15, hs15⟩ : ∃ s15, s15 = X86.step i2c s14 := ⟨_, rfl⟩
  have hs15_eq := step_lea .q .rcx
    { base := none, index := some .rax, scale := .s8, disp := 24#64 }
    (s := s14) (len := 8) (by simp [Live, hs14_st.1]) rfl
  rw [← hs15] at hs15_eq
  have hs15_rip : s15.rip = e.base + BitVec.ofNat 64 52 := by
    rw [hs15_eq]; dsimp only; rw [hs14_rip, BitVec.add_assoc]; rfl
  have hs15_live : s15.ms = none := by rw [hs15_eq]; exact hs14_st.1
  have hs15_mem : s15.mem = s14.mem := by rw [hs15_eq]
  have hs15_df : s15.flags.df = false := by rw [hs15_eq, hs14_st.2.2.2.1]; exact hs13_df
  have hs15_rcx : s15.regs.get .rcx = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    rw [hs15_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q]
    have hsc : Scale.s8.toVal = 8#64 := rfl
    simp only [Ea.offset, hs14_st.2.2.2.2, hs13_rax, hsc,
      show (false = true) = False from by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hcnt := validatorsCount_lt_pow57 hent
    have h0 : (0 : Val).toNat = 0 := rfl
    have h8 : (8#64 : Val).toNat = 8 := rfl
    have h24 : (24#64 : Val).toNat = 24 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h0, h8, h24]
    rw [Nat.mod_eq_of_lt (by omega : validatorsCount m a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : validatorsCount m a * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0 + validatorsCount m a * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0 + validatorsCount m a * 8 + 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 24 + 8 * validatorsCount m a < 2 ^ 64)]
    omega
  have hs15_rsp : s15.regs.get .rsp = rspBase := by
    rw [hs15_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs14_st.2.2.2.2, hs13_rsp]
  have hs15_rbx : s15.regs.get .rbx = addr a.state := by
    rw [hs15_eq]; dsimp only; rw [regs_set_ne _ .rcx .rbx (by decide), hs14_st.2.2.2.2, hs13_rbx]
  have hs15_rbp : s15.regs.get .rbp = addr a.epoch := by
    rw [hs15_eq]; dsimp only; rw [regs_set_ne _ .rcx .rbp (by decide), hs14_st.2.2.2.2, hs13_rbp]
  have hs15_r12 : s15.regs.get .r12 = addr a.out := by
    rw [hs15_eq]; dsimp only; rw [regs_set_ne _ .rcx .r12 (by decide), hs14_st.2.2.2.2, hs13_r12]
  have hs15_r13 : s15.regs.get .r13 = addr (validatorAddr m a 0) := by
    rw [hs15_eq]; dsimp only; rw [regs_set_ne _ .rcx .r13 (by decide), hs14_st.2.2.2.2, hs13_r13]
  -- Step 15: cmp rcx, (r12) (0x34, 4B)
  have hf15 : combinedFetch a.preset disp e.base cBase s15 = some i34 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s15 52 i34 (by rw [hs15_mem]; exact hMem14.1) hs15_rip rfl (by decide)
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = X86.step i34 s15 := ⟨_, rfl⟩
  have hs16_st := step_cmp_mem_reg_q s15 { base := some .r12 } .rcx 4 hs15_live rfl
  rw [← hs16] at hs16_st
  have hs16_rip : s16.rip = e.base + 0x38#64 := by
    rw [hs16_st.2.2.1, hs15_rip, BitVec.add_assoc]; rfl
  have hout_fit : Fits a.out 8 := by
    have := hent.2.2.2.2.2.2.2.2.1
    have := hent.2.2.2.2.2.2.2.2.2.1
    unfold Fits at *; omega
  have hout_ns : ∀ q, Within a.out 8 q → ¬stack e q := by
    apply not_stack_of_readable hadm.stackApart
    intro q hq; exact Or.inr (Or.inr (Or.inr hq))
  have hEa15 : ({ base := some .r12 } : Ea).addr s15 (s15.rip + BitVec.ofNat 64 4) = addr a.out := by
    simp [Ea.addr, Ea.offset, hs15_r12]
  have hReadOut15 : s15.mem.readSize .q (addr a.out) = BitVec.ofNat 64 (listSize m a.out) := by
    rw [hs15_mem]
    exact readSize_q_eq_ofNat_u64At_within s14.mem e.cpu.mem m a.out hout_fit hadm.memory
      (fun q hq => hMem14.2.2 q (hout_ns q hq))
  have hs16_cc : Cc.eval .b s16.flags = decide (listSize m a.out < 24 + 8 * validatorsCount m a) := by
    rw [hs16_st.2.2.2.1, cc_b_sub_q, hEa15, hReadOut15, hs15_rcx]
    have hls : listSize m a.out < 2 ^ 64 := Mem.u64At_lt m a.out
    have hou := outReq_lt_2p64 hent
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hou]
  -- Build Run
  let trP : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i01), (s2.rip, i02), (s3.rip, i04), (s4.rip, i06), (s5.rip, i08),
     (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset),
     (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)]
  have hr15 : Run (combinedFetch a.preset disp e.base cBase) s15 [(s15.rip, i34)] s16 :=
    .step hs15_live hf15 (by rw [← hs16]; exact .nil s16)
  have hr14 : Run (combinedFetch a.preset disp e.base cBase) s14
      [(s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs14_st.1 hf14 (by rw [← hs15]; exact hr15)
  have hr13 : Run (combinedFetch a.preset disp e.base cBase) s13
      [(s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs13_st.1 hf13 (by rw [← hs14]; exact hr14)
  have hr12 : Run (combinedFetch a.preset disp e.base cBase) s12
      [(s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs12_st.1 hf12 (by rw [← hs13]; exact hr13)
  have hr11 : Run (combinedFetch a.preset disp e.base cBase) s11
      [(s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs11_st.1 hf11 (by rw [← hs12]; exact hr12)
  have hr10 : Run (combinedFetch a.preset disp e.base cBase) s10
      [(s10.rip, i17 a.preset), (s11.rip, i1e a.preset), (s12.rip, i25),
       (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs10_st.1 hf10 (by rw [← hs11]; exact hr11)
  have hr9 : Run (combinedFetch a.preset disp e.base cBase) s9
      [(s9.rip, i14), (s10.rip, i17 a.preset), (s11.rip, i1e a.preset), (s12.rip, i25),
       (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs9_st.1 hf9 (by rw [← hs10]; exact hr10)
  have hr8 : Run (combinedFetch a.preset disp e.base cBase) s8
      [(s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset), (s11.rip, i1e a.preset),
       (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs8_st.1 hf8 (by rw [← hs9]; exact hr9)
  have hr7 : Run (combinedFetch a.preset disp e.base cBase) s7
      [(s7.rip, i0e), (s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset),
       (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs7_st.1 hf7 (by rw [← hs8]; exact hr8)
  have hr6 : Run (combinedFetch a.preset disp e.base cBase) s6
      [(s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset),
       (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs6_st.1 hf6 (by rw [← hs7]; exact hr7)
  have hr5 : Run (combinedFetch a.preset disp e.base cBase) s5
      [(s5.rip, i08), (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14),
       (s10.rip, i17 a.preset), (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28),
       (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs5_st.1 hf5 (by rw [← hs6]; exact hr6)
  have hr4 : Run (combinedFetch a.preset disp e.base cBase) s4
      [(s4.rip, i06), (s5.rip, i08), (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14),
       (s10.rip, i17 a.preset), (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28),
       (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs4_st.1 hf4 (by rw [← hs5]; exact hr5)
  have hr3 : Run (combinedFetch a.preset disp e.base cBase) s3
      [(s3.rip, i04), (s4.rip, i06), (s5.rip, i08), (s6.rip, i0a), (s7.rip, i0e), (s8.rip, i11),
       (s9.rip, i14), (s10.rip, i17 a.preset), (s11.rip, i1e a.preset), (s12.rip, i25),
       (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs3_st.1 hf3 (by rw [← hs4]; exact hr4)
  have hr2 : Run (combinedFetch a.preset disp e.base cBase) s2
      [(s2.rip, i02), (s3.rip, i04), (s4.rip, i06), (s5.rip, i08), (s6.rip, i0a), (s7.rip, i0e),
       (s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset), (s11.rip, i1e a.preset),
       (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs2_st.1 hf2 (by rw [← hs3]; exact hr3)
  have hr1 : Run (combinedFetch a.preset disp e.base cBase) s1
      [(s1.rip, i01), (s2.rip, i02), (s3.rip, i04), (s4.rip, i06), (s5.rip, i08), (s6.rip, i0a),
       (s7.rip, i0e), (s8.rip, i11), (s9.rip, i14), (s10.rip, i17 a.preset),
       (s11.rip, i1e a.preset), (s12.rip, i25), (s13.rip, i28), (s14.rip, i2c), (s15.rip, i34)] s16 :=
    .step hs1_st.1 hf1 (by rw [← hs2]; exact hr2)
  have hr0 : Run (combinedFetch a.preset disp e.base cBase) e.cpu trP s16 :=
    .step hlive0 hf0 (by rw [← hs1]; exact hr1)
  have hobs : observe e.cpu (trP.map Prod.snd) =
      [(e.cpu, i00), (s1, i01), (s2, i02), (s3, i04), (s4, i06), (s5, i08), (s6, i0a),
       (s7, i0e), (s8, i11), (s9, i14), (s10, i17 a.preset), (s11, i1e a.preset),
       (s12, i25), (s13, i28), (s14, i2c), (s15, i34)] := by
    simp [trP, observe, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7, ← hs8, ← hs9, ← hs10,
      ← hs11, ← hs12, ← hs13, ← hs14, ← hs15]
  refine ⟨s16, trP, hr0, rfl, hs16_st.1, hs16_rip, hs16_st.2.2.2.1 ▸ hs15_df, hs16_cc,
    hs16_st.2.2.2.2 ▸ hs15_rsp, hs16_st.2.2.2.2 ▸ hs15_rbx, hs16_st.2.2.2.2 ▸ hs15_rbp,
    hs16_st.2.2.2.2 ▸ hs15_r12, hs16_st.2.2.2.2 ▸ hs15_r13, hs16_st.2.2.2.2 ▸ hs15_rcx,
    hs16_st.2.1 ▸ hs15_mem ▸ hCount14, hs16_st.2.1 ▸ hs15_mem ▸ hRbx14,
    hs16_st.2.1 ▸ hs15_mem ▸ hRbp14, hs16_st.2.1 ▸ hs15_mem ▸ hR12_14,
    hs16_st.2.1 ▸ hs15_mem ▸ hR13_14, hs16_st.2.1 ▸ hs15_mem ▸ hR14_14,
    hs16_st.2.1 ▸ hs15_mem ▸ hR15_14, hs16_st.2.1 ▸ hs15_mem ▸ hRsp14,
    hs16_st.2.1 ▸ hs15_mem ▸ hMem14.1, hs16_st.2.1 ▸ hs15_mem ▸ hMem14.2.1,
    hs16_st.2.1 ▸ hs15_mem ▸ hMem14.2.2, ?_, ?_, ?_⟩
  · rw [hobs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, by
        change (rsp0 + 8 - rsp0).toNat ≤ 120
        have h0 := stack_use_sub_le (e.cpu.regs.get .rsp) 0 hsfits (by decide)
        simpa using h0⟩
    · exact ⟨rfl, rfl, by rw [hs1_st.2.2.2.2.1]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 8 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 16 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 24 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 32 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs5_st.2.2.2.2.1, hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.1, hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.1, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 40 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs6_st.2.2.2.2.1, hs5_rsp_48]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 48 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs7_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs8_st.2.2.2.2.2 .rsp (by decide), hs7_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs9_st.2.2.2.2.2 .rsp (by decide), hs8_st.2.2.2.2.2 .rsp (by decide), hs7_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs10_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs11_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs12_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs13_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs14_st.2.2.2.2, hs13_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs15_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
  · rw [hobs]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    unfold pubFilter
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      List.filter_append, List.append_assoc, dataAccesses, operandAccess, Size.bytes,
      i00, i01, i02, i04, i06, i08, i0a, i0e, i11, i14, i17, i1e, i25, i28, i2c, i34,
      Ea.addr, Ea.offset, hAddZ, hs10_rbx, hs11_rbx, hs15_r12,
      show (false = true) = False from by decide,
      show addr a.state + BitVec.ofNat 64 (validatorsCountOffset a.preset) =
        addr (a.state + validatorsCountOffset a.preset) from by simp [addr, ← BitVec.ofNat_add],
      show addr a.state + BitVec.ofNat 64 (validatorsOffset a.preset) =
        addr (a.state + validatorsOffset a.preset) from by simp [addr, ← BitVec.ofNat_add],
      Option.getD_some, DataAccess.addresses,
      show (false == false) = true from rfl, show (true == false) = false from rfl,
      ↓reduceIte, addr8]
  · rw [hobs]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    have hF104 := stack_slot_filter_nil e hbound hsfits (off := 104) (by decide)
    have hF96  := stack_slot_filter_nil e hbound hsfits (off := 96)  (by decide)
    have hF88  := stack_slot_filter_nil e hbound hsfits (off := 88)  (by decide)
    have hF80  := stack_slot_filter_nil e hbound hsfits (off := 80)  (by decide)
    have hF72  := stack_slot_filter_nil e hbound hsfits (off := 72)  (by decide)
    have hF64  := stack_slot_filter_nil e hbound hsfits (off := 64)  (by decide)
    have hF8   := stack_slot_filter_nil e hbound hsfits (off := 8)   (by decide)
    have hAdd104 : e.cpu.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) := rfl
    have hAdd96  : s1.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) := hs1_rsp_16
    have hAdd88  : s2.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) := hs2_rsp_24
    have hAdd80  : s3.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) := hs3_rsp_32
    have hAdd72  : s4.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) := hs4_rsp_40
    have hAdd64  : s5.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) := hs5_rsp_48
    have hAdd8   : s13.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) := hs13_rsp
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      List.filter_append, dataAccesses, operandAccess, Size.bytes,
      i00, i01, i02, i04, i06, i08, i0a, i0e, i11, i14, i17, i1e, i25, i28, i2c, i34,
      Ea.addr, Ea.offset, hAddZ, hAdd104, hAdd96, hAdd88, hAdd80, hAdd72, hAdd64, hAdd8,
      show (false = true) = False from by decide,
      Option.getD_some, DataAccess.addresses,
      show (false == true) = false from rfl, show (true == true) = true from rfl,
      ↓reduceIte, hF104, hF96, hF88, hF80, hF72, hF64, hF8]


private theorem step_cmp_mem_imm_q (s : Cpu) (ea : Ea) (v : Val) (len : Nat) (hlive : s.ms = none)
    (hl : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.mem ea) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
      (Value.trunc .q v) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem ea) (.imm v), len⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
          (Value.trunc .q v) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
      Cpu.setFlags, Cpu.setRip, hl]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩


private theorem readSize_q_writeN_disjoint (mem : Mem) (a b : Nat) (v : Val)
    (hfitA : Fits a 8) (hfitB : Fits b 8)
    (hdisj : ∀ q, Within a 8 q → Within b 8 q → False) :
    (mem.writeN (addr a) v 8).readSize .q (addr b) = mem.readSize .q (addr b) := by
  apply readSize_q_congr
  intro j hj
  exact writeN_read_outside_within mem v 8 a hfitA _ (fun hw => hdisj _ hw (by simpa [addr_add_nat_val] using within_of_add hfitB hj))

private theorem eval_restore_ret (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120)
    (cBase disp : Val)
    (s0 : Cpu) (baseOff : Nat) (hbOff : baseOff = 143 ∨ baseOff = 163)
    (hs0_live : s0.ms = none) (hs0_df : s0.flags.df = false)
    (hs0_rip : s0.rip = e.base + BitVec.ofNat 64 baseOff)
    (hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs0_load : bytesLoaded (linkedBytes a.preset disp) e.base s0.mem)
    (hs0_rbx : s0.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hs0_rbp : s0.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hs0_r12 : s0.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hs0_r13 : s0.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hs0_r14 : s0.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hs0_r15 : s0.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hs0_ret : s0.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) :
    ∃ tr f,
      X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr f ∧
      tr.length = 8 ∧
      closes 0 tr = true ∧
      f.mem = s0.mem ∧
      f.regs.get .rax = s0.regs.get .rax ∧
      Returned e f ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd),
        isCall x.2 = false ∧ (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe s0 (tr.map Prod.snd)) = [] ∧
      dataBytes e true  (observe s0 (tr.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  let j0 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
  let j1 : Instr := ⟨.pop .q (.reg .r15 false), 2⟩
  let j2 : Instr := ⟨.pop .q (.reg .r14 false), 2⟩
  let j3 : Instr := ⟨.pop .q (.reg .r13 false), 2⟩
  let j4 : Instr := ⟨.pop .q (.reg .r12 false), 2⟩
  let j5 : Instr := ⟨.pop .q (.reg .rbp false), 1⟩
  let j6 : Instr := ⟨.pop .q (.reg .rbx false), 1⟩
  let j7 : Instr := ⟨.ret, 1⟩
  have hI0 : instrAt a.preset disp baseOff = some j0 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI1 : instrAt a.preset disp (baseOff + 4) = some j1 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI2 : instrAt a.preset disp (baseOff + 6) = some j2 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI3 : instrAt a.preset disp (baseOff + 8) = some j3 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI4 : instrAt a.preset disp (baseOff + 10) = some j4 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI5 : instrAt a.preset disp (baseOff + 12) = some j5 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI6 : instrAt a.preset disp (baseOff + 13) = some j6 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hI7 : instrAt a.preset disp (baseOff + 14) = some j7 := by
    rcases hbOff with rfl | rfl <;> rfl
  have hL0 : baseOff + 4 ≤ 178 := by omega
  have hL1 : (baseOff + 4) + 2 ≤ 178 := by omega
  have hL2 : (baseOff + 6) + 2 ≤ 178 := by omega
  have hL3 : (baseOff + 8) + 2 ≤ 178 := by omega
  have hL4 : (baseOff + 10) + 2 ≤ 178 := by omega
  have hL5 : (baseOff + 12) + 1 ≤ 178 := by omega
  have hL6 : (baseOff + 13) + 1 ≤ 178 := by omega
  have hL7 : (baseOff + 14) + 1 ≤ 178 := by omega
  -- Step 0: add $56, %rsp
  have hf0 : combinedFetch a.preset disp e.base cBase s0 = some j0 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s0 baseOff j0 hs0_load hs0_rip hI0 hL0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step j0 s0 := ⟨_, rfl⟩
  have hs1_st := step_add_reg_imm_q s0 .rsp 56#64 4 hs0_live
  rw [← hs1] at hs1_st
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 (baseOff + 4) := by
    rw [hs1_st.2.2.1, hs0_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 48#64 := by
    rw [hs1_st.2.2.2.2.1, hs0_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  -- Step 1: pop r15
  have hf1 : combinedFetch a.preset disp e.base cBase s1 = some j1 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s1 (baseOff + 4) j1 (by rw [hs1_st.2.1]; exact hs0_load) hs1_rip hI1 hL1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step j1 s1 := ⟨_, rfl⟩
  have hs2_st := step_pop_reg_q s1 .r15 2 hs1_st.1 (by decide)
  rw [← hs2] at hs2_st
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 (baseOff + 6) := by
    rw [hs2_st.2.2.1, hs1_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 40#64 := by
    rw [hs2_st.2.2.2.2.1, hs1_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs2_r15 : s2.regs.get .r15 = e.cpu.regs.get .r15 := by
    rw [hs2_st.2.2.2.2.2.1, hs1_rsp, hs1_st.2.1, hs0_r15]
  -- Step 2: pop r14
  have hf2 : combinedFetch a.preset disp e.base cBase s2 = some j2 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s2 (baseOff + 6) j2 (by rw [hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs2_rip hI2 hL2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step j2 s2 := ⟨_, rfl⟩
  have hs3_st := step_pop_reg_q s2 .r14 2 hs2_st.1 (by decide)
  rw [← hs3] at hs3_st
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 (baseOff + 8) := by
    rw [hs3_st.2.2.1, hs2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_rsp : s3.regs.get .rsp = rsp0 - 32#64 := by
    rw [hs3_st.2.2.2.2.1, hs2_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs3_r14 : s3.regs.get .r14 = e.cpu.regs.get .r14 := by
    rw [hs3_st.2.2.2.2.2.1, hs2_rsp, hs2_st.2.1, hs1_st.2.1, hs0_r14]
  -- Step 3: pop r13
  have hf3 : combinedFetch a.preset disp e.base cBase s3 = some j3 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s3 (baseOff + 8) j3 (by rw [hs3_st.2.1, hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs3_rip hI3 hL3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step j3 s3 := ⟨_, rfl⟩
  have hs4_st := step_pop_reg_q s3 .r13 2 hs3_st.1 (by decide)
  rw [← hs4] at hs4_st
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 (baseOff + 10) := by
    rw [hs4_st.2.2.1, hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_rsp : s4.regs.get .rsp = rsp0 - 24#64 := by
    rw [hs4_st.2.2.2.2.1, hs3_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs4_r13 : s4.regs.get .r13 = e.cpu.regs.get .r13 := by
    rw [hs4_st.2.2.2.2.2.1, hs3_rsp, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1, hs0_r13]
  -- Step 4: pop r12
  have hf4 : combinedFetch a.preset disp e.base cBase s4 = some j4 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s4 (baseOff + 10) j4 (by rw [hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs4_rip hI4 hL4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step j4 s4 := ⟨_, rfl⟩
  have hs5_st := step_pop_reg_q s4 .r12 2 hs4_st.1 (by decide)
  rw [← hs5] at hs5_st
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 (baseOff + 12) := by
    rw [hs5_st.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 16#64 := by
    rw [hs5_st.2.2.2.2.1, hs4_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs5_r12 : s5.regs.get .r12 = e.cpu.regs.get .r12 := by
    rw [hs5_st.2.2.2.2.2.1, hs4_rsp, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1, hs0_r12]
  -- Step 5: pop rbp
  have hf5 : combinedFetch a.preset disp e.base cBase s5 = some j5 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s5 (baseOff + 12) j5 (by rw [hs5_st.2.1, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs5_rip hI5 hL5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step j5 s5 := ⟨_, rfl⟩
  have hs6_st := step_pop_reg_q s5 .rbp 1 hs5_st.1 (by decide)
  rw [← hs6] at hs6_st
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 (baseOff + 13) := by
    rw [hs6_st.2.2.1, hs5_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 8#64 := by
    rw [hs6_st.2.2.2.2.1, hs5_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs6_rbp : s6.regs.get .rbp = e.cpu.regs.get .rbp := by
    rw [hs6_st.2.2.2.2.2.1, hs5_rsp, hs5_st.2.1, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1, hs0_rbp]
  -- Step 6: pop rbx
  have hf6 : combinedFetch a.preset disp e.base cBase s6 = some j6 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s6 (baseOff + 13) j6 (by rw [hs6_st.2.1, hs5_st.2.1, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs6_rip hI6 hL6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step j6 s6 := ⟨_, rfl⟩
  have hs7_st := step_pop_reg_q s6 .rbx 1 hs6_st.1 (by decide)
  rw [← hs7] at hs7_st
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 (baseOff + 14) := by
    rw [hs7_st.2.2.1, hs6_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_rsp : s7.regs.get .rsp = rsp0 := by
    rw [hs7_st.2.2.2.2.1, hs6_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs7_rbx : s7.regs.get .rbx = e.cpu.regs.get .rbx := by
    rw [hs7_st.2.2.2.2.2.1, hs6_rsp, hs6_st.2.1, hs5_st.2.1, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1, hs0_rbx]
  -- Step 7: ret
  have hs7_mem : s7.mem = s0.mem := by
    rw [hs7_st.2.1, hs6_st.2.1, hs5_st.2.1, hs4_st.2.1, hs3_st.2.1, hs2_st.2.1, hs1_st.2.1]
  have hf7 : combinedFetch a.preset disp e.base cBase s7 = some j7 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s7 (baseOff + 14) j7 (by rw [hs7_mem]; exact hs0_load) hs7_rip hI7 hL7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step j7 s7 := ⟨_, rfl⟩
  have hret_can : canonical (s7.readMem .q (s7.regs.get .rsp)) = true := by
    change canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true
    rw [hs7_mem, hs7_rsp, hs0_ret]
    exact hadm.returnCanonical
  have hs8_eq := X86.step_ret_taken (s := s7) (len := 1) (by simp [X86.Live, hs7_st.1]) hret_can
  rw [← hs8] at hs8_eq
  have hs8_df : s8.flags.df = false := by
    rw [hs8_eq]; dsimp only [X86.Cpu.setReg]
    rw [hs7_st.2.2.2.1, hs6_st.2.2.2.1, hs5_st.2.2.2.1, hs4_st.2.2.2.1, hs3_st.2.2.2.1, hs2_st.2.2.2.1, hs1_st.2.2.2.1, hs0_df]
  have hs8_mem : s8.mem = s0.mem := by
    rw [hs8_eq]; dsimp only [X86.Cpu.setReg]; exact hs7_mem
  have hs8_rax : s8.regs.get .rax = s0.regs.get .rax := by
    rw [hs8_eq]; dsimp only [X86.Cpu.setReg, Value.writeView_q]
    rw [regs_set_ne _ .rsp .rax (by decide), hs7_st.2.2.2.2.2.2 .rax (by decide) (by decide),
      hs6_st.2.2.2.2.2.2 .rax (by decide) (by decide), hs5_st.2.2.2.2.2.2 .rax (by decide) (by decide),
      hs4_st.2.2.2.2.2.2 .rax (by decide) (by decide), hs3_st.2.2.2.2.2.2 .rax (by decide) (by decide),
      hs2_st.2.2.2.2.2.2 .rax (by decide) (by decide), hs1_st.2.2.2.2.2 .rax (by decide)]
  have hs8_ret : Returned e s8 := by
    refine ⟨?_, ?_, ?_, hs8_df⟩
    · rw [hs8_eq]; dsimp only [X86.Cpu.setReg, X86.Cpu.readMem]
      rw [hs7_mem, hs7_rsp, hs0_ret]
    · rw [hs8_eq]; dsimp only [X86.Cpu.setReg, Value.writeView_q]
      simp only [show (false = true) = False from by decide, ↓reduceIte, regs_set_same, hs7_rsp]; rfl
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [hs8_eq]; dsimp only [X86.Cpu.setReg, Value.writeView_q]
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [regs_set_ne _ .rsp .rbx (by decide)]; exact hs7_rbx
      · rw [regs_set_ne _ .rsp .rbp (by decide), hs7_st.2.2.2.2.2.2 .rbp (by decide) (by decide)]; exact hs6_rbp
      · rw [regs_set_ne _ .rsp .r12 (by decide), hs7_st.2.2.2.2.2.2 .r12 (by decide) (by decide),
          hs6_st.2.2.2.2.2.2 .r12 (by decide) (by decide)]; exact hs5_r12
      · rw [regs_set_ne _ .rsp .r13 (by decide), hs7_st.2.2.2.2.2.2 .r13 (by decide) (by decide),
          hs6_st.2.2.2.2.2.2 .r13 (by decide) (by decide), hs5_st.2.2.2.2.2.2 .r13 (by decide) (by decide)]; exact hs4_r13
      · rw [regs_set_ne _ .rsp .r14 (by decide), hs7_st.2.2.2.2.2.2 .r14 (by decide) (by decide),
          hs6_st.2.2.2.2.2.2 .r14 (by decide) (by decide), hs5_st.2.2.2.2.2.2 .r14 (by decide) (by decide),
          hs4_st.2.2.2.2.2.2 .r14 (by decide) (by decide)]; exact hs3_r14
      · rw [regs_set_ne _ .rsp .r15 (by decide), hs7_st.2.2.2.2.2.2 .r15 (by decide) (by decide),
          hs6_st.2.2.2.2.2.2 .r15 (by decide) (by decide), hs5_st.2.2.2.2.2.2 .r15 (by decide) (by decide),
          hs4_st.2.2.2.2.2.2 .r15 (by decide) (by decide), hs3_st.2.2.2.2.2.2 .r15 (by decide) (by decide)]; exact hs2_r15
  let tr : List (Val × Instr) :=
    [(s0.rip, j0), (s1.rip, j1), (s2.rip, j2), (s3.rip, j3), (s4.rip, j4), (s5.rip, j5), (s6.rip, j6), (s7.rip, j7)]
  have hr7 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s7 [(s7.rip, j7)] s8 :=
    .step hs7_st.1 hf7 (by rw [← hs8]; exact .nil (s := s8))
  have hr6 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s6 [(s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs6_st.1 hf6 (by rw [← hs7]; exact hr7)
  have hr5 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s5 [(s5.rip, j5), (s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs5_st.1 hf5 (by rw [← hs6]; exact hr6)
  have hr4 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s4 [(s4.rip, j4), (s5.rip, j5), (s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs4_st.1 hf4 (by rw [← hs5]; exact hr5)
  have hr3 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s3 [(s3.rip, j3), (s4.rip, j4), (s5.rip, j5), (s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs3_st.1 hf3 (by rw [← hs4]; exact hr4)
  have hr2 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s2 [(s2.rip, j2), (s3.rip, j3), (s4.rip, j4), (s5.rip, j5), (s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs2_st.1 hf2 (by rw [← hs3]; exact hr3)
  have hr1 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s1 [(s1.rip, j1), (s2.rip, j2), (s3.rip, j3), (s4.rip, j4), (s5.rip, j5), (s6.rip, j6), (s7.rip, j7)] s8 :=
    .step hs1_st.1 hf1 (by rw [← hs2]; exact hr2)
  have hr0 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr s8 :=
    .step hs0_live hf0 (by rw [← hs1]; exact hr1)
  have hobs : observe s0 (tr.map Prod.snd) =
      [(s0, j0), (s1, j1), (s2, j2), (s3, j3), (s4, j4), (s5, j5), (s6, j6), (s7, j7)] := by
    dsimp only [tr, observe, List.map]
    rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
  refine ⟨tr, s8, hr0, rfl, by simp [tr, closes, isReturn, isCall, j0, j1, j2, j3, j4, j5, j6, j7],
    hs8_mem, hs8_rax, hs8_ret, ?_, ?_, ?_⟩
  · rw [hobs]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨rfl, by rw [hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs1_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 48 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs2_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 40 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs3_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 32 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs4_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 24 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs5_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 16 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs6_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 8 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs7_rsp]; simpa using stack_use_sub_le (e.cpu.regs.get .rsp) 0 hsfits (by decide)⟩
  · rw [hobs]
    have hF64  := stack_slot_filter_nil e hbound hsfits (off := 64)  (by decide)
    have hF72  := stack_slot_filter_nil e hbound hsfits (off := 72)  (by decide)
    have hF80  := stack_slot_filter_nil e hbound hsfits (off := 80)  (by decide)
    have hF88  := stack_slot_filter_nil e hbound hsfits (off := 88)  (by decide)
    have hF96  := stack_slot_filter_nil e hbound hsfits (off := 96)  (by decide)
    have hF104 := stack_slot_filter_nil e hbound hsfits (off := 104) (by decide)
    have hF112 := stack_slot_filter_nil e hbound hsfits (off := 112) (by decide)
    have hA64  : s1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) := hs1_rsp
    have hA72  : s2.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) := hs2_rsp
    have hA80  : s3.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) := hs3_rsp
    have hA88  : s4.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) := hs4_rsp
    have hA96  : s5.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) := hs5_rsp
    have hA104 : s6.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) := hs6_rsp
    have hA112 : s7.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) := by
      rw [hs7_rsp]; simp [rsp0]
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      List.filter_append, dataAccesses, operandAccess, Size.bytes, j0, j1, j2, j3, j4, j5, j6, j7,
      Ea.addr, Ea.offset, hA64, hA72, hA80, hA88, hA96, hA104, hA112,
      Option.getD_some, DataAccess.addresses,
      show (false == false) = true from rfl, ↓reduceIte,
      hF64, hF72, hF80, hF88, hF96, hF104, hF112]
  · rw [hobs]
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      List.filter_append, dataAccesses, operandAccess, Size.bytes, j0, j1, j2, j3, j4, j5, j6, j7,
      show (false = true) = False from by decide,
      Option.getD_some,
      show (false == true) = false from rfl, ↓reduceIte]


private theorem eval_tooSmall (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120)
    (cBase disp : Val) (s16 : Cpu)
    (hs16_live : s16.ms = none) (hs16_df : s16.flags.df = false)
    (hs16_rip : s16.rip = e.base + BitVec.ofNat 64 56)
    (hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs16_cc : X86.Cc.b.eval s16.flags = decide (listSize m a.out < 24 + 8 * validatorsCount m a))
    (hs16_load : bytesLoaded (linkedBytes a.preset disp) e.base s16.mem)
    (hs16_rbx : s16.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hs16_rbp : s16.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hs16_r12 : s16.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hs16_r13 : s16.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hs16_r14 : s16.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hs16_r15 : s16.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hs16_ret : s16.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsmall : listSize m a.out < 24 + 8 * validatorsCount m a) :
    ∃ tr f,
      X86_64.Run (combinedFetch a.preset disp e.base cBase) s16 tr f ∧
      tr.length = 10 ∧
      closes 0 tr = true ∧
      f.mem = s16.mem ∧
      f.regs.get .rax = 1#64 ∧
      Returned e f ∧
      (∀ x ∈ observe s16 (tr.map Prod.snd),
        isCall x.2 = false ∧ (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe s16 (tr.map Prod.snd)) = [] ∧
      dataBytes e true  (observe s16 (tr.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hf16 : combinedFetch a.preset disp e.base cBase s16 = some i38 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s16 56 i38 hs16_load hs16_rip rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = X86.step i38 s16 := ⟨_, rfl⟩
  have hccT : X86.Cc.b.eval s16.flags = true := by rw [hs16_cc, decide_eq_true hsmall]
  have hcan9e : X86.canonical (s16.rip + BitVec.ofNat 64 2 + 0x64#64) = true := by
    rw [hs16_rip, BitVec.add_assoc, BitVec.add_assoc, show (56#64 : Val) + (BitVec.ofNat 64 2 + 0x64#64) = BitVec.ofNat 64 158 from rfl]
    exact bytesLoaded_canonical_at hs16_load 158 (by rw [linkedBytes_size]; decide)
  have hs17_eq := X86.step_jcc .b 0x64#64 (s := s16) (len := 2) (by simp [X86.Live, hs16_live]) (fun _ => hcan9e)
  rw [← hs17] at hs17_eq
  have hs17_rip : s17.rip = e.base + BitVec.ofNat 64 158 := by
    rw [hs17_eq]; dsimp only; rw [hccT]; simp only [↓reduceIte, hs16_rip, BitVec.add_assoc]; rfl
  have hs17_live : s17.ms = none := by rw [hs17_eq]; exact hs16_live
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_eq]
  have hs17_df : s17.flags.df = false := by rw [hs17_eq]; exact hs16_df
  have hs17_rsp : s17.regs.get .rsp = rsp0 - 104#64 := by rw [hs17_eq]; exact hs16_rsp
  -- Step: mov $1, %eax (0x9e, 5B)
  have hf17 : combinedFetch a.preset disp e.base cBase s17 = some i9e :=
    caller_fetch_of_loaded a.preset disp e.base cBase s17 158 i9e (by rw [hs17_mem]; exact hs16_load) hs17_rip rfl (by decide)
  obtain ⟨s18, hs18⟩ : ∃ s18, s18 = X86.step i9e s17 := ⟨_, rfl⟩
  have hs18_st := step_mov_reg_imm_d s17 .rax 1#64 5 hs17_live
  rw [← hs18] at hs18_st
  have hs18_rip : s18.rip = e.base + BitVec.ofNat 64 163 := by
    rw [hs18_st.2.2.1, hs17_rip, BitVec.add_assoc]; rfl
  have hs18_mem : s18.mem = s16.mem := by rw [hs18_st.2.1, hs17_mem]
  have hs18_rsp : s18.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs18_st.2.2.2.2.2 .rsp (by decide), hs17_rsp]
  have hs18_rax : s18.regs.get .rax = 1#64 := by rw [hs18_st.2.2.2.2.1]; rfl
  obtain ⟨trR, f, hrunR, hlenR, hclosR, hf_mem, hf_rax, hf_ret, hobsR, hRdR, hWrR⟩ :=
    eval_restore_ret e m a hadm hbound cBase disp s18 163 (Or.inr rfl)
      hs18_st.1 (by rw [hs18_st.2.2.2.1, hs17_df]) hs18_rip hs18_rsp
      (by rw [hs18_mem]; exact hs16_load)
      (by rw [hs18_mem]; exact hs16_rbx) (by rw [hs18_mem]; exact hs16_rbp)
      (by rw [hs18_mem]; exact hs16_r12) (by rw [hs18_mem]; exact hs16_r13)
      (by rw [hs18_mem]; exact hs16_r14) (by rw [hs18_mem]; exact hs16_r15)
      (by rw [hs18_mem]; exact hs16_ret)
  let tr : List (Val × Instr) := (s16.rip, i38) :: (s17.rip, i9e) :: trR
  have hrun : X86_64.Run (combinedFetch a.preset disp e.base cBase) s16 tr f :=
    .step hs16_live hf16 (by rw [← hs17]; exact .step hs17_live hf17 (by rw [← hs18]; exact hrunR))
  have hobs : observe s16 (tr.map Prod.snd) = [(s16, i38), (s17, i9e)] ++ observe s18 (trR.map Prod.snd) := by
    dsimp only [tr, observe, List.map]; rw [← hs17, ← hs18]; rfl
  refine ⟨tr, f, hrun, by simp [tr, hlenR], ?_, by rw [hf_mem, hs18_mem], by rw [hf_rax, hs18_rax], hf_ret, ?_, ?_, ?_⟩
  · dsimp only [tr, closes, isReturn, isCall]; exact hclosR
  · rw [hobs]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x ((rfl | rfl) | hx)
    · exact ⟨rfl, by rw [hs16_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs17_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact hobsR x hx
  · rw [hobs, dataBytes_append, hRdR,
      dataBytes_eq_nil_of_no_access e false [(s16, i38), (s17, i9e)] (by
        rintro y (rfl | rfl | hy) <;> simp_all [dataAccesses, i38, i9e])]
    rfl
  · rw [hobs, dataBytes_append, hWrR,
      dataBytes_eq_nil_of_no_access e true [(s16, i38), (s17, i9e)] (by
        rintro y (rfl | rfl | hy) <;> simp_all [dataAccesses, i38, i9e])]
    rfl

private theorem eval_setup (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = 178) (hbound : e.bound = 120)
    (cBase disp : Val)
    (hCalleeAuth : ∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (s16 : Cpu)
    (hs16_live : s16.ms = none) (hs16_df : s16.flags.df = false)
    (hs16_rip : s16.rip = e.base + BitVec.ofNat 64 56)
    (hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs16_rbp : s16.regs.get .rbp = addr a.epoch)
    (hs16_r12 : s16.regs.get .r12 = addr a.out)
    (hs16_r13 : s16.regs.get .r13 = addr (validatorAddr m a 0))
    (hs16_cc : X86.Cc.b.eval s16.flags = decide (listSize m a.out < 24 + 8 * validatorsCount m a))
    (hs16_load : bytesLoaded (linkedBytes a.preset disp) e.base s16.mem)
    (hs16_cload : cBytesLoaded cBase s16.mem)
    (hs16_mem : ∀ q, ¬stack e q → s16.mem.read q = m q)
    (hs16_cnt : s16.mem.readSize .q (e.cpu.regs.get .rsp - 104#64) = BitVec.ofNat 64 (validatorsCount m a))
    (hs16_rbx : s16.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hs16_rbp_s : s16.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hs16_r12_s : s16.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hs16_r13_s : s16.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hs16_r14_s : s16.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hs16_r15_s : s16.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hs16_ret : s16.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    ∃ tr s20,
      X86_64.Run (combinedFetch a.preset disp e.base cBase) s16 tr s20 ∧
      tr.length = 4 ∧
      s20.ms = none ∧ s20.flags.df = false ∧
      s20.rip = e.base + BitVec.ofNat 64 75 ∧
      s20.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      s20.regs.get .rbp = addr a.epoch ∧
      s20.regs.get .r12 = addr a.out ∧
      s20.regs.get .r13 = addr (validatorAddr m a 0) ∧
      s20.regs.get .r14 = 0#64 ∧
      s20.regs.get .r15 = addr (a.out + 24) ∧
      bytesLoaded (linkedBytes a.preset disp) e.base s20.mem ∧
      cBytesLoaded cBase s20.mem ∧
      (∀ q, ¬stack e q → ¬writtenOutput a 0 q → s20.mem.read q = m q) ∧
      (∀ q, Within a.out 8 q → s20.mem.read q = m q) ∧
      u64At (fun q => s20.mem.read q) (a.out + 8) = 24 ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 104#64) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      s20.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ x ∈ observe s16 (tr.map Prod.snd),
        isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe s16 (tr.map Prod.snd)) = [] ∧
      dataBytes e true  (observe s16 (tr.map Prod.snd)) = (addr8 (a.out + 8)).filter (pubFilter e) := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  -- Step 0: jb 0x64 (0x38, 2B, not taken)
  have hf16 : combinedFetch a.preset disp e.base cBase s16 = some i38 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s16 56 i38 hs16_load hs16_rip rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = X86.step i38 s16 := ⟨_, rfl⟩
  have hccF : X86.Cc.b.eval s16.flags = false := by
    rw [hs16_cc, decide_eq_false (by omega)]
  have hs17_eq := X86.step_jcc .b 0x64#64 (s := s16) (len := 2) (by simp [X86.Live, hs16_live])
    (fun h => by rw [hccF] at h; cases h)
  rw [← hs17] at hs17_eq
  have hs17_rip : s17.rip = e.base + BitVec.ofNat 64 58 := by
    rw [hs17_eq]; dsimp only; rw [hccF]; simp only [Bool.false_eq_true, ↓reduceIte, hs16_rip, BitVec.add_assoc]; rfl
  have hs17_live : s17.ms = none := by rw [hs17_eq]; exact hs16_live
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_eq]
  have hs17_df : s17.flags.df = false := by rw [hs17_eq]; exact hs16_df
  have hs17_rsp : s17.regs.get .rsp = rsp0 - 104#64 := by rw [hs17_eq]; exact hs16_rsp
  have hs17_r12 : s17.regs.get .r12 = addr a.out := by rw [hs17_eq]; exact hs16_r12
  -- Step 1: movq $24, 8(%r12) (0x3a, 9B)
  have hf17 : combinedFetch a.preset disp e.base cBase s17 = some i3a :=
    caller_fetch_of_loaded a.preset disp e.base cBase s17 58 i3a (by rw [hs17_mem]; exact hs16_load) hs17_rip rfl (by decide)
  obtain ⟨s18, hs18⟩ : ∃ s18, s18 = X86.step i3a s17 := ⟨_, rfl⟩
  have hs18_st := step_mov_mem_imm_q s17 { base := some .r12, disp := 8#64 } 24#64 9 hs17_live rfl
  rw [← hs18] at hs18_st
  have hs18_rip : s18.rip = e.base + BitVec.ofNat 64 67 := by
    rw [hs18_st.2.2.1, hs17_rip, BitVec.add_assoc]; rfl
  have hEa17 : ({ base := some .r12, disp := 8#64 } : Ea).addr s17 (s17.rip + BitVec.ofNat 64 9) = addr (a.out + 8) := by
    simp [Ea.addr, Ea.offset, hs17_r12, addr_add_nat_val]
  have hout8_fit : Fits (a.out + 8) 8 := by
    have hf := hent.2.2.2.2.2.2.2.2.2.1
    unfold Fits at hf ⊢; omega
  have hout8_wr : ∀ q, Within (a.out + 8) 8 q → spec.writable m a q := by
    intro q hq
    change Within a.out (listSize m a.out) q
    unfold Within at hq ⊢; omega
  have hw18 := write_writable_preserves htext hadm.dataApart hCalleeAuth hadm.writePerm hadm.stackApart
    s17.mem (by rw [hs17_mem]; exact hs16_load) (by rw [hs17_mem]; exact hs16_cload)
    _ hout8_fit hout8_wr 24#64
  have hs18_mem_eq : s18.mem = s16.mem.writeN (addr (a.out + 8)) 24#64 8 := by
    rw [hs18_st.2.1, hEa17, hs17_mem]
  have hs18_load : bytesLoaded (linkedBytes a.preset disp) e.base s18.mem := by
    rw [hs18_mem_eq]; rw [hs17_mem] at hw18; exact hw18.1
  have hs18_cload : cBytesLoaded cBase s18.mem := by
    rw [hs18_mem_eq]; rw [hs17_mem] at hw18; exact hw18.2.1
  have hs18_mem_out : ∀ q, ¬stack e q → ¬writtenOutput a 0 q → s18.mem.read q = m q := by
    intro q hns hno
    have hnw : ¬Within (a.out + 8) 8 q := fun h => hno (by
      unfold writtenOutput; unfold Within at h ⊢; omega)
    rw [hs18_mem_eq]; rw [hs17_mem] at hw18; rw [hw18.2.2.1 q hnw, hs16_mem q hns]
  have hs18_hdr : ∀ q, Within a.out 8 q → s18.mem.read q = m q := by
    intro q hq
    have hnw : ¬Within (a.out + 8) 8 q := by
      unfold Within at hq ⊢; omega
    have hwrq : spec.writable m a q := by
      change Within a.out (listSize m a.out) q
      unfold Within at hq ⊢; omega
    have hns : ¬stack e q := fun hstk => (hadm.stackApart q hstk).2.2 hwrq
    rw [hs18_mem_eq]; rw [hs17_mem] at hw18; rw [hw18.2.2.1 q hnw, hs16_mem q hns]
  have hs18_off : u64At (fun q => s18.mem.read q) (a.out + 8) = 24 := by
    rw [hs18_mem_eq]
    have h := readLE_write8 s16.mem (a.out + 8) 24#64 hout8_fit
    simpa [u64At, byteAt] using h
  have hs18_slot : ∀ (off : Nat) (hoff : off ≤ 112),
      s18.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) =
      s16.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) := by
    intro off hoff
    have hsl := stack_slot_within hbound hsfits (off := off) hoff
    rw [hs18_mem_eq, ← hsl.2.1]
    exact readSize_q_writeN_disjoint s16.mem (a.out + 8) _ 24#64 hout8_fit hsl.1
      (fun q hq1 hq2 => (hadm.stackApart q (hsl.2.2 q hq2)).2.2 (hout8_wr q hq1))
  -- Step 2: lea 24(%r12), %r15 (0x43, 5B)
  have hf18 : combinedFetch a.preset disp e.base cBase s18 = some i43 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s18 67 i43 hs18_load hs18_rip rfl (by decide)
  obtain ⟨s19, hs19⟩ : ∃ s19, s19 = X86.step i43 s18 := ⟨_, rfl⟩
  have hs19_eq := X86.step_lea .q .r15 { base := some .r12, disp := 24#64 } (s := s18) (len := 5)
    (by simp [X86.Live, hs18_st.1]) rfl
  rw [← hs19] at hs19_eq
  have hs19_rip : s19.rip = e.base + BitVec.ofNat 64 72 := by
    rw [hs19_eq]; dsimp only; rw [hs18_rip, BitVec.add_assoc]; rfl
  have hs19_live : s19.ms = none := by rw [hs19_eq]; exact hs18_st.1
  have hs19_mem : s19.mem = s18.mem := by rw [hs19_eq]
  have hs19_r15 : s19.regs.get .r15 = addr (a.out + 24) := by
    rw [hs19_eq]; dsimp only; rw [regs_set_same, Value.writeView_q]
    have h18_r12 : s18.regs.get .r12 = addr a.out := by rw [hs18_st.2.2.2.2, hs17_r12]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    simp only [Ea.offset, h18_r12, hAddZ, show (false = true) = False from by decide, ↓reduceIte,
      addr_add_nat_val]
  -- Step 3: xor %r14d, %r14d (0x48, 3B)
  have hf19 : combinedFetch a.preset disp e.base cBase s19 = some i48 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s19 72 i48 (by rw [hs19_mem]; exact hs18_load) hs19_rip rfl (by decide)
  obtain ⟨s20, hs20⟩ : ∃ s20, s20 = X86.step i48 s19 := ⟨_, rfl⟩
  have hs20_st := step_xor_self_d s19 .r14 3 hs19_live
  rw [← hs20] at hs20_st
  have hs20_rip : s20.rip = e.base + BitVec.ofNat 64 75 := by
    rw [hs20_st.2.2.1, hs19_rip, BitVec.add_assoc]; rfl
  have hs20_mem : s20.mem = s18.mem := by rw [hs20_st.2.1, hs19_mem]
  have hs20_df : s20.flags.df = false := by
    rw [hs20_st.2.2.2.1]; rw [hs19_eq]; dsimp only; rw [hs18_st.2.2.2.1, hs17_df]
  have hs20_rsp : s20.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs20_st.2.2.2.2.2 .rsp (by decide)]; rw [hs19_eq]; dsimp only
    rw [regs_set_ne _ .r15 .rsp (by decide), hs18_st.2.2.2.2, hs17_rsp]
  have hs20_rbp : s20.regs.get .rbp = addr a.epoch := by
    rw [hs20_st.2.2.2.2.2 .rbp (by decide)]; rw [hs19_eq]; dsimp only
    rw [regs_set_ne _ .r15 .rbp (by decide), hs18_st.2.2.2.2]; rw [hs17_eq]; exact hs16_rbp
  have hs20_r12 : s20.regs.get .r12 = addr a.out := by
    rw [hs20_st.2.2.2.2.2 .r12 (by decide)]; rw [hs19_eq]; dsimp only
    rw [regs_set_ne _ .r15 .r12 (by decide), hs18_st.2.2.2.2, hs17_r12]
  have hs20_r13 : s20.regs.get .r13 = addr (validatorAddr m a 0) := by
    rw [hs20_st.2.2.2.2.2 .r13 (by decide)]; rw [hs19_eq]; dsimp only
    rw [regs_set_ne _ .r15 .r13 (by decide), hs18_st.2.2.2.2]; rw [hs17_eq]; exact hs16_r13
  have hs20_r14 : s20.regs.get .r14 = 0#64 := hs20_st.2.2.2.2.1
  have hs20_r15 : s20.regs.get .r15 = addr (a.out + 24) := by
    rw [hs20_st.2.2.2.2.2 .r15 (by decide), hs19_r15]
  let tr : List (Val × Instr) := [(s16.rip, i38), (s17.rip, i3a), (s18.rip, i43), (s19.rip, i48)]
  have hrun : X86_64.Run (combinedFetch a.preset disp e.base cBase) s16 tr s20 :=
    .step hs16_live hf16 (by rw [← hs17]; exact .step hs17_live hf17 (by rw [← hs18]; exact .step hs18_st.1 hf18 (by rw [← hs19]; exact .step hs19_live hf19 (by rw [← hs20]; exact .nil (s := s20)))))
  have hobs : observe s16 (tr.map Prod.snd) = [(s16, i38), (s17, i3a), (s18, i43), (s19, i48)] := by
    dsimp only [tr, observe, List.map]; rw [← hs17, ← hs18, ← hs19]
  refine ⟨tr, s20, hrun, rfl, hs20_st.1, hs20_df, hs20_rip, hs20_rsp, hs20_rbp, hs20_r12,
    hs20_r13, hs20_r14, hs20_r15, by rw [hs20_mem]; exact hs18_load, by rw [hs20_mem]; exact hs18_cload,
    by intro q h1 h2; rw [hs20_mem]; exact hs18_mem_out q h1 h2,
    by intro q hq; rw [hs20_mem]; exact hs18_hdr q hq,
    by simp only [hs20_mem]; exact hs18_off,
    by rw [hs20_mem]; rw [show rsp0 - 104#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) from rfl, hs18_slot 8 (by decide)]; exact hs16_cnt,
    by rw [hs20_mem]; rw [show rsp0 - 8#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) from rfl, hs18_slot 104 (by decide)]; exact hs16_rbx,
    by rw [hs20_mem]; rw [show rsp0 - 16#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) from rfl, hs18_slot 96 (by decide)]; exact hs16_rbp_s,
    by rw [hs20_mem]; rw [show rsp0 - 24#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) from rfl, hs18_slot 88 (by decide)]; exact hs16_r12_s,
    by rw [hs20_mem]; rw [show rsp0 - 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) from rfl, hs18_slot 80 (by decide)]; exact hs16_r13_s,
    by rw [hs20_mem]; rw [show rsp0 - 40#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) from rfl, hs18_slot 72 (by decide)]; exact hs16_r14_s,
    by rw [hs20_mem]; rw [show rsp0 - 48#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) from rfl, hs18_slot 64 (by decide)]; exact hs16_r15_s,
    by rw [hs20_mem, show e.cpu.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) from by simp, hs18_slot 112 (by decide)]; simp [hs16_ret],
    ?_, ?_, ?_⟩
  · rw [hobs]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨rfl, rfl, by rw [hs16_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs17_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs18_st.2.2.2.2, hs17_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs19_eq]; dsimp only; rw [regs_set_ne _ .r15 .rsp (by decide), hs18_st.2.2.2.2, hs17_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
  · rw [hobs]
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      dataAccesses, operandAccess, Size.bytes, i38, i3a, i43, i48,
      show (false = true) = False from by decide,
      Option.getD_some,
      show (true == false) = false from rfl, ↓reduceIte]
  · rw [hobs]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    have hEaW : addr a.out + 8#64 = addr (a.out + 8) := addr_add_nat_val a.out 8
    unfold pubFilter
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      dataAccesses, operandAccess, Size.bytes, i38, i3a, i43, i48,
      Ea.addr, Ea.offset, hAddZ, hs17_r12, hEaW,
      show (false = true) = False from by decide,
      Option.getD_some, DataAccess.addresses,
      show (true == true) = true from rfl, ↓reduceIte, addr8]

private theorem eval_epil (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = 178) (hbound : e.bound = 120)
    (cBase disp : Val)
    (s0 : Cpu) (cursor : Nat) (hcur : cursor ≤ validatorsCount m a)
    (hs0_live : s0.ms = none) (hs0_df : s0.flags.df = false)
    (hs0_rip : s0.rip = e.base + BitVec.ofNat 64 124)
    (hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs0_r12 : s0.regs.get .r12 = addr a.out)
    (hs0_r15 : s0.regs.get .r15 = addr (a.out + 24 + 8 * cursor))
    (hs0_load : bytesLoaded (linkedBytes a.preset disp) e.base s0.mem)
    (hs0_rbx : s0.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hs0_rbp : s0.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hs0_r12_s : s0.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hs0_r13_s : s0.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hs0_r14_s : s0.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hs0_r15_s : s0.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hs0_ret : s0.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    ∃ tr f,
      X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr f ∧
      tr.length = 13 ∧
      closes 0 tr = true ∧
      f.mem = s0.mem.writeN (addr (a.out + 16)) (BitVec.ofNat 64 cursor) 8 ∧
      f.regs.get .rax = 0#64 ∧
      Returned e f ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd),
        isCall x.2 = false ∧ (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe s0 (tr.map Prod.snd)) = [] ∧
      dataBytes e true  (observe s0 (tr.map Prod.snd)) = (addr8 (a.out + 16)).filter (pubFilter e) := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hvc_lt := validatorsCount_lt_pow57 hent
  -- Step 0: lea 24(%r12), %rax (0x7c, 5B)
  have hf0 : combinedFetch a.preset disp e.base cBase s0 = some i7c :=
    caller_fetch_of_loaded a.preset disp e.base cBase s0 124 i7c hs0_load hs0_rip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i7c s0 := ⟨_, rfl⟩
  have hs1_eq := X86.step_lea .q .rax { base := some .r12, disp := 24#64 } (s := s0) (len := 5)
    (by simp [X86.Live, hs0_live]) rfl
  rw [← hs1] at hs1_eq
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 129 := by
    rw [hs1_eq]; dsimp only; rw [hs0_rip, BitVec.add_assoc]; rfl
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hs0_live
  have hs1_rax : s1.regs.get .rax = addr (a.out + 24) := by
    rw [hs1_eq]; dsimp only; rw [regs_set_same, Value.writeView_q]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    simp only [Ea.offset, hs0_r12, hAddZ, show (false = true) = False from by decide, ↓reduceIte]
    exact addr_add_nat_val a.out 24
  have hs1_r15 : s1.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .r15 (by decide), hs0_r15]
  -- Step 1: sub %rax, %r15 (0x81, 3B)
  have hf1 : combinedFetch a.preset disp e.base cBase s1 = some i81 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s1 129 i81 (by rw [hs1_eq]; exact hs0_load) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i81 s1 := ⟨_, rfl⟩
  have hs2_st := step_sub_reg_reg_q s1 .r15 .rax 3 hs1_live
  rw [← hs2] at hs2_st
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 132 := by
    rw [hs2_st.2.2.1, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_r15 : s2.regs.get .r15 = BitVec.ofNat 64 (8 * cursor) := by
    rw [hs2_st.2.2.2.2.1, hs1_r15, hs1_rax, ← addr_add_nat_val (a.out + 24) (8 * cursor),
      BitVec.add_comm (addr (a.out + 24)), BitVec.add_sub_cancel]
  -- Step 2: shr $3, %r15 (0x84, 4B)
  have hf2 : combinedFetch a.preset disp e.base cBase s2 = some i84 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s2 132 i84 (by rw [hs2_st.2.1, hs1_eq]; exact hs0_load) hs2_rip rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i84 s2 := ⟨_, rfl⟩
  have hs3_st := step_shr_reg_3_q s2 .r15 4 hs2_st.1
  rw [← hs3] at hs3_st
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 136 := by
    rw [hs3_st.2.2.1, hs2_rip, BitVec.add_assoc]; rfl
  have hs3_r15 : s3.regs.get .r15 = BitVec.ofNat 64 cursor := by
    rw [hs3_st.2.2.2.2.1, hs2_r15]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * cursor < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cursor < 2 ^ 64)]
    omega
  have hs3_r12 : s3.regs.get .r12 = addr a.out := by
    rw [hs3_st.2.2.2.2.2 .r12 (by decide), hs2_st.2.2.2.2.2 .r12 (by decide)]
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .r12 (by decide), hs0_r12]
  -- Step 3: movq %r15, 16(%r12) (0x88, 5B)
  have hf3 : combinedFetch a.preset disp e.base cBase s3 = some i88 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s3 136 i88 (by rw [hs3_st.2.1, hs2_st.2.1, hs1_eq]; exact hs0_load) hs3_rip rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i88 s3 := ⟨_, rfl⟩
  have hs4_st := step_mov_mem_reg_q s3 { base := some .r12, disp := 16#64 } .r15 5 hs3_st.1 rfl
  rw [← hs4] at hs4_st
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 141 := by
    rw [hs4_st.2.2.1, hs3_rip, BitVec.add_assoc]; rfl
  have hEa3 : ({ base := some .r12, disp := 16#64 } : Ea).addr s3 (s3.rip + BitVec.ofNat 64 5) = addr (a.out + 16) := by
    simp [Ea.addr, Ea.offset, hs3_r12, addr_add_nat_val]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_st.2.1, hs2_st.2.1, hs1_eq]
  have hs4_mem_eq : s4.mem = s0.mem.writeN (addr (a.out + 16)) (BitVec.ofNat 64 cursor) 8 := by
    rw [hs4_st.2.1, hEa3, hs3_r15, hs3_mem]
  have hout16_fit : Fits (a.out + 16) 8 := by
    have hf := hent.2.2.2.2.2.2.2.2.2.1
    unfold Fits at hf ⊢; omega
  have hout16_wr : ∀ q, Within (a.out + 16) 8 q → spec.writable m a q := by
    intro q hq; change Within a.out (listSize m a.out) q
    unfold Within at hq ⊢; omega
  have hs4_load : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := by
    rw [hs4_mem_eq]
    apply bytesLoaded_writeN hs0_load (a.out + 16) (BitVec.ofNat 64 cursor) hout16_fit
    intro p hp i hi
    rintro rfl
    have hc : code e (e.base + BitVec.ofNat 64 i) := by
      unfold code
      rw [htext, BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [linkedBytes_size] at hi; omega)]
      rw [linkedBytes_size] at hi; exact hi
    exact hadm.dataApart _ (hout16_wr _ hp) hc
  have hs4_slot : ∀ (off : Nat) (hoff : off ≤ 112),
      s4.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) =
      s0.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) := by
    intro off hoff
    have hsl := stack_slot_within hbound hsfits (off := off) hoff
    rw [hs4_mem_eq, ← hsl.2.1]
    exact readSize_q_writeN_disjoint s0.mem (a.out + 16) _ (BitVec.ofNat 64 cursor) hout16_fit hsl.1
      (fun q hq1 hq2 => (hadm.stackApart q (hsl.2.2 q hq2)).2.2 (hout16_wr q hq1))
  -- Step 4: xor %eax, %eax (0x8d, 2B)
  have hf4 : combinedFetch a.preset disp e.base cBase s4 = some i8d :=
    caller_fetch_of_loaded a.preset disp e.base cBase s4 141 i8d hs4_load hs4_rip rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i8d s4 := ⟨_, rfl⟩
  have hs5_st := step_xor_self_d s4 .rax 2 hs4_st.1
  rw [← hs5] at hs5_st
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 143 := by
    rw [hs5_st.2.2.1, hs4_rip, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_st.2.1]
  have hs5_df : s5.flags.df = false := by
    rw [hs5_st.2.2.2.1, hs4_st.2.2.2.1, hs3_st.2.2.2.1, hs2_st.2.2.2.1]
    rw [hs1_eq]; exact hs0_df
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs5_st.2.2.2.2.2 .rsp (by decide), hs4_st.2.2.2.2, hs3_st.2.2.2.2.2 .rsp (by decide),
      hs2_st.2.2.2.2.2 .rsp (by decide)]
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs0_rsp]
  have hs5_rax : s5.regs.get .rax = 0#64 := hs5_st.2.2.2.2.1
  obtain ⟨trR, f, hrunR, hlenR, hclosR, hf_mem, hf_rax, hf_ret, hobsR, hRdR, hWrR⟩ :=
    eval_restore_ret e m a hadm hbound cBase disp s5 143 (Or.inl rfl)
      hs5_st.1 hs5_df hs5_rip hs5_rsp (by rw [hs5_mem]; exact hs4_load)
      (by rw [hs5_mem, show rsp0 - 8#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) from rfl, hs4_slot 104 (by decide)]; exact hs0_rbx)
      (by rw [hs5_mem, show rsp0 - 16#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) from rfl, hs4_slot 96 (by decide)]; exact hs0_rbp)
      (by rw [hs5_mem, show rsp0 - 24#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) from rfl, hs4_slot 88 (by decide)]; exact hs0_r12_s)
      (by rw [hs5_mem, show rsp0 - 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) from rfl, hs4_slot 80 (by decide)]; exact hs0_r13_s)
      (by rw [hs5_mem, show rsp0 - 40#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) from rfl, hs4_slot 72 (by decide)]; exact hs0_r14_s)
      (by rw [hs5_mem, show rsp0 - 48#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) from rfl, hs4_slot 64 (by decide)]; exact hs0_r15_s)
      (by rw [hs5_mem, show e.cpu.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) from by simp, hs4_slot 112 (by decide)]; simp [hs0_ret])
  let tr : List (Val × Instr) := [(s0.rip, i7c), (s1.rip, i81), (s2.rip, i84), (s3.rip, i88), (s4.rip, i8d)] ++ trR
  have hrun : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr f :=
    .step hs0_live hf0 (by rw [← hs1]; exact .step hs1_live hf1 (by rw [← hs2]; exact .step hs2_st.1 hf2 (by rw [← hs3]; exact .step hs3_st.1 hf3 (by rw [← hs4]; exact .step hs4_st.1 hf4 (by rw [← hs5]; exact hrunR)))))
  have hobs : observe s0 (tr.map Prod.snd) =
      [(s0, i7c), (s1, i81), (s2, i84), (s3, i88), (s4, i8d)] ++ observe s5 (trR.map Prod.snd) := by
    dsimp only [tr, observe, List.map, List.cons_append]; rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5]; rfl
  refine ⟨tr, f, hrun, by simp [tr, hlenR], ?_, by rw [hf_mem, hs5_mem, hs4_mem_eq], by rw [hf_rax, hs5_rax], hf_ret, ?_, ?_, ?_⟩
  · dsimp only [tr, List.cons_append, closes, isReturn, isCall]; exact hclosR
  · rw [hobs]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x ((rfl | rfl | rfl | rfl | rfl) | hx)
    · exact ⟨rfl, by rw [hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs2_st.2.2.2.2.2 .rsp (by decide), hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs3_st.2.2.2.2.2 .rsp (by decide), hs2_st.2.2.2.2.2 .rsp (by decide), hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, by rw [hs4_st.2.2.2.2, hs3_st.2.2.2.2.2 .rsp (by decide), hs2_st.2.2.2.2.2 .rsp (by decide), hs1_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact hobsR x hx
  · rw [hobs, dataBytes_append, hRdR, List.append_nil]
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      dataAccesses, operandAccess, Size.bytes, i7c, i81, i84, i88, i8d,
      show (false = true) = False from by decide,
      Option.getD_some,
      show (true == false) = false from rfl, ↓reduceIte]
  · rw [hobs, dataBytes_append, hWrR, List.append_nil]
    have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
    have hEaW : addr a.out + 16#64 = addr (a.out + 16) := addr_add_nat_val a.out 16
    unfold pubFilter
    simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
      dataAccesses, operandAccess, Size.bytes, i7c, i81, i84, i88, i8d,
      Ea.addr, Ea.offset, hAddZ, hs3_r12, hEaW,
      show (false = true) = False from by decide,
      Option.getD_some, DataAccess.addresses,
      show (true == true) = true from rfl, ↓reduceIte, addr8]


private theorem closes_append_nocall (d : Nat) (l1 l2 : List (Val × Instr))
    (h : ∀ x ∈ l1, isCall x.2 = false ∧ isReturn x.2 = false) :
    closes d (l1 ++ l2) = closes d l2 := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hp.1, hp.2, Bool.false_eq_true, ↓reduceIte]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem closes_succ :
    ∀ (d : Nat) (l1 l2 : List (Val × Instr)),
      closes 0 l1 = true → closes (d + 1) (l1 ++ l2) = closes d l2 := by
  intro d l1 l2 h
  suffices ∀ (k : Nat) (xs : List (Val × Instr)),
      closes k xs = true → closes (d + 1 + k) (xs ++ l2) = closes d l2 from
    this 0 l1 h
  intro k xs
  induction xs generalizing k with
  | nil => intro h0; simp [closes] at h0
  | cons p rest ih =>
    intro hk
    dsimp only [closes] at hk
    rw [List.cons_append]; dsimp only [closes]
    by_cases hret : isReturn p.2 = true
    · simp only [hret, ↓reduceIte] at hk ⊢
      cases k with
      | zero =>
        simp only [List.isEmpty_iff] at hk
        subst hk
        simp
      | succ k' =>
        simpa [Nat.add_assoc] using ih k' hk
    · simp only [hret, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      by_cases hcall : isCall p.2 = true
      · simp only [hcall, ↓reduceIte] at hk ⊢
        simpa [Nat.add_assoc] using ih (k + 1) hk
      · simp only [hcall, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact ih k hk


private def activeAt (p : Preset) (m : Lantern.Reference.Memory) (state epoch idx j : Nat) : Nat :=
  (collectActive p m state epoch 0 idx).getD j 0

private theorem activeAt_eq_getElem {p : Preset} {m : Lantern.Reference.Memory} {state epoch idx j : Nat}
    (hj : j < (collectActive p m state epoch 0 idx).length) :
    activeAt p m state epoch idx j = (collectActive p m state epoch 0 idx)[j]'hj := by
  simp [activeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem apart_of_disjoint {a na b nb : Nat} (ha : Fits a na) (_hb : Fits b nb)
    (hna : 0 < na) (hnb : 0 < nb)
    (h : ∀ q, Within a na q → ¬Within b nb q) : Apart a na b nb := by
  rcases Nat.lt_or_ge b (a + na) with h1 | h1
  · rcases Nat.lt_or_ge a (b + nb) with h2 | h2
    · exact False.elim (h (addr (max a b))
        (by unfold Fits at ha _hb; unfold Within
            simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : max a b < 2 ^ 64)]; omega)
        (by unfold Fits at ha _hb; unfold Within
            simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : max a b < 2 ^ 64)]; omega))
    · exact Or.inr h2
  · exact Or.inl h1

private theorem stack_slot_apart {e : Env} (_hbound : e.bound = 120)
    (hsfits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (off1 off2 : Nat) (h1 : off1 ≤ 112) (h2 : off2 ≤ 112) (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    Apart (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off1)).toNat 8
          (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)).toNat 8 := by
  let rsp0 := (e.cpu.regs.get .rsp).toNat
  have hlt := (e.cpu.regs.get .rsp).isLt
  have hof1 : (BitVec.ofNat 64 (112 - off1)).toNat = 112 - off1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hof2 : (BitVec.ofNat 64 (112 - off2)).toNat = 112 - off2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off1)).toNat = rsp0 - (112 - off1) := by
    rw [bitvec_sub_toNat_of_le (by rw [hof1]; change 112 - off1 ≤ rsp0; omega), hof1]
  have hs2 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off2)).toNat = rsp0 - (112 - off2) := by
    rw [bitvec_sub_toNat_of_le (by rw [hof2]; change 112 - off2 ≤ rsp0; omega), hof2]
  rw [hs1, hs2]; unfold Apart; omega

private theorem dataBytes_cons (e : Env) (w : Bool) (x : Cpu × Instr) (rest : List (Cpu × Instr)) :
    dataBytes e w (x :: rest) = dataBytes e w [x] ++ dataBytes e w rest := by
  simpa only [List.singleton_append] using dataBytes_append e w [x] rest

private theorem dataBytes_nil (e : Env) (w : Bool) : dataBytes e w [] = [] := rfl

private theorem eval_loop_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120)
    (cBase disp : Val) (s0 : Cpu) (idx : Nat)
    (hs0_live : s0.ms = none) (hs0_df : s0.flags.df = false)
    (hs0_rip : s0.rip = e.base + BitVec.ofNat 64 112)
    (hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs0_r13 : s0.regs.get .r13 = addr (validatorAddr m a idx))
    (hs0_r14 : s0.regs.get .r14 = BitVec.ofNat 64 idx)
    (hs0_load : bytesLoaded (linkedBytes a.preset disp) e.base s0.mem) :
    ∃ tr s3,
      X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr s3 ∧
      tr.length = 3 ∧
      s3.ms = none ∧ s3.flags.df = false ∧
      s3.rip = e.base + BitVec.ofNat 64 75 ∧
      s3.mem = s0.mem ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      s3.regs.get .rbp = s0.regs.get .rbp ∧
      s3.regs.get .r12 = s0.regs.get .r12 ∧
      s3.regs.get .r13 = addr (validatorAddr m a (idx + 1)) ∧
      s3.regs.get .r14 = BitVec.ofNat 64 (idx + 1) ∧
      s3.regs.get .r15 = s0.regs.get .r15 ∧
      (∀ y ∈ tr, isCall y.2 = false ∧ isReturn y.2 = false) ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd),
        isCall x.2 = false ∧ isReturn x.2 = false ∧
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
      dataBytes e false (observe s0 (tr.map Prod.snd)) = [] ∧
      dataBytes e true  (observe s0 (tr.map Prod.snd)) = [] := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  -- Step 0: add $128, %r13 (0x70, 7B)
  have hf0 : combinedFetch a.preset disp e.base cBase s0 = some i70 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s0 112 i70 hs0_load hs0_rip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i70 s0 := ⟨_, rfl⟩
  have hs1_st := step_add_reg_imm_q s0 .r13 128#64 7 hs0_live
  rw [← hs1] at hs1_st
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 119 := by
    rw [hs1_st.2.2.1, hs0_rip, BitVec.add_assoc]; rfl
  have hs1_r13 : s1.regs.get .r13 = addr (validatorAddr m a (idx + 1)) := by
    have hadd : validatorAddr m a idx + 128 = validatorAddr m a (idx + 1) := by
      unfold validatorAddr validatorAddrAt validatorMemBytes; omega
    rw [hs1_st.2.2.2.2.1, hs0_r13, show (128#64 : Val) = BitVec.ofNat 64 128 from rfl,
      addr_add_nat_val (validatorAddr m a idx) 128, hadd]
  -- Step 1: inc %r14 (0x77, 3B)
  have hf1 : combinedFetch a.preset disp e.base cBase s1 = some i77 :=
    caller_fetch_of_loaded a.preset disp e.base cBase s1 119 i77 (by rw [hs1_st.2.1]; exact hs0_load) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i77 s1 := ⟨_, rfl⟩
  have hs2_st := step_inc_reg_q s1 .r14 3 hs1_st.1
  rw [← hs2] at hs2_st
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 122 := by
    rw [hs2_st.2.2.1, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_r14 : s2.regs.get .r14 = BitVec.ofNat 64 (idx + 1) := by
    rw [hs2_st.2.2.2.2.1, hs1_st.2.2.2.2.2 .r14 (by decide), hs0_r14, show (1#64 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  -- Step 2: jmp 0x4b (0x7a, 2B, disp = 0xffffffffffffffcf = -49)
  have hf2 : combinedFetch a.preset disp e.base cBase s2 = some i7a :=
    caller_fetch_of_loaded a.preset disp e.base cBase s2 122 i7a (by rw [hs2_st.2.1, hs1_st.2.1]; exact hs0_load) hs2_rip rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i7a s2 := ⟨_, rfl⟩
  have hcan75 : X86.canonical (s2.rip + BitVec.ofNat 64 2 + 0xffffffffffffffcf#64) = true := by
    rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc,
      show (122#64 : Val) + (BitVec.ofNat 64 2 + 0xffffffffffffffcf#64) = BitVec.ofNat 64 75 from rfl]
    exact bytesLoaded_canonical_at hs0_load 75 (by rw [linkedBytes_size]; decide)
  have hs3_eq := X86.step_jmp_rel 0xffffffffffffffcf#64 (s := s2) (len := 2) (by simp [X86.Live, hs2_st.1]) hcan75
  rw [← hs3] at hs3_eq
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 75 := by
    rw [hs3_eq]; dsimp only
    rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc,
      show (122#64 : Val) + (BitVec.ofNat 64 2 + 0xffffffffffffffcf#64) = BitVec.ofNat 64 75 from rfl]
  let tr : List (Val × Instr) := [(s0.rip, i70), (s1.rip, i77), (s2.rip, i7a)]
  have hrun : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr s3 :=
    .step hs0_live hf0 (by rw [← hs1]; exact .step hs1_st.1 hf1 (by rw [← hs2]; exact .step hs2_st.1 hf2 (by rw [← hs3]; exact .nil (s := s3))))
  have hobs : observe s0 (tr.map Prod.snd) = [(s0, i70), (s1, i77), (s2, i7a)] := by
    dsimp only [tr, observe, List.map]; rw [← hs1, ← hs2]
  refine ⟨tr, s3, hrun, rfl,
    by rw [hs3_eq]; exact hs2_st.1,
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.1, hs1_st.2.2.2.1, hs0_df],
    hs3_rip,
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.1, hs1_st.2.1],
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.2.2 .rsp (by decide), hs1_st.2.2.2.2.2 .rsp (by decide), hs0_rsp],
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.2.2 .rbp (by decide), hs1_st.2.2.2.2.2 .rbp (by decide)],
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.2.2 .r12 (by decide), hs1_st.2.2.2.2.2 .r12 (by decide)],
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.2.2 .r13 (by decide), hs1_r13],
    by rw [hs3_eq]; dsimp only; exact hs2_r14,
    by rw [hs3_eq]; dsimp only; rw [hs2_st.2.2.2.2.2 .r15 (by decide), hs1_st.2.2.2.2.2 .r15 (by decide)],
    by simp only [tr, List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · rw [hobs]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact ⟨rfl, rfl, by rw [hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs1_st.2.2.2.2.2 .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
    · exact ⟨rfl, rfl, by rw [hs2_st.2.2.2.2.2 .rsp (by decide), hs1_st.2.2.2.2.2 .rsp (by decide), hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)⟩
  · rw [hobs]
    exact dataBytes_eq_nil_of_no_access e false [(s0, i70), (s1, i77), (s2, i7a)]
      (by rintro y (rfl | rfl | rfl) <;> rfl)
  · rw [hobs]
    exact dataBytes_eq_nil_of_no_access e true [(s0, i70), (s1, i77), (s2, i7a)]
      (by rintro y (rfl | rfl | rfl) <;> rfl)


private theorem readLE_congr {m1 m2 : Lantern.Reference.Memory} {a : Nat} :
    ∀ w, (∀ j < w, m1 (addr (a + j)) = m2 (addr (a + j))) →
      readLE m1 a w = readLE m2 a w
  | 0, _ => rfl
  | w + 1, h => by
    simp only [readLE]
    have h0 := h 0 (Nat.zero_lt_succ w)
    have hrest : readLE m1 (a + 1) w = readLE m2 (a + 1) w :=
      readLE_congr w (fun j hj => by simpa [Nat.add_assoc] using h (1 + j) (by omega))
    simp only [byteAt, Nat.add_zero] at h0 ⊢
    rw [h0, hrest]

private theorem u64At_writeN_disjoint (mem : Mem) (a b : Nat) (v : Val)
    (hfitA : Fits a 8) (hfitB : Fits b 8)
    (hdisj : ∀ q, Within a 8 q → Within b 8 q → False) :
    u64At (fun q => (mem.writeN (addr a) v 8).read q) b =
    u64At (fun q => mem.read q) b := by
  apply readLE_congr 8
  intro j hj
  exact writeN_read_outside_within mem v 8 a hfitA _ (fun hw => hdisj _ hw (by simpa [addr_add_nat_val] using within_of_add hfitB hj))

private theorem u64At_writeN_same (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    u64At (fun q => (mem.writeN (addr a) v 8).read q) a = v.toNat := by
  simpa [u64At, byteAt] using readLE_write8 mem a v hfit

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = 178) (hbound : e.bound = 120)
    (cBase disp : Val)
    (hCalleeC : cBase.toNat + 24 ≤ 2 ^ 64 ∧ ∀ i < 24, X86.canonical (cBase + BitVec.ofNat 64 i) = true)
    (hCalleeName : e.calleeName cBase = "lantern_is_active_validator")
    (hCalleeAuth : ∀ q, (q - cBase).toNat < 24 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hCalleeCodeApart : ∀ q, code e q → ¬((q - cBase).toNat < 24))
    (hdisp : disp = cBase - (e.base + 97#64))
    (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    ∀ (rem idx cursor : Nat) (s0 : Cpu),
      idx + rem = validatorsCount m a →
      cursor = (collectActive a.preset m a.state a.epoch 0 idx).length →
      s0.ms = none → s0.flags.df = false →
      s0.rip = e.base + BitVec.ofNat 64 75 →
      s0.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 →
      s0.regs.get .rbp = addr a.epoch →
      s0.regs.get .r12 = addr a.out →
      s0.regs.get .r13 = addr (validatorAddr m a idx) →
      s0.regs.get .r14 = BitVec.ofNat 64 idx →
      s0.regs.get .r15 = addr (a.out + 24 + 8 * cursor) →
      bytesLoaded (linkedBytes a.preset disp) e.base s0.mem →
      cBytesLoaded cBase s0.mem →
      (∀ q, ¬stack e q → ¬writtenOutput a cursor q → s0.mem.read q = m q) →
      (∀ q, Within a.out 8 q → s0.mem.read q = m q) →
      u64At (fun q => s0.mem.read q) (a.out + 8) = 24 →
      (∀ j, j < cursor →
        u64At (fun q => s0.mem.read q) (a.out + 24 + 8 * j) =
          activeAt a.preset m a.state a.epoch idx j) →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 104#64) = BitVec.ofNat 64 (validatorsCount m a) →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 →
      s0.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 →
      s0.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) →
      ∃ tr sEnd cursorEnd,
        X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr sEnd ∧
        tr.length = loopSteps m a idx rem ∧
        cursorEnd = (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length ∧
        cursorEnd ≤ validatorsCount m a ∧
        sEnd.ms = none ∧ sEnd.flags.df = false ∧
        sEnd.rip = e.base + BitVec.ofNat 64 124 ∧
        sEnd.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
        sEnd.regs.get .r12 = addr a.out ∧
        sEnd.regs.get .r15 = addr (a.out + 24 + 8 * cursorEnd) ∧
        bytesLoaded (linkedBytes a.preset disp) e.base sEnd.mem ∧
        cBytesLoaded cBase sEnd.mem ∧
        (∀ q, ¬stack e q → ¬writtenOutput a cursorEnd q → sEnd.mem.read q = m q) ∧
        (∀ q, Within a.out 8 q → sEnd.mem.read q = m q) ∧
        u64At (fun q => sEnd.mem.read q) (a.out + 8) = 24 ∧
        (∀ j, j < cursorEnd →
          u64At (fun q => sEnd.mem.read q) (a.out + 24 + 8 * j) =
            activeAt a.preset m a.state a.epoch (validatorsCount m a) j) ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
        sEnd.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        (∀ trTail, closes 0 trTail = true → closes 0 (tr ++ trTail) = true) ∧
        (∀ x ∈ observe s0 (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) ∧
        calls e (observe s0 (tr.map Prod.snd)) = List.replicate rem "lantern_is_active_validator" ∧
        dataBytes e false (observe s0 (tr.map Prod.snd)) = (loopReads m a idx rem).filter (pubFilter e) ∧
        dataBytes e true  (observe s0 (tr.map Prod.snd)) = (loopWrites m a idx rem cursor).filter (pubFilter e) := by
  let rsp0 := e.cpu.regs.get .rsp
  have hsfits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hvc_lt := validatorsCount_lt_pow57 hent
  intro rem
  induction rem with
  | zero =>
    intro idx cursor s0 hsum hcur hs0_live hs0_df hs0_rip hs0_rsp hs0_rbp hs0_r12 hs0_r13 hs0_r14
      hs0_r15 hs0_load hs0_cload hs0_out hs0_hdr hs0_off hs0_elems hs0_cnt hs0_rbx hs0_rbp_s
      hs0_r12_s hs0_r13_s hs0_r14_s hs0_r15_s hs0_ret
    have hidx_eq : idx = validatorsCount m a := by omega
    have hf0 : combinedFetch a.preset disp e.base cBase s0 = some i4b :=
      caller_fetch_of_loaded a.preset disp e.base cBase s0 75 i4b hs0_load hs0_rip rfl (by decide)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i4b s0 := ⟨_, rfl⟩
    have hs1_st := step_cmp_reg_mem_q s0 .r14 { base := some .rsp } 4 hs0_live rfl
    rw [← hs1] at hs1_st
    have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 79 := by
      rw [hs1_st.2.2.1, hs0_rip, BitVec.add_assoc]; rfl
    have hEa0 : ({ base := some .rsp } : Ea).addr s0 (s0.rip + BitVec.ofNat 64 4) = rsp0 - 104#64 := by
      dsimp only [Ea.addr, Ea.offset]; rw [hs0_rsp]; simp [rsp0]
    have hs1_cc : X86.Cc.ae.eval s1.flags = true := by
      rw [hs1_st.2.2.2.1, cc_ae_sub_q, hEa0, hs0_r14, hs0_cnt, hidx_eq]
      simp [BitVec.toNat_ofNat]
    have hf1 : combinedFetch a.preset disp e.base cBase s1 = some i4f :=
      caller_fetch_of_loaded a.preset disp e.base cBase s1 79 i4f (by rw [hs1_st.2.1]; exact hs0_load) hs1_rip rfl (by decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i4f s1 := ⟨_, rfl⟩
    have hcan7c : X86.canonical (s1.rip + BitVec.ofNat 64 2 + 0x2b#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc,
        show (79#64 : Val) + (BitVec.ofNat 64 2 + 0x2b#64) = BitVec.ofNat 64 124 from rfl]
      exact bytesLoaded_canonical_at hs0_load 124 (by rw [linkedBytes_size]; decide)
    have hs2_eq := X86.step_jcc .ae 0x2b#64 (s := s1) (len := 2) (by simp [X86.Live, hs1_st.1]) (fun _ => hcan7c)
    rw [← hs2] at hs2_eq
    have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 124 := by
      rw [hs2_eq]; dsimp only; rw [hs1_cc]
      simp only [↓reduceIte, hs1_rip, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq]; dsimp only; rw [hs1_st.2.1]
    let tr : List (Val × Instr) := [(s0.rip, i4b), (s1.rip, i4f)]
    have hrun : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 tr s2 :=
      .step hs0_live hf0 (by rw [← hs1]; exact .step hs1_st.1 hf1 (by rw [← hs2]; exact .nil (s := s2)))
    have hobs : observe s0 (tr.map Prod.snd) = [(s0, i4b), (s1, i4f)] := by
      dsimp only [tr, observe, List.map]; rw [← hs1]
    have hclen : cursor ≤ validatorsCount m a := by
      rw [hcur, hidx_eq]; exact collectActive_length_le a.preset m a.state a.epoch 0 (validatorsCount m a)
    refine ⟨tr, s2, cursor, hrun, rfl, by rw [hcur, hidx_eq], hclen,
      by rw [hs2_eq]; exact hs1_st.1,
      by rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.1]; simpa [X86.Flags.sub, X86.Flags.fromResult] using hs0_df,
      hs2_rip,
      by rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_rsp],
      by rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r12],
      by rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r15],
      by rw [hs2_mem]; exact hs0_load,
      by rw [hs2_mem]; exact hs0_cload,
      by intro q h1 h2; rw [hs2_mem]; exact hs0_out q h1 h2,
      by intro q hq; rw [hs2_mem]; exact hs0_hdr q hq,
      by simp only [hs2_mem]; exact hs0_off,
      by intro j hj; rw [← hidx_eq]; simp only [hs2_mem]; exact hs0_elems j hj,
      by rw [hs2_mem]; exact hs0_rbx,
      by rw [hs2_mem]; exact hs0_rbp_s,
      by rw [hs2_mem]; exact hs0_r12_s,
      by rw [hs2_mem]; exact hs0_r13_s,
      by rw [hs2_mem]; exact hs0_r14_s,
      by rw [hs2_mem]; exact hs0_r15_s,
      by rw [hs2_mem]; exact hs0_ret,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro trTail htl
      apply (closes_append_nocall 0 tr trTail _).trans htl
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> exact ⟨rfl, rfl⟩
    · rw [hobs]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · rw [hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs1_st.2.2.2.2, hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
    · rw [hobs]
      apply calls_eq_nil_of_no_call
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> rfl
    · rw [hobs]
      have hF8 := stack_slot_filter_nil e hbound hsfits (off := 8) (by decide)
      have hA8 : s0.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) := hs0_rsp
      have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
      simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
        dataAccesses, operandAccess, Size.bytes, i4b, i4f, Ea.addr, Ea.offset, hAddZ, hA8,
        show (false = true) = False from by decide,
        Option.getD_some, DataAccess.addresses,
        show (false == false) = true from rfl, ↓reduceIte, hF8, loopReads, List.filter_nil]
    · rw [hobs]
      simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
        dataAccesses, operandAccess, Size.bytes, i4b, i4f,
        show (false = true) = False from by decide,
        Option.getD_some, show (false == true) = false from rfl, ↓reduceIte,
        loopWrites, List.filter_nil]
  | succ rem ih =>
    intro idx cursor s0 hsum hcur hs0_live hs0_df hs0_rip hs0_rsp hs0_rbp hs0_r12 hs0_r13 hs0_r14
      hs0_r15 hs0_load hs0_cload hs0_out hs0_hdr hs0_off hs0_elems hs0_cnt hs0_rbx hs0_rbp_s
      hs0_r12_s hs0_r13_s hs0_r14_s hs0_r15_s hs0_ret
    have hidx_lt : idx < validatorsCount m a := by omega
    have hcur_le : cursor ≤ idx := by
      rw [hcur]; exact collectActive_length_le a.preset m a.state a.epoch 0 idx
    -- Step 0: cmpq (%rsp), %r14
    have hf0 : combinedFetch a.preset disp e.base cBase s0 = some i4b :=
      caller_fetch_of_loaded a.preset disp e.base cBase s0 75 i4b hs0_load hs0_rip rfl (by decide)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i4b s0 := ⟨_, rfl⟩
    have hs1_st := step_cmp_reg_mem_q s0 .r14 { base := some .rsp } 4 hs0_live rfl
    rw [← hs1] at hs1_st
    have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 79 := by
      rw [hs1_st.2.2.1, hs0_rip, BitVec.add_assoc]; rfl
    have hEa0 : ({ base := some .rsp } : Ea).addr s0 (s0.rip + BitVec.ofNat 64 4) = rsp0 - 104#64 := by
      dsimp only [Ea.addr, Ea.offset]; rw [hs0_rsp]; simp [rsp0]
    have hs1_cc : X86.Cc.ae.eval s1.flags = false := by
      rw [hs1_st.2.2.2.1, cc_ae_sub_q, hEa0, hs0_r14, hs0_cnt,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : validatorsCount m a < 2 ^ 64)]
      exact decide_eq_false (by omega)
    -- Step 1: jae 0x2b (not taken)
    have hf1 : combinedFetch a.preset disp e.base cBase s1 = some i4f :=
      caller_fetch_of_loaded a.preset disp e.base cBase s1 79 i4f (by rw [hs1_st.2.1]; exact hs0_load) hs1_rip rfl (by decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i4f s1 := ⟨_, rfl⟩
    have hs2_eq := X86.step_jcc .ae 0x2b#64 (s := s1) (len := 2) (by simp [X86.Live, hs1_st.1])
      (fun h => by rw [hs1_cc] at h; cases h)
    rw [← hs2] at hs2_eq
    have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 81 := by
      rw [hs2_eq]; dsimp only; rw [hs1_cc]
      simp only [Bool.false_eq_true, ↓reduceIte, hs1_rip, BitVec.add_assoc]; rfl
    have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_st.1
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq]; dsimp only; rw [hs1_st.2.1]
    have hs2_rsp : s2.regs.get .rsp = rsp0 - 104#64 := by
      rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_rsp]
    have hs2_df : s2.flags.df = false := by
      rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.1]; simpa [X86.Flags.sub, X86.Flags.fromResult] using hs0_df
    -- Step 2: mov %r13, %rdi
    have hf2 : combinedFetch a.preset disp e.base cBase s2 = some i51 :=
      caller_fetch_of_loaded a.preset disp e.base cBase s2 81 i51 (by rw [hs2_mem]; exact hs0_load) hs2_rip rfl (by decide)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i51 s2 := ⟨_, rfl⟩
    have hs3_st := step_mov_reg_reg_q s2 .rdi .r13 3 hs2_live
    rw [← hs3] at hs3_st
    have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 84 := by
      rw [hs3_st.2.2.1, hs2_rip, BitVec.add_assoc]; rfl
    have hs3_rdi : s3.regs.get .rdi = addr (validatorAddr m a idx) := by
      rw [hs3_st.2.2.2.2.1]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r13]
    -- Step 3: mov %rbp, %rsi
    have hf3 : combinedFetch a.preset disp e.base cBase s3 = some i54 :=
      caller_fetch_of_loaded a.preset disp e.base cBase s3 84 i54 (by rw [hs3_st.2.1, hs2_mem]; exact hs0_load) hs3_rip rfl (by decide)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i54 s3 := ⟨_, rfl⟩
    have hs4_st := step_mov_reg_reg_q s3 .rsi .rbp 3 hs3_st.1
    rw [← hs4] at hs4_st
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 87 := by
      rw [hs4_st.2.2.1, hs3_rip, BitVec.add_assoc]; rfl
    have hs4_rsi : s4.regs.get .rsi = addr a.epoch := by
      rw [hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.2 .rbp (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_rbp]
    -- Step 4: lea 32(%rsp), %rdx
    have hf4 : combinedFetch a.preset disp e.base cBase s4 = some i57 :=
      caller_fetch_of_loaded a.preset disp e.base cBase s4 87 i57 (by rw [hs4_st.2.1, hs3_st.2.1, hs2_mem]; exact hs0_load) hs4_rip rfl (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i57 s4 := ⟨_, rfl⟩
    have hs5_eq := X86.step_lea .q .rdx { base := some .rsp, disp := 32#64 } (s := s4) (len := 5)
      (by simp [X86.Live, hs4_st.1]) rfl
    rw [← hs5] at hs5_eq
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 92 := by
      rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
    have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_st.1
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq]; dsimp only; rw [hs4_st.2.1, hs3_st.2.1, hs2_mem]
    have hs5_df : s5.flags.df = false := by
      rw [hs5_eq]; dsimp only; rw [hs4_st.2.2.2.1, hs3_st.2.2.2.1, hs2_df]
    have hs5_rsp : s5.regs.get .rsp = rsp0 - 104#64 := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs4_st.2.2.2.2.2 .rsp (by decide),
        hs3_st.2.2.2.2.2 .rsp (by decide), hs2_rsp]
    have hs5_rdi : s5.regs.get .rdi = addr (validatorAddr m a idx) := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .rdi (by decide), hs4_st.2.2.2.2.2 .rdi (by decide), hs3_rdi]
    have hs5_rsi : s5.regs.get .rsi = addr a.epoch := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsi (by decide), hs4_rsi]
    have hs5_rdx : s5.regs.get .rdx = rsp0 - 72#64 := by
      rw [hs5_eq]; dsimp only; rw [regs_set_same, Value.writeView_q]
      have h4_rsp : s4.regs.get .rsp = rsp0 - 104#64 := by
        rw [hs4_st.2.2.2.2.2 .rsp (by decide), hs3_st.2.2.2.2.2 .rsp (by decide), hs2_rsp]
      have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
      simp only [Ea.offset, h4_rsp, hAddZ, show (false = true) = False from by decide, ↓reduceIte]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hs5_rbp : s5.regs.get .rbp = addr a.epoch := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .rbp (by decide), hs4_st.2.2.2.2.2 .rbp (by decide),
        hs3_st.2.2.2.2.2 .rbp (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_rbp]
    have hs5_r12 : s5.regs.get .r12 = addr a.out := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .r12 (by decide), hs4_st.2.2.2.2.2 .r12 (by decide),
        hs3_st.2.2.2.2.2 .r12 (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r12]
    have hs5_r13 : s5.regs.get .r13 = addr (validatorAddr m a idx) := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .r13 (by decide), hs4_st.2.2.2.2.2 .r13 (by decide),
        hs3_st.2.2.2.2.2 .r13 (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r13]
    have hs5_r14 : s5.regs.get .r14 = BitVec.ofNat 64 idx := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .r14 (by decide), hs4_st.2.2.2.2.2 .r14 (by decide),
        hs3_st.2.2.2.2.2 .r14 (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r14]
    have hs5_r15 : s5.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by
      rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rdx .r15 (by decide), hs4_st.2.2.2.2.2 .r15 (by decide),
        hs3_st.2.2.2.2.2 .r15 (by decide)]; rw [hs2_eq]; dsimp only; rw [hs1_st.2.2.2.2, hs0_r15]
    -- Step 5: callq rel disp
    have hf5 : combinedFetch a.preset disp e.base cBase s5 = some (i5c disp) :=
      caller_fetch_of_loaded a.preset disp e.base cBase s5 92 (i5c disp) (by rw [hs5_mem]; exact hs0_load) hs5_rip
        (by simp [instrAt]) (by simp [i5c])
    obtain ⟨sC, hsC⟩ : ∃ sC, sC = X86.step (i5c disp) s5 := ⟨_, rfl⟩
    have hsC' : sC = X86.step ⟨.call (.rel disp), 5⟩ s5 := hsC
    have hcTarget : s5.rip + BitVec.ofNat 64 5 + disp = cBase := by
      rw [hs5_rip, BitVec.add_assoc e.base 92#64 5#64, show (92#64 : Val) + 5#64 = 97#64 from rfl,
        hdisp, BitVec.add_comm (e.base + 97#64), BitVec.sub_add_cancel]
    have hcanC : X86.canonical (s5.rip + BitVec.ofNat 64 5 + disp) = true := by
      rw [hcTarget]; simpa using hCalleeC.2 0 (by decide)
    have hsC_eq := X86.step_call_rel disp (s := s5) (len := 5) (by simp [X86.Live, hs5_live]) hcanC
    rw [← hsC'] at hsC_eq
    have hsC_live : sC.ms = none := by rw [hsC_eq]; exact hs5_live
    have hsC_df : sC.flags.df = false := by rw [hsC_eq]; exact hs5_df
    have hsC_rip : sC.rip = cBase := by rw [hsC_eq]; exact hcTarget
    have hsC_rsp : sC.regs.get .rsp = rsp0 - 112#64 := by
      rw [hsC_eq]; dsimp only; rw [regs_set_same, hs5_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hsC_rdi : sC.regs.get .rdi = addr (validatorAddr m a idx) := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .rdi (by decide), hs5_rdi]
    have hsC_rsi : sC.regs.get .rsi = addr a.epoch := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .rsi (by decide), hs5_rsi]
    have hsC_rdx : sC.regs.get .rdx = rsp0 - 72#64 := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .rdx (by decide), hs5_rdx]
    have hsC_rbp : sC.regs.get .rbp = addr a.epoch := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .rbp (by decide), hs5_rbp]
    have hsC_r12 : sC.regs.get .r12 = addr a.out := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .r12 (by decide), hs5_r12]
    have hsC_r13 : sC.regs.get .r13 = addr (validatorAddr m a idx) := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .r13 (by decide), hs5_r13]
    have hsC_r14 : sC.regs.get .r14 = BitVec.ofNat 64 idx := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .r14 (by decide), hs5_r14]
    have hsC_r15 : sC.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by
      rw [hsC_eq]; dsimp only; rw [regs_set_ne _ .rsp .r15 (by decide), hs5_r15]
    have hSlot0 := stack_slot_within hbound hsfits (off := 0) (by decide)
    have hsC_mem_eq : sC.mem = s0.mem.writeN (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat) (e.base + 97#64) 8 := by
      rw [hsC_eq]; dsimp only [X86.Mem.writeSize, X86.Size.bytes]
      rw [hs5_rsp, hs5_rip, hs5_mem, BitVec.add_assoc,
        show (92#64 : Val) + BitVec.ofNat 64 5 = 97#64 from rfl,
        show rsp0 - 104#64 - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0) from by
          dsimp only [rsp0]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc],
        hSlot0.2.1]
    have hwC := write_stack_preserves htext hadm.stackApart hCalleeAuth hadm.stackPerm s0.mem hs0_load hs0_cload
      _ hSlot0.1 hSlot0.2.2 (e.base + 97#64)
    have hsC_load : bytesLoaded (linkedBytes a.preset disp) e.base sC.mem := by rw [hsC_mem_eq]; exact hwC.1
    have hsC_cload : cBytesLoaded cBase sC.mem := by rw [hsC_mem_eq]; exact hwC.2.1
    have hsC_ret_callee : sC.mem.readSize .q (rsp0 - 112#64) = e.base + 97#64 := by
      have hp_eq : rsp0 - 112#64 = addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat := by
        dsimp only [rsp0]; exact hSlot0.2.1.symm
      rw [hp_eq, hsC_mem_eq]
      exact readSize_q_writeN_same s0.mem (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat (e.base + 97#64) hSlot0.1
    -- Callee setup
    let cOutNat := (rsp0 - 72#64).toNat
    let cArgs : Lantern.Reference.IsActiveValidator.Args := ⟨validatorAddr m a idx, a.epoch, cOutNat⟩
    let mC : Lantern.Reference.Memory := fun q => sC.mem.read q
    let eC : Env :=
      { fetch := cFetchFn cBase
        base := cBase
        textSize := 24
        loaded := cBytesLoaded cBase
        valid := True
        calleeName := fun _ => ""
        cpu := sC
        authority := e.authority
        bound := 8
        entryOffset := 0 }
    have hSlot40 := stack_slot_within hbound hsfits (off := 40) (by decide)
    have hcOut_eq : addr cOutNat = rsp0 - 72#64 := by simpa [cOutNat] using hSlot40.2.1
    have hcOut_mod8 : cOutNat % 8 = 0 := by
      have halign : rsp0.toNat % 16 = 8 := hadm.aligned
      have h72 : (72#64 : Val).toNat = 72 := rfl
      have h1 : (rsp0 - 72#64).toNat = rsp0.toNat - 72 := by
        rw [bitvec_sub_toNat_of_le (by rw [h72]; omega), h72]
      dsimp only [cOutNat]; rw [h1]; omega
    have hEntC : Lantern.Reference.IsActiveValidator.spec.entry mC cArgs := by
      refine ⟨validatorAddr_mod8 hent idx, validatorAddr_fits hent hidx_lt, hent.2.2.2.2.2.1,
        hent.2.2.2.2.2.2.1, hcOut_mod8, hSlot40.1, ?_, ?_⟩
      · apply apart_of_disjoint hSlot40.1 (validatorAddr_fits hent hidx_lt) (by decide) (by decide)
        intro q hq1 hq2
        exact (hadm.stackApart q (hSlot40.2.2 q hq1)).2.1 (Or.inr (Or.inl (within_validator_of_lt hidx_lt hq2)))
      · apply apart_of_disjoint hSlot40.1 hent.2.2.2.2.2.2.1 (by decide) (by decide)
        intro q hq1 hq2
        exact (hadm.stackApart q (hSlot40.2.2 q hq1)).2.1 (Or.inr (Or.inr (Or.inl hq2)))
    have hStkC_eq : ∀ q, stack eC q ↔ Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat 8 q := by
      intro q
      have hlow : stackLow eC = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0) := by
        dsimp [stackLow, eC]; rw [hsC_rsp]; dsimp only [rsp0]
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      unfold stack Within; rw [hlow]
      dsimp only [eC]
      have hf := hSlot0.1; unfold Fits at hf
      constructor
      · intro hlt
        have hge : (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat ≤ q.toNat := by
          rcases Nat.lt_or_ge q.toNat (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat with hlt2 | hge
          · have hsub : (q - (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0))).toNat =
                2 ^ 64 + q.toNat - (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat := by
              rw [BitVec.toNat_sub]; omega
            omega
          · exact hge
        have hsub := bitvec_sub_toNat_of_le hge
        refine ⟨hge, by omega⟩
      · rintro ⟨h1, h2⟩
        rw [bitvec_sub_toNat_of_le h1]
        omega
    have hAdmC : Admissible (Lantern.Reference.IsActiveValidator.argsList cArgs)
        (Lantern.Reference.IsActiveValidator.spec.readable mC cArgs)
        (Lantern.Reference.IsActiveValidator.spec.writable mC cArgs) eC mC :=
      { valid := trivial
        loaded := hsC_cload
        live := hsC_live
        pc := by dsimp [eC]; rw [hsC_rip, BitVec.add_zero]
        memory := fun _ => rfl
        argCount := by dsimp [Lantern.Reference.IsActiveValidator.argsList, cArgs]; decide
        argFit := by
          intro x hx
          simp only [Lantern.Reference.IsActiveValidator.argsList, cArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · have h := validatorAddr_fits hent hidx_lt; unfold Fits at h; omega
          · have h := hent.2.2.2.2.2.2.1; unfold Fits at h; omega
          · exact (rsp0 - 72#64).isLt
        argValues := fun i hi => by
          simp only [Lantern.Reference.IsActiveValidator.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · exact hsC_rdi
          · exact hsC_rsi
          · dsimp only [eC, sysvArgRegs, Lantern.Reference.IsActiveValidator.argsList, cArgs]
            change sC.regs.get .rdx = addr cOutNat
            rw [hsC_rdx, hcOut_eq]
        direction := hsC_df
        aligned := by
          dsimp [eC]; rw [hsC_rsp]
          have h112 : (112#64 : Val).toNat = 112 := rfl
          have h1 : (rsp0 - 112#64).toNat = rsp0.toNat - 112 := by
            rw [bitvec_sub_toNat_of_le (by rw [h112]; omega), h112]
          have hal : rsp0.toNat % 16 = 8 := hadm.aligned
          rw [h1]; omega
        stackFits := by
          dsimp [eC]; rw [hsC_rsp]
          have h112 : (112#64 : Val).toNat = 112 := rfl
          have h1 : (rsp0 - 112#64).toNat = rsp0.toNat - 112 := by
            rw [bitvec_sub_toNat_of_le (by rw [h112]; omega), h112]
          rw [h1]; omega
        returnCanonical := by
          dsimp [eC]; rw [hsC_rsp, hsC_ret_callee]
          exact bytesLoaded_canonical_at hs0_load 97 (by rw [linkedBytes_size]; decide)
        stackApart := fun q hstk => by
          have hq0 := (hStkC_eq q).1 hstk
          have hqstk : stack e q := hSlot0.2.2 q hq0
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hCalleeAuth q hc).2.2 (hadm.stackPerm q hqstk).2
          · rintro (hr1 | hr2)
            · exact (hadm.stackApart q hqstk).2.1 (Or.inr (Or.inl (within_validator_of_lt hidx_lt hr1)))
            · exact (hadm.stackApart q hqstk).2.1 (Or.inr (Or.inr (Or.inl hr2)))
          · intro hw
            change Within cArgs.out 8 q at hw
            dsimp only [cArgs, cOutNat, rsp0] at hw
            change Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 40)).toNat 8 q at hw
            rcases stack_slot_apart hbound hsfits 0 40 (by decide) (by decide) (Or.inl (by decide)) with h1 | h2 <;>
              unfold Within at hq0 hw <;> omega
        dataApart := fun q hw hc =>
          (hCalleeAuth q hc).2.2 (hadm.stackPerm q (hSlot40.2.2 q hw)).2
        codePerm := fun q hq => ⟨(hCalleeAuth q hq).1, (hCalleeAuth q hq).2.1⟩
        stackPerm := fun q hq => hadm.stackPerm q (hSlot0.2.2 q ((hStkC_eq q).1 hq))
        readPerm := fun q hq => by
          rcases hq with h1 | h2
          · exact hadm.readPerm q (Or.inr (Or.inl (within_validator_of_lt hidx_lt h1)))
          · exact hadm.readPerm q (Or.inr (Or.inr (Or.inl h2)))
        writePerm := fun q hq => by
          change Within cArgs.out 8 q at hq
          exact hadm.stackPerm q (hSlot40.2.2 q hq) }
    have hfixC : Lantern.X86_64.lantern_is_active_validator.fixEnv eC :=
      ⟨rfl, rfl, rfl, rfl, fun _ => hCalleeC⟩
    have hMC_eq : (∀ q, Within (validatorAddr m a idx) 128 q → mC q = m q) ∧
        (∀ q, Within a.epoch 8 q → mC q = m q) := by
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · have hns : ¬stack e q := fun hs => (hadm.stackApart q hs).2.1 (Or.inr (Or.inl (within_validator_of_lt hidx_lt hq)))
        have hno : ¬Within a.out (listSize m a.out) q := fun ho => by
          have hv := within_validator_of_lt hidx_lt hq
          rcases hent.2.2.2.2.2.2.2.2.2.2.2.1 with h1 | h2 <;> unfold Within at ho hv <;> omega
        dsimp only [mC]; rw [hsC_mem_eq, hwC.2.2 q hns, hs0_out q hns (fun hw => hno (writtenOutput_within (by omega) hw))]
      · have hns : ¬stack e q := fun hs => (hadm.stackApart q hs).2.1 (Or.inr (Or.inr (Or.inl hq)))
        have hno : ¬Within a.out (listSize m a.out) q := fun ho => by
          rcases hent.2.2.2.2.2.2.2.2.2.2.2.2 with h1 | h2 <;> unfold Within at ho hq <;> omega
        dsimp only [mC]; rw [hsC_mem_eq, hwC.2.2 q hns, hs0_out q hns (fun hw => hno (writtenOutput_within (by omega) hw))]
    have hfitV := validatorAddr_fits hent hidx_lt
    have hE_eq : u64At mC a.epoch = u64At m a.epoch :=
      readLE_congr 8 (fun j hj => hMC_eq.2 _ (by
        simpa [addr_add_nat_val] using within_of_add hent.2.2.2.2.2.2.1 hj))
    have hA_eq : u64At mC (validatorAddr m a idx + 104) = u64At m (validatorAddr m a idx + 104) :=
      readLE_congr 8 (fun j hj => hMC_eq.1 _ (by
        have hfit104 : Fits (validatorAddr m a idx + 104) 8 := by unfold Fits at hfitV ⊢; omega
        have hw := within_of_add hfit104 hj
        rw [addr_add_nat_val] at hw
        unfold Within at hw ⊢; omega))
    have hX_eq : u64At mC (validatorAddr m a idx + 112) = u64At m (validatorAddr m a idx + 112) :=
      readLE_congr 8 (fun j hj => hMC_eq.1 _ (by
        have hfit112 : Fits (validatorAddr m a idx + 112) 8 := by unfold Fits at hfitV ⊢; omega
        have hw := within_of_add hfit112 hj
        rw [addr_add_nat_val] at hw
        unfold Within at hw ⊢; omega))
    have hValAct_eq : Lantern.Reference.IsActiveValidator.activeBool mC cArgs =
        isValidatorActive a.preset m a.state a.epoch idx := by
      rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
      unfold isValidatorActive
      rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
      dsimp only [cArgs]
      dsimp only [validatorAddr] at hA_eq hX_eq ⊢
      simp only [hE_eq, hA_eq, hX_eq]
    have hEqC := Lantern.X86_64.lantern_is_active_validator.equal eC mC cArgs hEntC ⟨hfixC, hAdmC, rfl⟩
    obtain ⟨(fc : Cpu), rc, hExecC⟩ := hEqC.1
    obtain ⟨hGuarC, hRetC⟩ := hEqC.2 fc rc hExecC
    rcases hExecC with ⟨trC, hrunC, hclosC, hrc_eq⟩
    have hTI := callee_trace_info cBase sC mC cArgs hsC_cload hCalleeC eC rfl rfl rfl rfl rfl hAdmC hEntC hrunC hclosC
    have hrunC_comb : X86_64.Run (combinedFetch a.preset disp e.base cBase) sC trC fc :=
      run_mono (fetchAt_callee_agree a.preset disp e.base cBase (fun q hq => hCalleeCodeApart q (by
        unfold code; rw [htext]; exact hq))) hrunC
    have hfc_rip : fc.rip = e.base + BitVec.ofNat 64 97 := by
      simpa [eC, hsC_rsp, hsC_ret_callee] using hRetC.1
    have hfc_rsp : fc.regs.get .rsp = rsp0 - 104#64 := by
      have h := hRetC.2.1
      dsimp [eC] at h; rw [h, hsC_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hfc_df : fc.flags.df = false := hRetC.2.2.2
    have hfc_rbp : fc.regs.get .rbp = addr a.epoch := by
      simpa [eC, hsC_rbp] using hRetC.2.2.1 .rbp (by simp [sysvCalleeSaved])
    have hfc_r12 : fc.regs.get .r12 = addr a.out := by
      simpa [eC, hsC_r12] using hRetC.2.2.1 .r12 (by simp [sysvCalleeSaved])
    have hfc_r13 : fc.regs.get .r13 = addr (validatorAddr m a idx) := by
      simpa [eC, hsC_r13] using hRetC.2.2.1 .r13 (by simp [sysvCalleeSaved])
    have hfc_r14 : fc.regs.get .r14 = BitVec.ofNat 64 idx := by
      simpa [eC, hsC_r14] using hRetC.2.2.1 .r14 (by simp [sysvCalleeSaved])
    have hfc_r15 : fc.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by
      simpa [eC, hsC_r15] using hRetC.2.2.1 .r15 (by simp [sysvCalleeSaved])
    have hfc_unch : ∀ q, ¬stack eC q → ¬Within cOutNat 8 q → fc.mem.read q = sC.mem.read q := by
      intro q h1 h2
      have h := hGuarC.unchanged q h2 (fun h => h) h1
      rw [hrc_eq] at h; exact h
    have hfc_nonstk : ∀ q, ¬stack e q → fc.mem.read q = s0.mem.read q := by
      intro q hns
      have h1 : ¬stack eC q := fun hs => hns (hSlot0.2.2 q ((hStkC_eq q).1 hs))
      have h2 : ¬Within cOutNat 8 q := fun hw => hns (hSlot40.2.2 q hw)
      rw [hfc_unch q h1 h2, hsC_mem_eq, hwC.2.2 q hns]
    have hfc_load : bytesLoaded (linkedBytes a.preset disp) e.base fc.mem := by
      refine ⟨hs0_load.1, fun k => ⟨(hs0_load.2 k).1, ?_⟩⟩
      have hk178 : k.val < 178 := by rw [← linkedBytes_size a.preset disp]; exact k.isLt
      have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) :=
        fun hs => (hadm.stackApart _ hs).1 (by
          unfold code; rw [htext, BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]; exact hk178)
      rw [hfc_nonstk _ hns]; exact (hs0_load.2 k).2
    have hfc_cload : cBytesLoaded cBase fc.mem := by
      intro i hi
      have hns : ¬stack e (cBase + BitVec.ofNat 64 i) := by
        intro hs
        have hsub : (cBase + BitVec.ofNat 64 i - cBase).toNat < 24 := by
          rw [BitVec.add_comm cBase, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by rw [cBytes_size] at hi; omega)]
          rw [cBytes_size] at hi; exact hi
        exact (hCalleeAuth _ hsub).2.2 (hadm.stackPerm _ hs).2
      rw [hfc_nonstk _ hns]; exact hs0_cload i hi
    have hfc_slot_keep : ∀ (off : Nat) (hoff : off ≤ 112), 8 ≤ off → (off + 8 ≤ 40 ∨ 48 ≤ off) →
        fc.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) =
        s0.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) := by
      intro off hoff hdisj0 hdisj40
      have hsl := stack_slot_within hbound hsfits (off := off) hoff
      apply readSize_q_congr
      intro j hj
      rw [← hsl.2.1]
      have hq := within_of_add hsl.1 hj
      have hq' : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat 8
          (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat + BitVec.ofNat 64 j) := by
        simpa [addr_add_nat_val] using hq
      have hq0 : ¬stack eC (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat + BitVec.ofNat 64 j) := by
        intro hs
        have hq0' := (hStkC_eq _).1 hs
        have hap := stack_slot_apart hbound hsfits 0 off (by decide) hoff (Or.inl hdisj0)
        rcases hap with h1 | h2 <;> unfold Within at hq0' hq' <;> omega
      have hq40 : ¬Within cOutNat 8 (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat + BitVec.ofNat 64 j) := by
        intro hw
        change Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 40)).toNat 8 _ at hw
        have hap := stack_slot_apart hbound hsfits 40 off (by decide) hoff (by
          rcases hdisj40 with ha | hb
          · exact Or.inr ha
          · exact Or.inl hb)
        rcases hap with h1 | h2 <;> unfold Within at hw hq' <;> omega
      rw [hfc_unch _ hq0 hq40, hsC_mem_eq]
      have h0' : ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0)).toNat 8
          (addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)).toNat + BitVec.ofNat 64 j) := fun hw =>
        hq0 ((hStkC_eq _).2 hw)
      exact writeN_read_outside_within s0.mem (e.base + 97#64) 8 _ hSlot0.1 _ h0'
    have hfc_out32 : fc.mem.readSize .q (rsp0 - 72#64) =
        if isValidatorActive a.preset m a.state a.epoch idx then 1#64 else 0#64 := by
      have hResC := hGuarC.result
      dsimp [Lantern.Reference.IsActiveValidator.spec, Lantern.Reference.IsActiveValidator.result] at hResC
      have hHolds := hResC.2
      rw [hValAct_eq] at hHolds
      rw [hrc_eq] at hHolds
      rw [← hcOut_eq]
      have hread := readSize_q_eq_ofNat_u64At fc.mem (fun q => fc.mem.read q) cOutNat (fun _ => rfl) hSlot40.1
      dsimp only [Contract.project] at hHolds
      rw [hread, hHolds.2]
      cases isValidatorActive a.preset m a.state a.epoch idx <;> rfl
    -- Step 6: cmpq $0, 32(%rsp)
    have hf6 : combinedFetch a.preset disp e.base cBase fc = some i61 :=
      caller_fetch_of_loaded a.preset disp e.base cBase fc 97 i61 hfc_load hfc_rip rfl (by decide)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i61 fc := ⟨_, rfl⟩
    have hs7_st := step_cmp_mem_imm_q fc { base := some .rsp, disp := 32#64 } 0#64 6 hTI.1 rfl
    rw [← hs7] at hs7_st
    have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 103 := by
      rw [hs7_st.2.2.1, hfc_rip, BitVec.add_assoc]; rfl
    have hEa6 : ({ base := some .rsp, disp := 32#64 } : Ea).addr fc (fc.rip + BitVec.ofNat 64 6) = rsp0 - 72#64 := by
      simp [Ea.addr, Ea.offset, hfc_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hs7_cc : X86.Cc.e.eval s7.flags = !(isValidatorActive a.preset m a.state a.epoch idx) := by
      rw [hs7_st.2.2.2.1, trunc_q, cc_e_sub_q, hEa6, hfc_out32]
      cases isValidatorActive a.preset m a.state a.epoch idx <;> decide
    -- Step 7: je +7
    have hf7 : combinedFetch a.preset disp e.base cBase s7 = some i67 :=
      caller_fetch_of_loaded a.preset disp e.base cBase s7 103 i67 (by rw [hs7_st.2.1]; exact hfc_load) hs7_rip rfl (by decide)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i67 s7 := ⟨_, rfl⟩
    have hcan70 : X86.canonical (s7.rip + BitVec.ofNat 64 2 + 7#64) = true := by
      rw [hs7_rip, BitVec.add_assoc, BitVec.add_assoc,
        show (103#64 : Val) + (BitVec.ofNat 64 2 + 7#64) = BitVec.ofNat 64 112 from rfl]
      exact bytesLoaded_canonical_at hfc_load 112 (by rw [linkedBytes_size]; decide)
    have hs8_eq := X86.step_jcc .e 7#64 (s := s7) (len := 2) (by simp [X86.Live, hs7_st.1]) (fun _ => hcan70)
    rw [← hs8] at hs8_eq
    have hFiltSub : ∀ l : List Val,
        (l.filter (fun q => !(decide ((q - sC.regs.get .rsp).toNat < 8)))).filter (pubFilter e) =
        l.filter (pubFilter e) := by
      intro l
      rw [List.filter_filter]
      apply List.filter_congr
      intro q _
      by_cases hlt : (q - sC.regs.get .rsp).toNat < 8
      · have hstkC : stack eC q := by
          unfold stack stackLow
          have hsub8 : sC.regs.get .rsp + 8 - BitVec.ofNat 64 8 = sC.regs.get .rsp := by
            simp [BitVec.add_sub_cancel]
          change (q - (sC.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
          rw [hsub8]; exact hlt
        have hstk : stack e q := hSlot0.2.2 q ((hStkC_eq q).1 hstkC)
        rw [decide_eq_true hlt]; simp [pubFilter, hstk]
      · rw [decide_eq_false hlt]; simp
    have hObsC := hTI.2.2 _ rfl
    have hRdC : dataBytes e false (observe sC (trC.map Prod.snd)) = (iterReads m a idx).filter (pubFilter e) := by
      have h1 : dataBytes e false (observe sC (trC.map Prod.snd)) =
          (((observe sC (trC.map Prod.snd)).flatMap
            (fun x => ((dataAccesses x.2 x.1).getD []).filter (·.write == false))).flatMap
            DataAccess.addresses).filter (pubFilter e) := by
        unfold dataBytes accessList accessOf pubFilter; simp only [List.filter_flatMap]
      rw [h1, ← hFiltSub (((observe sC (trC.map Prod.snd)).flatMap _).flatMap DataAccess.addresses),
        hObsC.2.1]
      dsimp only [iterReads, addr8, cArgs]
      dsimp only [validatorAddr] at hE_eq hA_eq ⊢
      rw [hE_eq]; simp only [hA_eq, List.append_assoc]; rfl
    have hWrC : dataBytes e true (observe sC (trC.map Prod.snd)) = [] := by
      have h1 : dataBytes e true (observe sC (trC.map Prod.snd)) =
          (((observe sC (trC.map Prod.snd)).flatMap
            (fun x => ((dataAccesses x.2 x.1).getD []).filter (·.write == true))).flatMap
            DataAccess.addresses).filter (pubFilter e) := by
        unfold dataBytes accessList accessOf pubFilter; simp only [List.filter_flatMap]
      rw [h1, hObsC.2.2]
      simp only [cArgs]
      have hcOut_eq' : addr cOutNat = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 40) := hcOut_eq
      rw [hcOut_eq']
      exact stack_slot_filter_nil e hbound hsfits (off := 40) (by decide)
    have hCallsC : calls e (observe sC (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => by simp [(hObsC.1 x hx).2])
    let trPre : List (Val × Instr) :=
      [(s0.rip, i4b), (s1.rip, i4f), (s2.rip, i51), (s3.rip, i54), (s4.rip, i57), (s5.rip, i5c disp)]
    have hrPre5 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s5 [(s5.rip, i5c disp)] sC :=
      .step hs5_live hf5 (by rw [← hsC]; exact .nil (s := sC))
    have hrPre4 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s4 [(s4.rip, i57), (s5.rip, i5c disp)] sC :=
      .step hs4_st.1 hf4 (by rw [← hs5]; exact hrPre5)
    have hrPre3 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s3
        [(s3.rip, i54), (s4.rip, i57), (s5.rip, i5c disp)] sC :=
      .step hs3_st.1 hf3 (by rw [← hs4]; exact hrPre4)
    have hrPre2 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s2
        [(s2.rip, i51), (s3.rip, i54), (s4.rip, i57), (s5.rip, i5c disp)] sC :=
      .step hs2_live hf2 (by rw [← hs3]; exact hrPre3)
    have hrPre1 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s1
        [(s1.rip, i4f), (s2.rip, i51), (s3.rip, i54), (s4.rip, i57), (s5.rip, i5c disp)] sC :=
      .step hs1_st.1 hf1 (by rw [← hs2]; exact hrPre2)
    have hrunPre : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0 trPre sC :=
      .step hs0_live hf0 (by rw [← hs1]; exact hrPre1)
    have hobsPre : observe s0 (trPre.map Prod.snd) =
        [(s0, i4b), (s1, i4f), (s2, i51), (s3, i54), (s4, i57), (s5, i5c disp)] := by
      dsimp only [trPre, observe, List.map]; rw [← hs1, ← hs2, ← hs3, ← hs4, ← hs5]
    have hCallsPre : calls e (observe s0 (trPre.map Prod.snd)) = ["lantern_is_active_validator"] := by
      rw [hobsPre]
      simp only [calls, List.filterMap_cons, callName, i4b, i4f, i51, i54, i57, i5c, hcTarget, hCalleeName, List.filterMap_nil]
    have hRdPre : dataBytes e false (observe s0 (trPre.map Prod.snd)) = [] := by
      rw [hobsPre]
      have hF8 := stack_slot_filter_nil e hbound hsfits (off := 8) (by decide)
      have hA8 : s0.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) := hs0_rsp
      have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
      simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
        List.filter_append, dataAccesses, operandAccess, Size.bytes, i4b, i4f, i51, i54, i57, i5c,
        Ea.addr, Ea.offset, hAddZ, hA8,
        show (false = true) = False from by decide,
        Option.getD_some, DataAccess.addresses,
        show (false == false) = true from rfl, show (true == false) = false from rfl,
        ↓reduceIte, hF8]
    have hWrPre : dataBytes e true (observe s0 (trPre.map Prod.snd)) = [] := by
      rw [hobsPre]
      have hF0 := stack_slot_filter_nil e hbound hsfits (off := 0) (by decide)
      have hA0 : s5.regs.get .rsp - 8 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 0) := by
        rw [hs5_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      simp only [dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
        List.filter_append, dataAccesses, operandAccess, Size.bytes, i4b, i4f, i51, i54, i57, i5c,
        hA0, show (false = true) = False from by decide,
        Option.getD_some, DataAccess.addresses,
        show (false == true) = false from rfl, show (true == true) = true from rfl,
        ↓reduceIte, hF0]
    have hUsePre : ∀ x ∈ observe s0 (trPre.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 := by
      rw [hobsPre]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs1_st.2.2.2.2, hs0_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs2_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs3_st.2.2.2.2.2 .rsp (by decide), hs2_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs4_st.2.2.2.2.2 .rsp (by decide), hs3_st.2.2.2.2.2 .rsp (by decide), hs2_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
      · rw [hs5_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
    have hUseC : ∀ x ∈ observe sC (trC.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 := by
      intro x hx
      rw [(hObsC.1 x hx).1, hsC_rsp]
      exact stack_use_sub_le (e.cpu.regs.get .rsp) 112 hsfits (by decide)
    -- Case split on validator activity
    by_cases hact : isValidatorActive a.preset m a.state a.epoch idx = true
    · -- Active branch
      have hcc8F : X86.Cc.e.eval s7.flags = false := by rw [hs7_cc, hact]; rfl
      have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 105 := by
        rw [hs8_eq]; dsimp only; rw [hcc8F]
        simp only [Bool.false_eq_true, ↓reduceIte, hs7_rip, BitVec.add_assoc]; rfl
      have hs8_live : s8.ms = none := by rw [hs8_eq]; exact hs7_st.1
      have hs8_mem : s8.mem = fc.mem := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.1]
      have hs8_df : s8.flags.df = false := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.1]; exact hfc_df
      have hs8_rsp : s8.regs.get .rsp = rsp0 - 104#64 := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_rsp]
      have hs8_rbp : s8.regs.get .rbp = addr a.epoch := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_rbp]
      have hs8_r12 : s8.regs.get .r12 = addr a.out := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r12]
      have hs8_r13 : s8.regs.get .r13 = addr (validatorAddr m a idx) := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r13]
      have hs8_r14 : s8.regs.get .r14 = BitVec.ofNat 64 idx := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r14]
      have hs8_r15 : s8.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r15]
      have hf8 : combinedFetch a.preset disp e.base cBase s8 = some i69 :=
        caller_fetch_of_loaded a.preset disp e.base cBase s8 105 i69 (by rw [hs8_mem]; exact hfc_load) hs8_rip rfl (by decide)
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = X86.step i69 s8 := ⟨_, rfl⟩
      have hs9_st := step_mov_mem_reg_q s8 { base := some .r15 } .r14 3 hs8_live rfl
      rw [← hs9] at hs9_st
      have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 108 := by
        rw [hs9_st.2.2.1, hs8_rip, BitVec.add_assoc]; rfl
      have hEa8 : ({ base := some .r15 } : Ea).addr s8 (s8.rip + BitVec.ofNat 64 3) = addr (a.out + 24 + 8 * cursor) := by
        simp [Ea.addr, Ea.offset, hs8_r15]
      have houtCur_fit : Fits (a.out + 24 + 8 * cursor) 8 := by
        have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf ⊢; omega
      have houtCur_wr : ∀ q, Within (a.out + 24 + 8 * cursor) 8 q → spec.writable m a q := by
        intro q hq; change Within a.out (listSize m a.out) q; unfold Within at hq ⊢; omega
      have hw9 := write_writable_preserves htext hadm.dataApart hCalleeAuth hadm.writePerm hadm.stackApart
        fc.mem hfc_load hfc_cload _ houtCur_fit houtCur_wr (BitVec.ofNat 64 idx)
      have hs9_mem_eq : s9.mem = fc.mem.writeN (addr (a.out + 24 + 8 * cursor)) (BitVec.ofNat 64 idx) 8 := by
        rw [hs9_st.2.1, hEa8, hs8_r14, hs8_mem]
      have hf9 : combinedFetch a.preset disp e.base cBase s9 = some i6c :=
        caller_fetch_of_loaded a.preset disp e.base cBase s9 108 i6c (by rw [hs9_mem_eq]; exact hw9.1) hs9_rip rfl (by decide)
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = X86.step i6c s9 := ⟨_, rfl⟩
      have hs10_st := step_add_reg_imm_q s9 .r15 8#64 4 hs9_st.1
      rw [← hs10] at hs10_st
      have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 112 := by
        rw [hs10_st.2.2.1, hs9_rip, BitVec.add_assoc]; rfl
      have hs10_r15 : s10.regs.get .r15 = addr (a.out + 24 + 8 * (cursor + 1)) := by
        have hadd : a.out + 24 + 8 * cursor + 8 = a.out + 24 + 8 * (cursor + 1) := by omega
        rw [hs10_st.2.2.2.2.1, hs9_st.2.2.2.2, hs8_r15, show (8#64 : Val) = BitVec.ofNat 64 8 from rfl,
          addr_add_nat_val (a.out + 24 + 8 * cursor) 8, hadd]
      have hs10_mem_eq : s10.mem = fc.mem.writeN (addr (a.out + 24 + 8 * cursor)) (BitVec.ofNat 64 idx) 8 := by
        rw [hs10_st.2.1, hs9_mem_eq]
      obtain ⟨trT, sLoop, hrunT, hlenT, hsL_live, hsL_df, hsL_rip, hsL_mem, hsL_rsp, hsL_rbp,
          hsL_r12, hsL_r13, hsL_r14, hsL_r15, htrT_nc, hobsT, hRdT, hWrT⟩ :=
        eval_loop_tail e m a hadm hbound cBase disp s10 idx hs10_st.1
          (by rw [hs10_st.2.2.2.1, hs9_st.2.2.2.1, hs8_df]) hs10_rip
          (by rw [hs10_st.2.2.2.2.2 .rsp (by decide), hs9_st.2.2.2.2, hs8_rsp])
          (by rw [hs10_st.2.2.2.2.2 .r13 (by decide), hs9_st.2.2.2.2, hs8_r13])
          (by rw [hs10_st.2.2.2.2.2 .r14 (by decide), hs9_st.2.2.2.2, hs8_r14])
          (by rw [hs10_mem_eq]; exact hw9.1)
      have hsL_cur : cursor + 1 = (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
        rw [collectActive_succ]; simp only [hact, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, hcur]
      have hsL_out : ∀ q, ¬stack e q → ¬writtenOutput a (cursor + 1) q → sLoop.mem.read q = m q := by
        intro q hns hno
        have hnw : ¬Within (a.out + 24 + 8 * cursor) 8 q := fun h => hno (by
          unfold writtenOutput; unfold Within at h ⊢; omega)
        rw [hsL_mem, hs10_mem_eq, hw9.2.2.1 q hnw, hfc_nonstk q hns]
        exact hs0_out q hns (fun h => hno (by unfold writtenOutput Within at h ⊢; omega))
      have hsL_hdr : ∀ q, Within a.out 8 q → sLoop.mem.read q = m q := by
        intro q hq
        have hnw : ¬Within (a.out + 24 + 8 * cursor) 8 q := by unfold Within at hq ⊢; omega
        have hns : ¬stack e q := fun hs => (hadm.stackApart q hs).2.2 (by
          change Within a.out (listSize m a.out) q; unfold Within at hq ⊢; omega)
        rw [hsL_mem, hs10_mem_eq, hw9.2.2.1 q hnw, hfc_nonstk q hns]; exact hs0_hdr q hq
      have hsL_off : u64At (fun q => sLoop.mem.read q) (a.out + 8) = 24 := by
        have hfit8 : Fits (a.out + 8) 8 := by have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf ⊢; omega
        rw [← hs0_off]; simp only [hsL_mem, hs10_mem_eq]
        rw [u64At_writeN_disjoint fc.mem (a.out + 24 + 8 * cursor) (a.out + 8) _ houtCur_fit hfit8
          (fun q h1 h2 => by unfold Within at h1 h2; omega)]
        apply readLE_congr 8
        intro j hj
        have hns : ¬stack e (addr (a.out + 8 + j)) := fun hs => (hadm.stackApart _ hs).2.2 (by
          have hw := within_of_add hfit8 hj
          rw [addr_add_nat_val] at hw
          change Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega)
        exact hfc_nonstk _ hns
      have hsL_elems : ∀ j, j < cursor + 1 →
          u64At (fun q => sLoop.mem.read q) (a.out + 24 + 8 * j) =
            activeAt a.preset m a.state a.epoch (idx + 1) j := by
        intro j hj
        have hfitJ : Fits (a.out + 24 + 8 * j) 8 := by
          have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf ⊢; omega
        rw [hsL_mem, hs10_mem_eq]
        by_cases hjc : j = cursor
        · subst hjc
          rw [u64At_writeN_same fc.mem _ _ houtCur_fit, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
          have hsuc := collectActive_succ a.preset m a.state a.epoch idx
          simp only [hact, ↓reduceIte] at hsuc
          have hj_len : j < (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
            rw [← hsL_cur]; exact Nat.lt_succ_self _
          rw [activeAt_eq_getElem hj_len]
          simp only [hsuc, hcur]
          simp only [List.getElem_append_right (by omega : (collectActive a.preset m a.state a.epoch 0 idx).length ≤ j), ← hcur, Nat.sub_self, List.getElem_cons_zero]
        · have hjlt : j < cursor := by omega
          rw [u64At_writeN_disjoint fc.mem (a.out + 24 + 8 * cursor) (a.out + 24 + 8 * j) _ houtCur_fit hfitJ
            (fun q h1 h2 => by unfold Within at h1 h2; omega)]
          have hpre : u64At (fun q => fc.mem.read q) (a.out + 24 + 8 * j) =
              u64At (fun q => s0.mem.read q) (a.out + 24 + 8 * j) := by
            apply readLE_congr 8
            intro k hk
            have hns : ¬stack e (addr (a.out + 24 + 8 * j + k)) := fun hs => (hadm.stackApart _ hs).2.2 (by
              have hw := within_of_add hfitJ hk
              rw [addr_add_nat_val] at hw
              change Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega)
            exact hfc_nonstk _ hns
          rw [hpre, hs0_elems j hjlt]
          have hj1 : j < (collectActive a.preset m a.state a.epoch 0 idx).length := by omega
          have hj2 : j < (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
            rw [← hsL_cur]; omega
          rw [activeAt_eq_getElem hj1, activeAt_eq_getElem hj2]
          have hsuc := collectActive_succ a.preset m a.state a.epoch idx
          simp only [hact, ↓reduceIte] at hsuc
          simp only [hsuc]
          rw [List.getElem_append_left hj1]
      have hsL_slot : ∀ (off : Nat) (hoff : off ≤ 112), 8 ≤ off → (off + 8 ≤ 40 ∨ 48 ≤ off) →
          sLoop.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) =
          s0.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) := by
        intro off hoff hdisj0 hdisj40
        have hsl := stack_slot_within hbound hsfits (off := off) hoff
        rw [hsL_mem, hs10_mem_eq, ← hsl.2.1,
          readSize_q_writeN_disjoint fc.mem (a.out + 24 + 8 * cursor) _ _ houtCur_fit hsl.1
            (fun q h1 h2 => (hadm.stackApart q (hsl.2.2 q h2)).2.2 (houtCur_wr q h1)),
          hsl.2.1]
        exact hfc_slot_keep off hoff hdisj0 hdisj40
      obtain ⟨trRest, sEnd, cursorEnd, hrunRest, hlenRest, hcurEnd, hcurLe, hsE_live, hsE_df,
          hsE_rip, hsE_rsp, hsE_r12, hsE_r15, hsE_load, hsE_cload, hsE_out, hsE_hdr, hsE_off,
          hsE_elems, hsE_rbx, hsE_rbp_s, hsE_r12_s, hsE_r13_s, hsE_r14_s, hsE_r15_s, hsE_ret,
          hClosRest, hObsRest, hCallRest, hRdRest, hWrRest⟩ :=
        ih (idx + 1) (cursor + 1) sLoop (by omega) hsL_cur hsL_live hsL_df hsL_rip hsL_rsp
          (by rw [hsL_rbp, hs10_st.2.2.2.2.2 .rbp (by decide), hs9_st.2.2.2.2, hs8_rbp])
          (by rw [hsL_r12, hs10_st.2.2.2.2.2 .r12 (by decide), hs9_st.2.2.2.2, hs8_r12])
          hsL_r13 hsL_r14
          (by rw [hsL_r15, hs10_r15])
          (by rw [hsL_mem, hs10_mem_eq]; exact hw9.1)
          (by rw [hsL_mem, hs10_mem_eq]; exact hw9.2.1)
          hsL_out hsL_hdr hsL_off hsL_elems
          (by rw [show e.cpu.regs.get .rsp - 104#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) from rfl,
                hsL_slot 8 (by decide) (by decide) (by decide)]; exact hs0_cnt)
          (by rw [show e.cpu.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) from rfl,
                hsL_slot 104 (by decide) (by decide) (by decide)]; exact hs0_rbx)
          (by rw [show e.cpu.regs.get .rsp - 16#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) from rfl,
                hsL_slot 96 (by decide) (by decide) (by decide)]; exact hs0_rbp_s)
          (by rw [show e.cpu.regs.get .rsp - 24#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) from rfl,
                hsL_slot 88 (by decide) (by decide) (by decide)]; exact hs0_r12_s)
          (by rw [show e.cpu.regs.get .rsp - 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) from rfl,
                hsL_slot 80 (by decide) (by decide) (by decide)]; exact hs0_r13_s)
          (by rw [show e.cpu.regs.get .rsp - 40#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) from rfl,
                hsL_slot 72 (by decide) (by decide) (by decide)]; exact hs0_r14_s)
          (by rw [show e.cpu.regs.get .rsp - 48#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) from rfl,
                hsL_slot 64 (by decide) (by decide) (by decide)]; exact hs0_r15_s)
          (by rw [show e.cpu.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) from by simp,
                hsL_slot 112 (by decide) (by decide) (by decide)]; simp [hs0_ret])
      let trMid : List (Val × Instr) := [(fc.rip, i61), (s7.rip, i67), (s8.rip, i69), (s9.rip, i6c)]
      have hrMid3 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s9 [(s9.rip, i6c)] s10 :=
        .step hs9_st.1 hf9 (by rw [← hs10]; exact .nil (s := s10))
      have hrMid2 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s8 [(s8.rip, i69), (s9.rip, i6c)] s10 :=
        .step hs8_live hf8 (by rw [← hs9]; exact hrMid3)
      have hrMid1 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s7
          [(s7.rip, i67), (s8.rip, i69), (s9.rip, i6c)] s10 :=
        .step hs7_st.1 hf7 (by rw [← hs8]; exact hrMid2)
      have hrunMid : X86_64.Run (combinedFetch a.preset disp e.base cBase) fc trMid s10 :=
        .step hTI.1 hf6 (by rw [← hs7]; exact hrMid1)
      have hrunAll : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0
          (trPre ++ trC ++ trMid ++ trT ++ trRest) sEnd :=
        run_append (run_append (run_append (run_append hrunPre hrunC_comb) hrunMid) hrunT) hrunRest
      have hlenAll : (trPre ++ trC ++ trMid ++ trT ++ trRest).length = loopSteps m a idx (rem + 1) := by
        simp only [List.length_append, trPre, trMid, List.length_cons, List.length_nil, hTI.2.1, hlenT, hlenRest]
        rw [hE_eq, hA_eq]
        dsimp only [loopSteps]; rw [hact]; simp only [↓reduceIte]
      have hobsAll : observe s0 ((trPre ++ trC ++ trMid ++ trT ++ trRest).map Prod.snd) =
          observe s0 (trPre.map Prod.snd) ++ observe sC (trC.map Prod.snd) ++
          observe fc (trMid.map Prod.snd) ++ observe s10 (trT.map Prod.snd) ++
          observe sLoop (trRest.map Prod.snd) := by
        rw [List.map_append, observe_append, run_foldl_eq (run_append (run_append (run_append hrunPre hrunC_comb) hrunMid) hrunT)]
        rw [List.map_append, observe_append, run_foldl_eq (run_append (run_append hrunPre hrunC_comb) hrunMid)]
        rw [List.map_append, observe_append, run_foldl_eq (run_append hrunPre hrunC_comb)]
        rw [List.map_append, observe_append, run_foldl_eq hrunPre]
      have hobsMid : observe fc (trMid.map Prod.snd) = [(fc, i61), (s7, i67), (s8, i69), (s9, i6c)] := by
        dsimp only [trMid, List.map, observe]; rw [← hs7, ← hs8, ← hs9]
      refine ⟨trPre ++ trC ++ trMid ++ trT ++ trRest, sEnd, cursorEnd, hrunAll, hlenAll,
        hcurEnd, hcurLe, hsE_live, hsE_df, hsE_rip, hsE_rsp, hsE_r12, hsE_r15, hsE_load,
        hsE_cload, hsE_out, hsE_hdr, hsE_off, hsE_elems, hsE_rbx, hsE_rbp_s, hsE_r12_s,
        hsE_r13_s, hsE_r14_s, hsE_r15_s, hsE_ret, ?_, ?_, ?_, ?_, ?_⟩
      · intro trTail htl
        simp only [List.append_assoc]
        apply (closes_append_nocall 0 [(s0.rip, i4b), (s1.rip, i4f), (s2.rip, i51), (s3.rip, i54), (s4.rip, i57)] _
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩)).trans
        dsimp only [closes, isReturn, isCall, i5c]; simp only [Bool.false_eq_true, ↓reduceIte]
        change closes (0 + 1) ([] ++ _) = true; rw [List.nil_append, closes_succ 0 trC _ hclosC]
        apply (closes_append_nocall 0 (trMid ++ trT) _ (by
          intro y hy
          rw [List.mem_append] at hy
          rcases hy with hy1 | hy2
          · simp only [trMid, List.mem_cons, List.not_mem_nil, or_false] at hy1
            rcases hy1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
          · exact htrT_nc y hy2)).trans
        exact hClosRest trTail htl
      · rw [hobsAll]
        simp only [List.mem_append]
        rintro x ((((hx | hx) | hx) | hx) | hx)
        · exact hUsePre x hx
        · exact hUseC x hx
        · rw [hobsMid] at hx
          cases hx with
          | head => rw [hfc_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
          | tail _ hx => cases hx with
            | head => rw [hs7_st.2.2.2.2, hfc_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
            | tail _ hx => cases hx with
              | head => rw [hs8_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
              | tail _ hx => cases hx with
                | head => rw [hs9_st.2.2.2.2, hs8_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
                | tail _ hbot => cases hbot
        · exact (hobsT x hx).2.2
        · exact hObsRest x hx
      · rw [hobsAll, calls_append, calls_append, calls_append, calls_append, hCallsPre, hCallsC, hCallRest]
        have hCallsMid : calls e (observe fc (trMid.map Prod.snd)) = [] := by
          rw [hobsMid]; apply calls_eq_nil_of_no_call
          intro y hy
          cases hy with
          | head => rfl
          | tail _ hy => cases hy with
            | head => rfl
            | tail _ hy => cases hy with
              | head => rfl
              | tail _ hy => cases hy with
                | head => rfl
                | tail _ hbot => cases hbot
        have hCallsT : calls e (observe s10 (trT.map Prod.snd)) = [] :=
          calls_eq_nil_of_no_call e _ (fun y hy => by simp [(hobsT y hy).1])
        rw [hCallsMid, hCallsT]
        simp [List.replicate_succ]
      · rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hRdPre, hRdC, hRdT, hRdRest]
        have hRdMid : dataBytes e false (observe fc (trMid.map Prod.snd)) = [] := by
          erw [hobsMid, dataBytes_cons, dataBytes_cons, dataBytes_cons, dataBytes_cons, dataBytes_nil]
          have hF40 := stack_slot_filter_nil e hbound hsfits (off := 40) (by decide)
          have hA40 : fc.regs.get .rsp + 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 40) := by
            rw [hfc_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
          simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, Size.bytes, i61,
            Ea.addr, Ea.offset, hAddZ, hA40, Option.getD_some,
            show (false = true) = False from by decide,
            List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil, List.append_nil,
            DataAccess.addresses,
            show (false == false) = true from rfl,
            ↓reduceIte, hF40]
        rw [hRdMid]; simp only [List.nil_append, List.append_nil, List.filter_append, loopReads]
      · rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hWrPre, hWrC, hWrT, hWrRest]
        have hWrMid : dataBytes e true (observe fc (trMid.map Prod.snd)) =
            (addr8 (a.out + 24 + 8 * cursor)).filter (pubFilter e) := by
          have w61 : dataBytes e true [(fc, i61)] = [] := by
            simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, Size.bytes, i61,
              show (false = true) = False from by decide,
              Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              List.append_nil,
              show (false == true) = false from rfl, ↓reduceIte]
          have w67 : dataBytes e true [(s7, i67)] = [] := by
            simp only [dataBytes, accessList, accessOf, dataAccesses, i67,
              Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.filter_nil, List.append_nil]
          have w69 : dataBytes e true [(s8, i69)] =
              (addr8 (a.out + 24 + 8 * cursor)).filter (pubFilter e) := by
            have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
            unfold pubFilter
            simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, Size.bytes, i69,
              Ea.addr, Ea.offset, hAddZ, hs8_r15, Option.getD_some,
              show (false = true) = False from by decide,
              List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              List.append_nil, List.nil_append, DataAccess.addresses,
              show (true == true) = true from rfl, ↓reduceIte, addr8]
          have w6c : dataBytes e true [(s9, i6c)] = [] := by
            simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i6c,
              Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.filter_nil, List.append_nil]
          have hd1 := dataBytes_cons e true (fc, i61) [(s7, i67), (s8, i69), (s9, i6c)]
          have hd2 := dataBytes_cons e true (s7, i67) [(s8, i69), (s9, i6c)]
          have hd3 := dataBytes_cons e true (s8, i69) [(s9, i6c)]
          have hd4 := dataBytes_cons e true (s9, i6c) []
          rw [hobsMid, hd1, hd2, hd3, hd4, dataBytes_nil, w61, w67, w69, w6c]
          simp only [List.nil_append, List.append_nil]
        rw [hWrMid]
        simp only [List.nil_append, List.append_nil, ← List.filter_append, loopWrites, hact, ↓reduceIte]
    · -- Inactive branch
      have hactF : isValidatorActive a.preset m a.state a.epoch idx = false := Bool.eq_false_iff.mpr hact
      have hcc8T : X86.Cc.e.eval s7.flags = true := by rw [hs7_cc, hactF]; rfl
      have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 112 := by
        rw [hs8_eq]; dsimp only; rw [hcc8T]
        simp only [↓reduceIte, hs7_rip, BitVec.add_assoc]; rfl
      have hs8_live : s8.ms = none := by rw [hs8_eq]; exact hs7_st.1
      have hs8_mem : s8.mem = fc.mem := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.1]
      have hs8_df : s8.flags.df = false := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.1]; exact hfc_df
      have hs8_rsp : s8.regs.get .rsp = rsp0 - 104#64 := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_rsp]
      have hs8_rbp : s8.regs.get .rbp = addr a.epoch := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_rbp]
      have hs8_r12 : s8.regs.get .r12 = addr a.out := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r12]
      have hs8_r13 : s8.regs.get .r13 = addr (validatorAddr m a idx) := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r13]
      have hs8_r14 : s8.regs.get .r14 = BitVec.ofNat 64 idx := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r14]
      have hs8_r15 : s8.regs.get .r15 = addr (a.out + 24 + 8 * cursor) := by rw [hs8_eq]; dsimp only; rw [hs7_st.2.2.2.2, hfc_r15]
      obtain ⟨trT, sLoop, hrunT, hlenT, hsL_live, hsL_df, hsL_rip, hsL_mem, hsL_rsp, hsL_rbp,
          hsL_r12, hsL_r13, hsL_r14, hsL_r15, htrT_nc, hobsT, hRdT, hWrT⟩ :=
        eval_loop_tail e m a hadm hbound cBase disp s8 idx hs8_live hs8_df hs8_rip hs8_rsp
          hs8_r13 hs8_r14 (by rw [hs8_mem]; exact hfc_load)
      have hsL_cur : cursor = (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
        rw [collectActive_succ, hactF]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, hcur]
      have hsL_out : ∀ q, ¬stack e q → ¬writtenOutput a cursor q → sLoop.mem.read q = m q := by
        intro q hns hno
        rw [hsL_mem, hs8_mem, hfc_nonstk q hns, hs0_out q hns hno]
      have hsL_hdr : ∀ q, Within a.out 8 q → sLoop.mem.read q = m q := by
        intro q hq
        have hns : ¬stack e q := fun hs => (hadm.stackApart q hs).2.2 (by
          change Within a.out (listSize m a.out) q; unfold Within at hq ⊢; omega)
        rw [hsL_mem, hs8_mem, hfc_nonstk q hns]; exact hs0_hdr q hq
      have hsL_off : u64At (fun q => sLoop.mem.read q) (a.out + 8) = 24 := by
        have hfit8 : Fits (a.out + 8) 8 := by have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf ⊢; omega
        rw [← hs0_off, hsL_mem, hs8_mem]
        apply readLE_congr 8
        intro j hj
        have hns : ¬stack e (addr (a.out + 8 + j)) := fun hs => (hadm.stackApart _ hs).2.2 (by
          have hw := within_of_add hfit8 hj
          rw [addr_add_nat_val] at hw
          change Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega)
        exact hfc_nonstk _ hns
      have hsL_elems : ∀ j, j < cursor →
          u64At (fun q => sLoop.mem.read q) (a.out + 24 + 8 * j) =
            activeAt a.preset m a.state a.epoch (idx + 1) j := by
        intro j hj
        have hfitJ : Fits (a.out + 24 + 8 * j) 8 := by
          have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf ⊢; omega
        rw [hsL_mem, hs8_mem]
        have hpre : u64At (fun q => fc.mem.read q) (a.out + 24 + 8 * j) =
            u64At (fun q => s0.mem.read q) (a.out + 24 + 8 * j) := by
          apply readLE_congr 8
          intro k hk
          have hns : ¬stack e (addr (a.out + 24 + 8 * j + k)) := fun hs => (hadm.stackApart _ hs).2.2 (by
            have hw := within_of_add hfitJ hk
            rw [addr_add_nat_val] at hw
            change Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega)
          exact hfc_nonstk _ hns
        have hsuc := collectActive_succ a.preset m a.state a.epoch idx
        simp only [hactF, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hsuc
        rw [hpre, hs0_elems j hj]
        simp only [activeAt, hsuc]
      have hsL_slot : ∀ (off : Nat) (hoff : off ≤ 112), 8 ≤ off → (off + 8 ≤ 40 ∨ 48 ≤ off) →
          sLoop.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) =
          s0.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - off)) := by
        intro off hoff hdisj0 hdisj40
        rw [hsL_mem, hs8_mem]
        exact hfc_slot_keep off hoff hdisj0 hdisj40
      obtain ⟨trRest, sEnd, cursorEnd, hrunRest, hlenRest, hcurEnd, hcurLe, hsE_live, hsE_df,
          hsE_rip, hsE_rsp, hsE_r12, hsE_r15, hsE_load, hsE_cload, hsE_out, hsE_hdr, hsE_off,
          hsE_elems, hsE_rbx, hsE_rbp_s, hsE_r12_s, hsE_r13_s, hsE_r14_s, hsE_r15_s, hsE_ret,
          hClosRest, hObsRest, hCallRest, hRdRest, hWrRest⟩ :=
        ih (idx + 1) cursor sLoop (by omega) hsL_cur hsL_live hsL_df hsL_rip hsL_rsp
          (by rw [hsL_rbp, hs8_rbp]) (by rw [hsL_r12, hs8_r12]) hsL_r13 hsL_r14
          (by rw [hsL_r15, hs8_r15])
          (by rw [hsL_mem, hs8_mem]; exact hfc_load)
          (by rw [hsL_mem, hs8_mem]; exact hfc_cload)
          hsL_out hsL_hdr hsL_off hsL_elems
          (by rw [show e.cpu.regs.get .rsp - 104#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 8) from rfl,
                hsL_slot 8 (by decide) (by decide) (by decide)]; exact hs0_cnt)
          (by rw [show e.cpu.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 104) from rfl,
                hsL_slot 104 (by decide) (by decide) (by decide)]; exact hs0_rbx)
          (by rw [show e.cpu.regs.get .rsp - 16#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 96) from rfl,
                hsL_slot 96 (by decide) (by decide) (by decide)]; exact hs0_rbp_s)
          (by rw [show e.cpu.regs.get .rsp - 24#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 88) from rfl,
                hsL_slot 88 (by decide) (by decide) (by decide)]; exact hs0_r12_s)
          (by rw [show e.cpu.regs.get .rsp - 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 80) from rfl,
                hsL_slot 80 (by decide) (by decide) (by decide)]; exact hs0_r13_s)
          (by rw [show e.cpu.regs.get .rsp - 40#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 72) from rfl,
                hsL_slot 72 (by decide) (by decide) (by decide)]; exact hs0_r14_s)
          (by rw [show e.cpu.regs.get .rsp - 48#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 64) from rfl,
                hsL_slot 64 (by decide) (by decide) (by decide)]; exact hs0_r15_s)
          (by rw [show e.cpu.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 112) from by simp,
                hsL_slot 112 (by decide) (by decide) (by decide)]; simp [hs0_ret])
      let trMid : List (Val × Instr) := [(fc.rip, i61), (s7.rip, i67)]
      have hrMid1 : X86_64.Run (combinedFetch a.preset disp e.base cBase) s7 [(s7.rip, i67)] s8 :=
        .step hs7_st.1 hf7 (by rw [← hs8]; exact .nil (s := s8))
      have hrunMid : X86_64.Run (combinedFetch a.preset disp e.base cBase) fc trMid s8 :=
        .step hTI.1 hf6 (by rw [← hs7]; exact hrMid1)
      have hrunAll : X86_64.Run (combinedFetch a.preset disp e.base cBase) s0
          (trPre ++ trC ++ trMid ++ trT ++ trRest) sEnd :=
        run_append (run_append (run_append (run_append hrunPre hrunC_comb) hrunMid) hrunT) hrunRest
      have hlenAll : (trPre ++ trC ++ trMid ++ trT ++ trRest).length = loopSteps m a idx (rem + 1) := by
        simp only [List.length_append, trPre, trMid, List.length_cons, List.length_nil, hTI.2.1, hlenT, hlenRest]
        rw [hE_eq, hA_eq]
        dsimp only [loopSteps]; rw [hactF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hobsAll : observe s0 ((trPre ++ trC ++ trMid ++ trT ++ trRest).map Prod.snd) =
          observe s0 (trPre.map Prod.snd) ++ observe sC (trC.map Prod.snd) ++
          observe fc (trMid.map Prod.snd) ++ observe s8 (trT.map Prod.snd) ++
          observe sLoop (trRest.map Prod.snd) := by
        rw [List.map_append, observe_append, run_foldl_eq (run_append (run_append (run_append hrunPre hrunC_comb) hrunMid) hrunT)]
        rw [List.map_append, observe_append, run_foldl_eq (run_append (run_append hrunPre hrunC_comb) hrunMid)]
        rw [List.map_append, observe_append, run_foldl_eq (run_append hrunPre hrunC_comb)]
        rw [List.map_append, observe_append, run_foldl_eq hrunPre]
      have hobsMid : observe fc (trMid.map Prod.snd) = [(fc, i61), (s7, i67)] := by
        dsimp only [trMid, List.map, observe]; rw [← hs7]
      refine ⟨trPre ++ trC ++ trMid ++ trT ++ trRest, sEnd, cursorEnd, hrunAll, hlenAll,
        hcurEnd, hcurLe, hsE_live, hsE_df, hsE_rip, hsE_rsp, hsE_r12, hsE_r15, hsE_load,
        hsE_cload, hsE_out, hsE_hdr, hsE_off, hsE_elems, hsE_rbx, hsE_rbp_s, hsE_r12_s,
        hsE_r13_s, hsE_r14_s, hsE_r15_s, hsE_ret, ?_, ?_, ?_, ?_, ?_⟩
      · intro trTail htl
        simp only [List.append_assoc]
        apply (closes_append_nocall 0 [(s0.rip, i4b), (s1.rip, i4f), (s2.rip, i51), (s3.rip, i54), (s4.rip, i57)] _
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩)).trans
        dsimp only [closes, isReturn, isCall, i5c]; simp only [Bool.false_eq_true, ↓reduceIte]
        change closes (0 + 1) ([] ++ _) = true; rw [List.nil_append, closes_succ 0 trC _ hclosC]
        apply (closes_append_nocall 0 (trMid ++ trT) _ (by
          intro y hy
          rw [List.mem_append] at hy
          rcases hy with hy1 | hy2
          · simp only [trMid, List.mem_cons, List.not_mem_nil, or_false] at hy1
            rcases hy1 with rfl | rfl <;> exact ⟨rfl, rfl⟩
          · exact htrT_nc y hy2)).trans
        exact hClosRest trTail htl
      · rw [hobsAll]
        simp only [List.mem_append]
        rintro x ((((hx | hx) | hx) | hx) | hx)
        · exact hUsePre x hx
        · exact hUseC x hx
        · rw [hobsMid] at hx
          cases hx with
          | head => rw [hfc_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
          | tail _ hx => cases hx with
            | head => rw [hs7_st.2.2.2.2, hfc_rsp]; exact stack_use_sub_le (e.cpu.regs.get .rsp) 104 hsfits (by decide)
            | tail _ hbot => cases hbot
        · exact (hobsT x hx).2.2
        · exact hObsRest x hx
      · rw [hobsAll, calls_append, calls_append, calls_append, calls_append, hCallsPre, hCallsC, hCallRest]
        have hCallsMid : calls e (observe fc (trMid.map Prod.snd)) = [] := by
          rw [hobsMid]; apply calls_eq_nil_of_no_call
          intro y hy
          cases hy with
          | head => rfl
          | tail _ hy => cases hy with
            | head => rfl
            | tail _ hbot => cases hbot
        have hCallsT : calls e (observe s8 (trT.map Prod.snd)) = [] :=
          calls_eq_nil_of_no_call e _ (fun y hy => by simp [(hobsT y hy).1])
        rw [hCallsMid, hCallsT]
        simp [List.replicate_succ]
      · rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hRdPre, hRdC, hRdT, hRdRest]
        have hRdMid : dataBytes e false (observe fc (trMid.map Prod.snd)) = [] := by
          erw [hobsMid, dataBytes_cons, dataBytes_cons, dataBytes_nil]
          have hF40 := stack_slot_filter_nil e hbound hsfits (off := 40) (by decide)
          have hA40 : fc.regs.get .rsp + 32#64 = e.cpu.regs.get .rsp - BitVec.ofNat 64 (112 - 40) := by
            rw [hfc_rsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hAddZ : ∀ x : Val, x + 0 = x := fun x => by simp
          simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, Size.bytes, i61,
            Ea.addr, Ea.offset, hAddZ, hA40, Option.getD_some,
            show (false = true) = False from by decide,
            List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil, List.append_nil,
            DataAccess.addresses,
            show (false == false) = true from rfl, ↓reduceIte, hF40]
        rw [hRdMid]; simp only [List.nil_append, List.append_nil, List.filter_append, loopReads]
      · rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hWrPre, hWrC, hWrT, hWrRest]
        have hWrMid : dataBytes e true (observe fc (trMid.map Prod.snd)) = [] := by
          have w61 : dataBytes e true [(fc, i61)] = [] := by
            simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess, Size.bytes, i61,
              show (false = true) = False from by decide,
              Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              List.append_nil,
              show (false == true) = false from rfl, ↓reduceIte]
          have w67 : dataBytes e true [(s7, i67)] = [] := by
            simp only [dataBytes, accessList, accessOf, dataAccesses, i67,
              Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.filter_nil, List.append_nil]
          have hd1 := dataBytes_cons e true (fc, i61) [(s7, i67)]
          have hd2 := dataBytes_cons e true (s7, i67) []
          rw [hobsMid, hd1, hd2, dataBytes_nil, w61, w67]
          rfl
        rw [hWrMid]; simp only [List.nil_append, List.append_nil, loopWrites, hactF, Bool.false_eq_true, ↓reduceIte]


private theorem mem_observe_of_mem_map {c : Cpu} :
    ∀ (l : List Instr) {i : Instr}, i ∈ l → ∃ y ∈ observe c l, y.2 = i
  | [], _, hi => by simp at hi
  | a :: rest, i, hi => by
    simp only [observe]
    rcases List.mem_cons.mp hi with rfl | hrest
    · exact ⟨(c, i), List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy1, hy2⟩ := mem_observe_of_mem_map rest hrest
      exact ⟨y, List.mem_cons_of_mem _ hy1, hy2⟩

private theorem mem_observe_of_mem_trace {c : Cpu} {tr : List (Val × Instr)} {x : Val × Instr}
    (hx : x ∈ tr) : ∃ y ∈ observe c (tr.map Prod.snd), y.2 = x.2 :=
  mem_observe_of_mem_map (tr.map Prod.snd) (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem within_addr8 {a : Nat} (hfit : Fits a 8) {q : Val} (hq : q ∈ addr8 a) : Within a 8 q := by
  simp only [addr8, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  exact within_of_add hfit hj

private theorem within_mono {a na b nb : Nat} (h1 : a ≤ b) (h2 : b + nb ≤ a + na) {q : Val}
    (hq : Within b nb q) : Within a na q := by
  unfold Within at hq ⊢; omega

private theorem validatorsCountOffset_le (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validatorsOffset_le (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_loopReads_gen {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) :
    ∀ idx rem {p : Val}, idx + rem ≤ validatorsCount m a → p ∈ loopReads m a idx rem →
      spec.readable m a p
  | _, 0, _, _, hp => by simp [loopReads] at hp
  | idx, rem + 1, p, hbd, hp => by
    simp only [loopReads, List.mem_append] at hp
    rcases hp with hiter | hrest
    · have hfitE := hent.2.2.2.2.2.2.1
      have hfitV := validatorAddr_fits hent (by omega : idx < validatorsCount m a)
      simp only [iterReads, List.mem_append] at hiter
      rcases hiter with (hE | hA) | hX
      · exact Or.inr (Or.inr (Or.inl (within_addr8 hfitE hE)))
      · refine Or.inr (Or.inl (within_validator_of_lt (by omega : idx < validatorsCount m a) ?_))
        exact within_mono (Nat.le_add_right _ _) (by omega)
          (within_addr8 (by unfold Fits at hfitV ⊢; omega) hA)
      · split at hX
        · simp at hX
        · refine Or.inr (Or.inl (within_validator_of_lt (by omega : idx < validatorsCount m a) ?_))
          exact within_mono (Nat.le_add_right _ _) (by omega)
            (within_addr8 (by unfold Fits at hfitV ⊢; omega) hX)
    · exact within_loopReads_gen hent (idx + 1) rem (by omega) hrest

private theorem within_loopReads {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) {p : Val} (hp : p ∈ loopReads m a 0 (validatorsCount m a)) :
    spec.readable m a p :=
  within_loopReads_gen hent 0 (validatorsCount m a) (by omega) hp

private theorem within_loopWrites_gen {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    ∀ idx rem cursor {p : Val}, cursor + rem ≤ validatorsCount m a →
      p ∈ loopWrites m a idx rem cursor → Within a.out (listSize m a.out) p
  | _, 0, _, _, _, hp => by simp [loopWrites] at hp
  | idx, rem + 1, cursor, p, hbd, hp => by
    have hfitOut : Fits a.out (listSize m a.out) := hent.2.2.2.2.2.2.2.2.2.1
    simp only [loopWrites] at hp
    split at hp
    · rw [List.mem_append] at hp
      rcases hp with hcur | hrest
      · exact within_mono (a := a.out) (na := listSize m a.out) (b := a.out + 24 + 8 * cursor) (nb := 8) (by omega) (by omega)
          (within_addr8 (by unfold Fits at hfitOut ⊢; omega) hcur)
      · exact within_loopWrites_gen hent hlarge (idx + 1) rem (cursor + 1) (by omega) hrest
    · exact within_loopWrites_gen hent hlarge (idx + 1) rem cursor (by omega) hp

private theorem within_loopWrites {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) (hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    {p : Val} (hp : p ∈ loopWrites m a 0 (validatorsCount m a) 0) :
    Within a.out (listSize m a.out) p :=
  within_loopWrites_gen hent hlarge 0 (validatorsCount m a) 0 (by omega) hp

private theorem u64At_writeN_disjoint_elem (mem : Mem) (aout cursorEnd i v : Nat)
    (hfit16 : Fits (aout + 16) 8) (hfitI : Fits (aout + 24 + 8 * i) 8)
    (hs : u64At (fun q => mem.read q) (aout + 24 + 8 * i) = v) :
    u64At (fun q => (mem.writeN (addr (aout + 16)) (BitVec.ofNat 64 cursorEnd) 8).read q)
      (aout + 24 + 8 * i) = v := by
  rw [u64At_writeN_disjoint mem (aout + 16) (aout + 24 + 8 * i) _ hfit16 hfitI
    (fun q h1 h2 => by unfold Within at h1 h2; omega)]
  exact hs

private theorem activeAt_elem_eq_ref (p : Preset) (m : Lantern.Reference.Memory) (state epoch i : Nat)
    (hi : i < (ref p m state epoch).length) :
    activeAt p m state epoch (validatorsCountAt p m state) i = (ref p m state epoch)[i].toNat := by
  have hi_ca : i < (collectActive p m state epoch 0 (validatorsCountAt p m state)).length := by
    rw [← ref_length_eq_collectActive]; exact hi
  exact (activeAt_eq_getElem hi_ca).trans (ref_getElem_toNat p m state epoch i hi).symm

private theorem activeElem_lt_pow64 {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) {i : Nat} (hi : i < (ref a.preset m a.state a.epoch).length) :
    (ref a.preset m a.state a.epoch)[i].toNat < 2 ^ 64 := by
  have hi_ca : i < (collectActive a.preset m a.state a.epoch 0 (validatorsCountAt a.preset m a.state)).length := by
    rw [← ref_length_eq_collectActive]; exact hi
  have hvc := validatorsCount_lt_pow57 hent
  have hmem_bd := collectActive_mem_bounds a.preset m a.state a.epoch 0 (validatorsCountAt a.preset m a.state) _
    (List.getElem_mem hi_ca)
  rw [ref_getElem_toNat a.preset m a.state a.epoch i hi]
  unfold validatorsCount at hvc
  omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120)
    (hCP : HasCalleePreset e a.preset) :
    ∃ f tr,
      Exec e f (project e f tr) ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f ∧
      tr.length = expectedSteps m a ∧
      (project e f tr).reads = expectedReads e m a ∧
      (project e f tr).writes = expectedWrites e m a ∧
      (project e f tr).calls = expectedCalls m a := by
  rcases hCP with ⟨htext, heo, _, cBase, _hdisp_rel, hcBase_fit, hcanC, hCalleeName, hCalleeAuth,
    hCalleeCodeApart, hfetch_eq, hloaded_eq⟩
  let disp := cBase - (e.base + 97#64)
  have hload_both : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧ cBytesLoaded cBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded_eq] at hl; exact hl
  obtain ⟨s16, trP, hrunP, _hlenP, hs16_live, hs16_rip, hs16_df, hs16_cc, hs16_rsp,
      _hs16_rbx, hs16_rbp, hs16_r12, hs16_r13, _hs16_rcx, hs16_cnt,
      hs16_rbx_s, hs16_rbp_s, hs16_r12_s, hs16_r13_s, hs16_r14_s, hs16_r15_s, hs16_ret,
      hs16_load, hs16_cload, hs16_mem, hObsP, hRdP, hWrP⟩ :=
    eval_prol_pre e m a hent hadm htext heo hbound cBase disp hCalleeAuth hload_both.1 hload_both.2
  have hCallsP : calls e (observe e.cpu (trP.map Prod.snd)) = [] :=
    calls_eq_nil_of_no_call e _ (fun x hx => (hObsP x hx).1)
  have hUseP : ∀ x ∈ observe e.cpu (trP.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 :=
    fun x hx => (hObsP x hx).2.2
  have hfitState := hent.2.1
  have hOutMin : 8 ≤ listSize m a.out := hent.2.2.2.2.2.2.2.2.1
  have hfitOut : Fits a.out (listSize m a.out) := hent.2.2.2.2.2.2.2.2.2.1
  by_cases hsmall : listSize m a.out < 24 + 8 * validatorsCount m a
  · obtain ⟨trT, f, hrunT, hlenT, hClosT, hf_mem, hf_rax, hf_ret, hObsT, hRdT, hWrT⟩ :=
      eval_tooSmall e m a hadm hbound cBase disp s16 hs16_live hs16_df hs16_rip hs16_rsp
        hs16_cc hs16_load hs16_rbx_s hs16_rbp_s hs16_r12_s hs16_r13_s hs16_r14_s hs16_r15_s hs16_ret hsmall
    let tr := trP ++ trT
    have hrunAll : X86_64.Run e.fetch e.cpu tr f := by
      rw [hfetch_eq]; exact run_append hrunP hrunT
    have hClosAll : closes 0 tr = true :=
      (closes_append_nocall 0 trP trT (fun x hx => by
        obtain ⟨y, hy1, hy2⟩ := mem_observe_of_mem_trace hx
        rw [← hy2]; exact ⟨(hObsP y hy1).1, (hObsP y hy1).2.1⟩)).trans hClosT
    have hobsAll : observe e.cpu (tr.map Prod.snd) =
        observe e.cpu (trP.map Prod.snd) ++ observe s16 (trT.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrunP]
    have hStk : (project e f tr).stack ≤ 120 := by
      dsimp only [project]
      apply stackUse_le_of_all
      rw [hobsAll]; intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hUseP x hx
      · exact (hObsT x hx).2
    have hReads : (project e f tr).reads = expectedReads e m a := by
      dsimp only [project, expectedReads]
      rw [hobsAll, dataBytes_append, hRdP, hRdT, List.append_nil]
      simp only [hsmall, ↓reduceIte]
    have hWrites : (project e f tr).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites]
      rw [hobsAll, dataBytes_append, hWrP, hWrT, List.append_nil]
      simp only [hsmall, ↓reduceIte]
    have hCalls : (project e f tr).calls = expectedCalls m a := by
      dsimp only [project, expectedCalls]
      rw [hobsAll, calls_append, hCallsP, calls_eq_nil_of_no_call e _ (fun x hx => (hObsT x hx).1),
        List.append_nil]
      simp only [hsmall, ↓reduceIte]
    have hLen : tr.length = expectedSteps m a := by
      simp only [tr, List.length_append, _hlenP, hlenT, expectedSteps, hsmall, ↓reduceIte]
    have hGuar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
      { result := by
          dsimp only [spec, GetActiveValidatorIndices.spec]
          rw [result_tooSmall hsmall]
          refine ⟨by dsimp only [project]; rw [hf_rax]; rfl, ?_⟩
          intro q hq _
          dsimp only [project]
          rw [hf_mem]
          exact hs16_mem q (fun hStack => (hadm.stackApart q hStack).2.2 hq)
        writes := by
          intro p hp
          rw [hWrites] at hp
          dsimp only [expectedWrites] at hp
          simp only [hsmall, ↓reduceIte, List.not_mem_nil] at hp
        reads := by
          intro p hp
          rw [hReads] at hp
          dsimp only [expectedReads] at hp
          simp only [hsmall, ↓reduceIte, List.mem_filter, List.mem_append] at hp
          rcases hp.1 with (h1 | h2) | h3
          · exact Or.inl (Or.inl (within_mono (Nat.le_add_right _ _)
              (by have := validatorsCountOffset_le a.preset; omega)
              (within_addr8 (by unfold Fits at hfitState ⊢; have := validatorsCountOffset_le a.preset; omega) h1)))
          · exact Or.inl (Or.inl (within_mono (Nat.le_add_right _ _)
              (by have := validatorsOffset_le a.preset; omega)
              (within_addr8 (by unfold Fits at hfitState ⊢; have := validatorsOffset_le a.preset; omega) h2)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (within_addr8 (by unfold Fits at hfitOut ⊢; omega) h3))))
        unchanged := fun q _ _ hns => by
          dsimp only [project]; rw [hf_mem]; exact hs16_mem q hns
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          rw [hCalls] at hc
          dsimp only [expectedCalls] at hc
          simp only [hsmall, ↓reduceIte, List.not_mem_nil] at hc
        stack := by dsimp only [project]; exact hStk
        steps := by dsimp only [project]; rw [hLen]; exact expectedSteps_le m a
        effects := rfl }
    exact ⟨f, tr, ⟨tr, hrunAll, hClosAll, rfl⟩, hGuar, hf_ret, hLen, hReads, hWrites, hCalls⟩
  · have hlarge : 24 + 8 * validatorsCount m a ≤ listSize m a.out := Nat.not_lt.mp hsmall
    obtain ⟨trS, s20, hrunS, hlenS, hs20_live, hs20_df, hs20_rip, hs20_rsp, hs20_rbp, hs20_r12,
        hs20_r13, hs20_r14, hs20_r15, hs20_load, hs20_cload, hs20_out, hs20_hdr, hs20_off,
        hs20_cnt, hs20_rbx, hs20_rbp_s, hs20_r12_s, hs20_r13_s, hs20_r14_s, hs20_r15_s, hs20_ret,
        hObsS, hRdS, hWrS⟩ :=
      eval_setup e m a hent hadm htext hbound cBase disp hCalleeAuth s16
        hs16_live hs16_df hs16_rip hs16_rsp hs16_rbp hs16_r12 hs16_r13 hs16_cc
        hs16_load hs16_cload hs16_mem hs16_cnt hs16_rbx_s hs16_rbp_s hs16_r12_s
        hs16_r13_s hs16_r14_s hs16_r15_s hs16_ret hlarge
    have hCallsS : calls e (observe s16 (trS.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ (fun x hx => (hObsS x hx).1)
    have hUseS : ∀ x ∈ observe s16 (trS.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 :=
      fun x hx => (hObsS x hx).2.2
    obtain ⟨trL, sEnd, cursorEnd, hrunL, hlenL, hcurEnd, hcurLe, hsE_live, hsE_df,
        hsE_rip, hsE_rsp, hsE_r12, hsE_r15, hsE_load, hsE_cload, hsE_out, hsE_hdr, hsE_off,
        hsE_elems, hsE_rbx, hsE_rbp_s, hsE_r12_s, hsE_r13_s, hsE_r14_s, hsE_r15_s, hsE_ret,
        hClosL, hObsL, hCallL, hRdL, hWrL⟩ :=
      eval_loop e m a hent hadm htext hbound cBase disp ⟨hcBase_fit, hcanC⟩ hCalleeName
        hCalleeAuth hCalleeCodeApart rfl hlarge (validatorsCount m a) 0 0 s20
        (Nat.zero_add _) (by simp [collectActive]) hs20_live hs20_df hs20_rip hs20_rsp
        hs20_rbp hs20_r12 hs20_r13 hs20_r14 hs20_r15 hs20_load hs20_cload
        hs20_out hs20_hdr hs20_off (fun j hj => absurd hj (Nat.not_lt_zero j))
        hs20_cnt hs20_rbx hs20_rbp_s hs20_r12_s hs20_r13_s hs20_r14_s hs20_r15_s hs20_ret
    obtain ⟨trE, f, hrunE, hlenE, hClosE, hf_mem, hf_rax, hf_ret, hObsE, hRdE, hWrE⟩ :=
      eval_epil e m a hent hadm htext hbound cBase disp sEnd cursorEnd hcurLe
        hsE_live hsE_df hsE_rip hsE_rsp hsE_r12 hsE_r15 hsE_load
        hsE_rbx hsE_rbp_s hsE_r12_s hsE_r13_s hsE_r14_s hsE_r15_s hsE_ret hlarge
    let tr := trP ++ trS ++ trL ++ trE
    have hrunAll : X86_64.Run e.fetch e.cpu tr f := by
      rw [hfetch_eq]
      exact run_append (run_append (run_append hrunP hrunS) hrunL) hrunE
    have hClosAll : closes 0 tr = true := by
      simp only [tr, List.append_assoc]
      apply (closes_append_nocall 0 trP _ (fun x hx => by
        obtain ⟨y, hy1, hy2⟩ := mem_observe_of_mem_trace hx
        rw [← hy2]; exact ⟨(hObsP y hy1).1, (hObsP y hy1).2.1⟩)).trans
      apply (closes_append_nocall 0 trS _ (fun x hx => by
        obtain ⟨y, hy1, hy2⟩ := mem_observe_of_mem_trace hx
        rw [← hy2]; exact ⟨(hObsS y hy1).1, (hObsS y hy1).2.1⟩)).trans
      exact hClosL trE hClosE
    have hobsAll : observe e.cpu (tr.map Prod.snd) =
        observe e.cpu (trP.map Prod.snd) ++ observe s16 (trS.map Prod.snd) ++
        observe s20 (trL.map Prod.snd) ++ observe sEnd (trE.map Prod.snd) := by
      dsimp only [tr]
      rw [List.map_append, observe_append, run_foldl_eq (run_append (run_append hrunP hrunS) hrunL)]
      rw [List.map_append, observe_append, run_foldl_eq (run_append hrunP hrunS)]
      rw [List.map_append, observe_append, run_foldl_eq hrunP]
    have hStk : (project e f tr).stack ≤ 120 := by
      dsimp only [project]
      apply stackUse_le_of_all
      rw [hobsAll]; simp only [List.mem_append]
      rintro x (((hx | hx) | hx) | hx)
      · exact hUseP x hx
      · exact hUseS x hx
      · exact hObsL x hx
      · exact (hObsE x hx).2
    have hReads : (project e f tr).reads = expectedReads e m a := by
      dsimp only [project, expectedReads]
      rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append,
        hRdP, hRdS, hRdL, hRdE]
      simp only [hsmall, ↓reduceIte, List.append_nil, ← List.filter_append]
    have hWrites : (project e f tr).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites]
      rw [hobsAll, dataBytes_append, dataBytes_append, dataBytes_append,
        hWrP, hWrS, hWrL, hWrE]
      simp only [hsmall, ↓reduceIte, List.nil_append, ← List.filter_append]
    have hCalls : (project e f tr).calls = expectedCalls m a := by
      dsimp only [project, expectedCalls]
      rw [hobsAll, calls_append, calls_append, calls_append,
        hCallsP, hCallsS, hCallL, calls_eq_nil_of_no_call e _ (fun x hx => (hObsE x hx).1)]
      simp only [hsmall, ↓reduceIte, List.append_nil, List.nil_append]
    have hLen : tr.length = expectedSteps m a := by
      simp only [tr, List.length_append, _hlenP, hlenS, hlenL, hlenE, expectedSteps, hsmall, ↓reduceIte]
    have hfitOut16 : Fits (a.out + 16) 8 := by
      unfold Fits at hfitOut ⊢; omega
    have hGuar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
      { result := by
          dsimp only [spec, GetActiveValidatorIndices.spec]
          rw [result_ok hlarge]
          dsimp only [project]
          refine ⟨by rw [hf_rax]; rfl, ?_, ?_, ?_, ?_, ?_⟩
          · refine ⟨GetActiveValidatorIndices.u64At_lt m a.out, ?_⟩
            change u64At (fun q => f.mem.read q) a.out = listSize m a.out
            have hfit0 : Fits a.out 8 := by unfold Fits at hfitOut ⊢; omega
            rw [hf_mem, u64At_writeN_disjoint sEnd.mem (a.out + 16) a.out _ hfitOut16 hfit0
              (fun q h1 h2 => by unfold Within at h1 h2; omega)]
            exact readLE_congr 8 (fun j hj => hsE_hdr _ (by simpa [addr_add_nat_val] using within_of_add hfit0 hj))
          · change u64At (fun q => f.mem.read q) (a.out + 8) = 24
            have hfit8 : Fits (a.out + 8) 8 := by unfold Fits at hfitOut ⊢; omega
            rw [hf_mem, u64At_writeN_disjoint sEnd.mem (a.out + 16) (a.out + 8) _ hfitOut16 hfit8
              (fun q h1 h2 => by unfold Within at h1 h2; omega)]
            exact hsE_off
          · change u64At (fun q => f.mem.read q) (a.out + 16) = (ref a.preset m a.state a.epoch).length
            have hvc := validatorsCount_lt_pow57 hent
            rw [hf_mem, u64At_writeN_same sEnd.mem (a.out + 16) _ hfitOut16, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : cursorEnd < 2 ^ 64), hcurEnd]
            exact (ref_length_eq_collectActive a.preset m a.state a.epoch).symm
          · intro q hq hUnwritten
            have hfLen : (ref a.preset m a.state a.epoch).length = cursorEnd :=
              (ref_length_eq_collectActive a.preset m a.state a.epoch).trans hcurEnd.symm
            rw [hfLen] at hUnwritten
            rw [hf_mem, writeN_read_outside_within sEnd.mem (BitVec.ofNat 64 cursorEnd)
              8 (a.out + 16) hfitOut16 q (fun hw => hUnwritten (by
                unfold writtenOutput; unfold Within at hw ⊢; omega))]
            exact hsE_out q (fun hStack => (hadm.stackApart q hStack).2.2 hq) hUnwritten
          · intro i
            refine ⟨by simpa [Fin.getElem_fin] using activeElem_lt_pow64 hent i.isLt, ?_⟩
            have hi_ca : i.val < (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length := by
              dsimp only [validatorsCount]
              rw [← ref_length_eq_collectActive]; exact i.isLt
            have hi_cur : i.val < cursorEnd := by rw [hcurEnd]; exact hi_ca
            have hfitI : Fits (a.out + 24 + 8 * i.val) 8 := by
              unfold Fits at hfitOut ⊢; omega
            have hmem_eq : u64At (fun q => f.mem.read q) (a.out + 24 + 8 * i.val) =
                activeAt a.preset m a.state a.epoch (validatorsCountAt a.preset m a.state) i.val := by
              rw [hf_mem]
              exact u64At_writeN_disjoint_elem sEnd.mem a.out cursorEnd i.val _ hfitOut16 hfitI
                (hsE_elems i.val hi_cur)
            rw [Fin.getElem_fin]
            exact hmem_eq.trans (activeAt_elem_eq_ref a.preset m a.state a.epoch i.val i.isLt)
        writes := by
          intro p hp
          rw [hWrites] at hp
          dsimp only [expectedWrites] at hp
          simp only [hsmall, ↓reduceIte, List.mem_filter, List.mem_append] at hp
          rcases hp.1 with (h1 | h2) | h3
          · left; change Within a.out (listSize m a.out) p
            exact within_mono (Nat.le_add_right _ _) (by omega)
              (within_addr8 (by unfold Fits at hfitOut ⊢; omega) h1)
          · left; change Within a.out (listSize m a.out) p
            exact within_loopWrites hent hlarge h2
          · left; change Within a.out (listSize m a.out) p
            exact within_mono (Nat.le_add_right _ _) (by omega)
              (within_addr8 (by unfold Fits at hfitOut ⊢; omega) h3)
        reads := by
          intro p hp
          rw [hReads] at hp
          dsimp only [expectedReads] at hp
          simp only [hsmall, ↓reduceIte, List.mem_filter, List.mem_append] at hp
          rcases hp.1 with ((h1 | h2) | h3) | h4
          · left; exact Or.inl (within_mono (Nat.le_add_right _ _)
              (by have := validatorsCountOffset_le a.preset; omega)
              (within_addr8 (by unfold Fits at hfitState ⊢; have := validatorsCountOffset_le a.preset; omega) h1))
          · left; exact Or.inl (within_mono (Nat.le_add_right _ _)
              (by have := validatorsOffset_le a.preset; omega)
              (within_addr8 (by unfold Fits at hfitState ⊢; have := validatorsOffset_le a.preset; omega) h2))
          · left; exact Or.inr (Or.inr (Or.inr (within_addr8 (by unfold Fits at hfitOut ⊢; omega) h3)))
          · left; exact within_loopReads hent h4
        unchanged := fun q hnw _ hns => by
          dsimp only [project]
          rw [hf_mem]
          have hnw16 : ¬Within (a.out + 16) 8 q := fun hw =>
            hnw (by change Within a.out (listSize m a.out) q; unfold Within at hw ⊢; omega)
          rw [writeN_read_outside_within sEnd.mem (BitVec.ofNat 64 cursorEnd) 8 (a.out + 16) hfitOut16 q hnw16]
          exact hsE_out q hns (fun hw => hnw (writtenOutput_within (by omega) hw))
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          rw [hCalls] at hc
          dsimp only [expectedCalls] at hc
          simp only [hsmall, ↓reduceIte, List.mem_replicate] at hc
          rw [hc.2]
          simp [spec, GetActiveValidatorIndices.spec]
        stack := by dsimp only [project]; exact hStk
        steps := by dsimp only [project]; rw [hLen]; exact expectedSteps_le m a
        effects := rfl }
    exact ⟨f, tr, ⟨tr, hrunAll, hClosAll, rfl⟩, hGuar, hf_ret, hLen, hReads, hWrites, hCalls⟩

private theorem exec_unique {e : Env} {f1 f2 : Cpu} {r1 r2 : Lantern.Contract.Run}
    (h1 : Exec e f1 r1) (h2 : Exec e f2 r2) : f1 = f2 ∧ r1 = r2 := by
  rcases h1 with ⟨t1, hr1, hc1, rfl⟩
  rcases h2 with ⟨t2, hr2, hc2, rfl⟩
  obtain ⟨ht, hf⟩ := closes_unique hr1 hc1 hr2 hc2
  subst ht hf
  exact ⟨rfl, rfl⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a ⟨hent, _⟩ ⟨⟨_, hadm, hbound⟩, hCP, _⟩
  obtain ⟨f, tr, hExec, hGuar, hRet, _⟩ := eval_fn e m a hent hadm hbound hCP
  refine ⟨⟨f, project e f tr, hExec⟩, ?_⟩
  intro f' r' hExec'
  obtain ⟨hf_eq, hr_eq⟩ := exec_unique hExec' hExec
  rw [hf_eq, hr_eq]
  exact ⟨hGuar, hRet⟩

/-- Every borrowed state byte is preserved, including fields outside the execution footprint. -/
theorem statePreserved {e m a f run} (hEntry : spec.entry m a)
    (hAdm : machine.admissible e m a) (hRun : machine.exec e f run) :
    ∀ p, Within a.state (stateExtent m a) p → run.after p = m p := by
  intro p hp
  have hGuarantees := ((equal e m a hEntry hAdm).2 f run hRun).1
  exact hGuarantees.unchanged p (entry_out_apart_state hEntry hp) (fun h => h)
    (fun hStack => hAdm.2.2 p hStack hp)


private theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a :=
  readLE_congr 8 h

private theorem pubFilter_eq {e1 e2 : Env} (hpub : SamePublic e1 e2) :
    pubFilter e1 = pubFilter e2 := by
  funext q
  have h1 : stack e1 q ↔ stack e2 q := by
    simp only [stack, stackLow, hpub.2.2.2.1, hpub.2.2.2.2.2.1]
  have h2 : code e1 q ↔ code e2 q := by
    simp only [code, hpub.1, hpub.2.1]
  have hb1 : decide (stack e1 q) = decide (stack e2 q) := decide_eq_decide.mpr h1
  have hb2 : decide (code e1 q) = decide (code e2 q) := decide_eq_decide.mpr h2
  simp only [pubFilter, hb1, hb2]

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ⟨hent1, _⟩ ⟨hent2, _⟩ ⟨⟨_, hadm1, hb1⟩, hCP1, _⟩ ⟨⟨_, hadm2, hb2⟩, hCP2, _⟩
    hpub hagree hex1 hex2
  obtain ⟨f1', tr1', hEx1, _, _, hLen1, hRd1, hWr1, hCl1⟩ := eval_fn e1 m1 a hent1 hadm1 hb1 hCP1
  obtain ⟨f2', tr2', hEx2, _, _, hLen2, hRd2, hWr2, hCl2⟩ := eval_fn e2 m2 a hent2 hadm2 hb2 hCP2
  obtain ⟨hf1, hr1⟩ := exec_unique hex1 hEx1
  obtain ⟨hf2, hr2⟩ := exec_unique hex2 hEx2
  subst hf1 hf2
  rw [hr1, hr2]
  have hfitS1 := hent1.2.1
  have hfitE1 := hent1.2.2.2.2.2.2.1
  have hfitOut1 : Fits a.out (listSize m1 a.out) := hent1.2.2.2.2.2.2.2.2.2.1
  have hOutMin1 : 8 ≤ listSize m1 a.out := hent1.2.2.2.2.2.2.2.2.1
  have hAgreeAll : ∀ p, publicByte m1 a p → m1 p = m2 p :=
    fun p hp => hagree p (public_readable hp) (fun h => h hp)
  have hvc_eq : validatorsCount m1 a = validatorsCount m2 a := by
    apply u64At_eq_of_agree
    intro j hj
    have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by
      unfold Fits at hfitS1 ⊢; have := validatorsCountOffset_le a.preset; omega
    have hw := within_of_add hf hj
    rw [addr_add_nat_val] at hw
    have hoff : validatorsCountOffset a.preset = validatorsOffset a.preset + 8 := rfl
    exact hAgreeAll _ (Or.inl (by unfold Within at hw ⊢; omega))
  have hvo_eq : validatorsPartOffset m1 a = validatorsPartOffset m2 a := by
    apply u64At_eq_of_agree
    intro j hj
    have hf : Fits (a.state + validatorsOffset a.preset) 8 := by
      unfold Fits at hfitS1 ⊢; have := validatorsOffset_le a.preset; omega
    have hw := within_of_add hf hj
    rw [addr_add_nat_val] at hw
    exact hAgreeAll _ (Or.inl (by unfold Within at hw ⊢; omega))
  have hls_eq : listSize m1 a.out = listSize m2 a.out := by
    apply u64At_eq_of_agree
    intro j hj
    have hf : Fits a.out 8 := by unfold Fits at hfitOut1 ⊢; omega
    exact hAgreeAll _ (Or.inr (Or.inr (Or.inl (by
      simpa [addr_add_nat_val] using within_of_add hf hj))))
  have hact_eq : ∀ idx < validatorsCount m1 a,
      u64At m1 a.epoch = u64At m2 a.epoch ∧
      u64At m1 (validatorAddr m1 a idx + 104) = u64At m2 (validatorAddr m2 a idx + 104) ∧
      u64At m1 (validatorAddr m1 a idx + 112) = u64At m2 (validatorAddr m2 a idx + 112) ∧
      isValidatorActive a.preset m1 a.state a.epoch idx =
        isValidatorActive a.preset m2 a.state a.epoch idx := by
    intro idx hidx
    have hE : u64At m1 a.epoch = u64At m2 a.epoch := u64At_eq_of_agree (fun j hj =>
      hAgreeAll _ (Or.inr (Or.inl (by simpa [addr_add_nat_val] using within_of_add hfitE1 hj))))
    have hv_addr : validatorAddr m1 a idx = validatorAddr m2 a idx :=
      congrArg (fun x => a.state + x + validatorMemBytes * idx) hvo_eq
    have hfitV := validatorAddr_fits hent1 hidx
    have hA : u64At m1 (validatorAddr m1 a idx + 104) = u64At m2 (validatorAddr m2 a idx + 104) := by
      rw [← hv_addr]
      exact u64At_eq_of_agree (fun j hj => hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨idx, hidx, by
        have hw := within_of_add (by unfold Fits at hfitV ⊢; omega : Fits (validatorAddr m1 a idx + 104) 8) hj
        rw [addr_add_nat_val] at hw; unfold Within at hw ⊢; omega⟩))))
    have hX : u64At m1 (validatorAddr m1 a idx + 112) = u64At m2 (validatorAddr m2 a idx + 112) := by
      rw [← hv_addr]
      exact u64At_eq_of_agree (fun j hj => hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨idx, hidx, by
        have hw := within_of_add (by unfold Fits at hfitV ⊢; omega : Fits (validatorAddr m1 a idx + 112) 8) hj
        rw [addr_add_nat_val] at hw; unfold Within at hw ⊢; omega⟩))))
    have hAct : isValidatorActive a.preset m1 a.state a.epoch idx =
        isValidatorActive a.preset m2 a.state a.epoch idx := by
      unfold isValidatorActive
      rw [Lantern.Reference.IsActiveValidator.activeBool_eq,
        Lantern.Reference.IsActiveValidator.activeBool_eq]
      dsimp only [validatorAddr] at hA hX ⊢
      simp only [hE, hA, hX]
    exact ⟨hE, hA, hX, hAct⟩
  have hLR_eq : loopReads m1 a 0 (validatorsCount m1 a) = loopReads m2 a 0 (validatorsCount m2 a) := by
    rw [← hvc_eq]
    have hgen : ∀ idx rem, idx + rem ≤ validatorsCount m1 a →
        loopReads m1 a idx rem = loopReads m2 a idx rem := by
      intro idx rem; induction rem generalizing idx with
      | zero => intro _; rfl
      | succ rem ih =>
        intro hbd
        obtain ⟨hE, hA, _, _⟩ := hact_eq idx (by omega)
        have hv_addr : validatorAddr m1 a idx = validatorAddr m2 a idx :=
          congrArg (fun x => a.state + x + validatorMemBytes * idx) hvo_eq
        dsimp only [loopReads, iterReads]
        rw [hE, hA, hv_addr, ih (idx + 1) (by omega)]
    exact hgen 0 (validatorsCount m1 a) (by omega)
  have hLW_eq : loopWrites m1 a 0 (validatorsCount m1 a) 0 = loopWrites m2 a 0 (validatorsCount m2 a) 0 := by
    rw [← hvc_eq]
    have hgen : ∀ idx rem cursor, idx + rem ≤ validatorsCount m1 a →
        loopWrites m1 a idx rem cursor = loopWrites m2 a idx rem cursor := by
      intro idx rem; induction rem generalizing idx with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro cursor hbd
        obtain ⟨_, _, _, hAct⟩ := hact_eq idx (by omega)
        dsimp only [loopWrites]
        rw [hAct]
        by_cases ha2 : isValidatorActive a.preset m2 a.state a.epoch idx = true
        · simp only [ha2, ↓reduceIte]; rw [ih (idx + 1) (cursor + 1) (by omega)]
        · simp only [ha2, Bool.false_eq_true, ↓reduceIte]; rw [ih (idx + 1) cursor (by omega)]
    exact hgen 0 (validatorsCount m1 a) 0 (by omega)
  have hLS_eq : loopSteps m1 a 0 (validatorsCount m1 a) = loopSteps m2 a 0 (validatorsCount m2 a) := by
    rw [← hvc_eq]
    have hgen : ∀ idx rem, idx + rem ≤ validatorsCount m1 a →
        loopSteps m1 a idx rem = loopSteps m2 a idx rem := by
      intro idx rem; induction rem generalizing idx with
      | zero => intro _; rfl
      | succ rem ih =>
        intro hbd
        obtain ⟨hE, hA, _, hAct⟩ := hact_eq idx (by omega)
        have hv_addr : validatorAddr m1 a idx = validatorAddr m2 a idx :=
          congrArg (fun x => a.state + x + validatorMemBytes * idx) hvo_eq
        dsimp only [loopSteps]
        rw [hE, hA, hAct, ih (idx + 1) (by omega)]
    exact hgen 0 (validatorsCount m1 a) (by omega)
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hRd1, hRd2]
    dsimp only [expectedReads]
    rw [hLR_eq, ← hvc_eq, hls_eq, hpf]
  · rw [hWr1, hWr2]
    dsimp only [expectedWrites]
    rw [hLW_eq, ← hvc_eq, hls_eq, hpf]
  · rw [hCl1, hCl2]
    dsimp only [expectedCalls]
    rw [← hvc_eq, hls_eq]
  · change tr1'.length = tr2'.length
    rw [hLen1, hLen2]
    dsimp only [expectedSteps]
    rw [hLS_eq, ← hvc_eq, hls_eq]

/-! ## Non-vacuity witness -/

section Witness

private def nvBase : Val := 0x10000#64
private def nvCalleeBase : Val := 0x20000#64
private def nvDisp : Val := nvCalleeBase - (nvBase + 97#64)
private def nvRsp : Val := 0x40008#64
private def nvArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩

private def nvDataBytes : List (Val × BitVec 8) :=
  [(addr 0x100000, 0xe8#8), (addr 0x100001, 0x1b#8),
   (addr 0x100002, 0#8), (addr 0x100003, 0#8), (addr 0x100004, 0#8),
   (addr 0x100005, 0#8), (addr 0x100006, 0#8), (addr 0x100007, 0#8),
   (addr 0x101128, 0xe8#8), (addr 0x101129, 0x1b#8), (addr 0x10112a, 0#8), (addr 0x10112b, 0#8),
   (addr 0x10112c, 0#8), (addr 0x10112d, 0#8), (addr 0x10112e, 0#8), (addr 0x10112f, 0#8),
   (addr 0x101130, 0#8), (addr 0x101131, 0#8), (addr 0x101132, 0#8), (addr 0x101133, 0#8),
   (addr 0x101134, 0#8), (addr 0x101135, 0#8), (addr 0x101136, 0#8), (addr 0x101137, 0#8),
   (addr 0x300000, 24#8), (addr 0x300001, 0#8), (addr 0x300002, 0#8), (addr 0x300003, 0#8),
   (addr 0x300004, 0#8), (addr 0x300005, 0#8), (addr 0x300006, 0#8), (addr 0x300007, 0#8)]

private def nvMem0 : Mem :=
  { bytes := nvDataBytes ++
      (mkCodeMem nvBase (linkedBytes .minimal nvDisp)).bytes ++
      (mkCodeMem nvCalleeBase cBytes).bytes }

private def nvRegs0 : Regs :=
  { rsp := nvRsp, rdi := addr nvArgs.state, rsi := addr nvArgs.epoch, rdx := addr nvArgs.out }
private def nvCpu0 : Cpu := { regs := nvRegs0, rip := nvBase, mem := nvMem0 }

private def nvE : Env :=
  { base := nvBase
    textSize := 178
    fetch := combinedFetch .minimal nvDisp nvBase nvCalleeBase
    loaded := fun mem => bytesLoaded (linkedBytes .minimal nvDisp) nvBase mem ∧ cBytesLoaded nvCalleeBase mem
    valid := True
    calleeName := fun q => if q = nvCalleeBase then "lantern_is_active_validator" else ""
    cpu := nvCpu0
    authority :=
      { readable := fun _ => True
        executable := fun p => (p - nvBase).toNat < 178 ∨ (p - nvCalleeBase).toNat < 24
        writable := fun p =>
          Within nvArgs.out 24 p ∨ (p - (nvRsp + 8 - BitVec.ofNat 64 120)).toNat < 120 }
    bound := 120
    entryOffset := 0 }

private theorem nv_find?_mkCodeMem_some_aux {base : Val} {bs : ByteArray}
    (hfit : base.toNat + bs.size ≤ 2 ^ 64)
    (l : List (Fin bs.size)) (k : Fin bs.size) (hk : k ∈ l) :
    (l.map fun i => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bs[i.val].toNat)).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bs[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 a.val == base + BitVec.ofNat 64 k.val) = false := by
        apply beq_false_of_ne
        intro haddr
        apply heq
        apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] using ht
      rw [hne]
      exact ih (by
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact absurd rfl heq
        · exact hmem)

private theorem nv_find?_mkCodeMem_some {base : Val} {bs : ByteArray}
    (hfit : base.toNat + bs.size ≤ 2 ^ 64) (k : Fin bs.size) :
    (mkCodeMem base bs).bytes.find? (fun kv => kv.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bs[k.val].toNat) :=
  nv_find?_mkCodeMem_some_aux hfit (List.finRange bs.size) k (List.mem_finRange k)

private theorem find?_mkCodeMem_none {base : Val} {bs : ByteArray}
    (hfit : base.toNat + bs.size ≤ 2 ^ 64) {p : Val}
    (hdisj : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + bs.size)) :
    (mkCodeMem base bs).bytes.find? (fun kv => kv.1 == p) = none := by
  rw [List.find?_eq_none]
  intro ⟨a, b⟩ hab heq
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hab
  rcases hab with ⟨k, _, hk⟩
  have ha : a = base + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
  rw [ha, beq_iff_eq] at heq
  have h1 := congrArg BitVec.toNat heq
  have hk_lt : k.val < bs.size := k.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1
  exact hdisj ⟨by omega, by omega⟩

private theorem nvDataBytes_find?_none {p : Val}
    (h1 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x101138))
    (h2 : ¬(0x300000 ≤ p.toNat ∧ p.toNat < 0x300008)) :
    nvDataBytes.find? (fun kv => kv.1 == p) = none := by
  rw [List.find?_eq_none]
  intro ⟨a, b⟩ hab heq
  rw [beq_iff_eq] at heq
  subst heq
  simp only [nvDataBytes, List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h <;>
    (have ha := congrArg (BitVec.toNat ∘ Prod.fst) h; dsimp [addr] at ha; rw [ha] at h1 h2; omega)

private theorem nv_readN_eq_of_agree (m1 m2 : Mem) (a : Val) :
    ∀ (n off : Nat), (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) = m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n
  | 0, _, _ => rfl
  | n + 1, off, h => by
    have h0 : m1.read (a + BitVec.ofNat 64 off) = m2.read (a + BitVec.ofNat 64 off) := by
      simpa using h 0 (by omega)
    have ih := nv_readN_eq_of_agree m1 m2 a n (off + 1) (fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show off + (j + 1) = off + 1 + j by omega] at h1)
    have ha : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    unfold Mem.readN
    rw [h0, ha, ih]

private theorem range_nat_bounds {base : Val} {n : Nat} (hb : base.toNat + n ≤ 2 ^ 64) {q : Val}
    (hq : (q - base).toNat < n) : base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + n := by
  have hP : q = base + (q - base) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hP, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nv_hload : bytesLoaded (linkedBytes .minimal nvDisp) nvBase nvMem0 := by
  have hlen : (linkedBytes .minimal nvDisp).size = 178 := linkedBytes_size .minimal nvDisp
  have hfit : nvBase.toNat + (linkedBytes .minimal nvDisp).size ≤ 2 ^ 64 := by
    rw [hlen]; decide
  have hcanon : nvBase.toNat + (linkedBytes .minimal nvDisp).size ≤ 2 ^ 47 := by
    rw [hlen]; decide
  have hmk := mkCodeMem_bytesLoaded nvBase (linkedBytes .minimal nvDisp) hfit hcanon
  refine ⟨hmk.1, fun k => ⟨(hmk.2 k).1, ?_⟩⟩
  have hk_lt : k.val < 178 := by rw [← hlen]; exact k.isLt
  have hk_range : 0x10000 ≤ (nvBase + BitVec.ofNat 64 k.val).toNat ∧
      (nvBase + BitVec.ofNat 64 k.val).toNat < 0x100b2 := by
    rw [BitVec.toNat_add, show nvBase.toNat = 0x10000 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hd_none : nvDataBytes.find? (fun kv => kv.1 == nvBase + BitVec.ofNat 64 k.val) = none :=
    nvDataBytes_find?_none (by omega) (by omega)
  have hm_some := nv_find?_mkCodeMem_some hfit k
  simp only [Mem.read, nvMem0, List.append_assoc, List.find?_append, hd_none, Option.none_or]
  rw [hm_some]
  rfl

private theorem nv_hcload : cBytesLoaded nvCalleeBase nvMem0 := by
  intro i hi
  have hi24 : i < 24 := by rw [cBytes_size] at hi; exact hi
  have hfitB : nvBase.toNat + (linkedBytes .minimal nvDisp).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfitC : nvCalleeBase.toNat + cBytes.size ≤ 2 ^ 64 := by
    rw [cBytes_size]; decide
  have hi_range : 0x20000 ≤ (nvCalleeBase + BitVec.ofNat 64 i).toNat ∧
      (nvCalleeBase + BitVec.ofNat 64 i).toNat < 0x20018 := by
    rw [BitVec.toNat_add, show nvCalleeBase.toNat = 0x20000 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hd_none : nvDataBytes.find? (fun kv => kv.1 == nvCalleeBase + BitVec.ofNat 64 i) = none :=
    nvDataBytes_find?_none (by omega) (by omega)
  have hb_none : (mkCodeMem nvBase (linkedBytes .minimal nvDisp)).bytes.find?
      (fun kv => kv.1 == nvCalleeBase + BitVec.ofNat 64 i) = none := by
    apply find?_mkCodeMem_none hfitB
    rw [show nvBase.toNat = 0x10000 by decide, linkedBytes_size]; omega
  let k : Fin cBytes.size := ⟨i, by rw [cBytes_size]; exact hi24⟩
  have hc_some := nv_find?_mkCodeMem_some hfitC k
  simp only [Mem.read, nvMem0, List.append_assoc, List.find?_append, hd_none, hb_none, Option.none_or]
  rw [hc_some]
  simp only [getElem!_pos, hi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hExtent : stateExtent (fun p => nvMem0.read p) nvArgs = 0x1be8 := by
    simp only [stateExtent, u64At, readLE, byteAt, nvArgs]
    decide
  refine ⟨nvE, fun p => nvMem0.read p, nvArgs, ?_, ?_⟩
  · have hvo : validatorsPartOffset (fun p => nvMem0.read p) nvArgs = 0x1be8 := by decide
    have hvc : validatorsCount (fun p => nvMem0.read p) nvArgs = 0 := by decide
    have hls : listSize (fun p => nvMem0.read p) nvArgs.out = 24 := by decide
    refine ⟨?_, by rw [hExtent]; unfold Fits nvArgs; decide,
      by rw [hExtent, hvo, hvc]; decide,
      by rw [hExtent, hls]; exact Or.inr (by decide)⟩
    refine ⟨by decide, by unfold Fits nvArgs beaconStateMinBytes; decide,
      by rw [hvo], by rw [hvo]; unfold beaconStateMinBytes; decide,
      by rw [hvo, hvc]; unfold Fits nvArgs; decide,
      by decide, by unfold Fits nvArgs; decide,
      by decide, by rw [hls]; decide, by rw [hls]; unfold Fits nvArgs; decide,
      Or.inr (by unfold nvArgs beaconStateMinBytes; decide),
      Or.inr (by rw [hvo, hvc]; unfold nvArgs; decide),
      Or.inr (by unfold nvArgs; decide)⟩
  · have hls : listSize (fun p => nvMem0.read p) nvArgs.out = 24 := by decide
    have hvo : validatorsPartOffset (fun p => nvMem0.read p) nvArgs = 0x1be8 := by decide
    have hvc : validatorsCount (fun p => nvMem0.read p) nvArgs = 0 := by decide
    have hc : HasCalleePreset nvE nvArgs.preset := by
      refine ⟨rfl, rfl, rfl, nvCalleeBase, by decide, by decide, ?_, by decide, ?_, ?_, rfl, rfl⟩
      · intro i hi
        have hlt47 : (nvCalleeBase + BitVec.ofNat 64 i).toNat < 2 ^ 47 := by
          rw [BitVec.toNat_add, show nvCalleeBase.toNat = 0x20000 by decide,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hsh : (nvCalleeBase + BitVec.ofNat 64 i) >>> 47 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt47]
          rfl
        simp [canonical, hsh]
      · intro q hq
        have hq' := range_nat_bounds (by rw [show nvCalleeBase.toNat = 0x20000 by decide]; omega) hq
        refine ⟨trivial, Or.inr hq, ?_⟩
        intro hw
        rcases hw with hw | hw
        · change 0x300000 ≤ q.toNat ∧ q.toNat < 0x300000 + 24 at hw
          rw [show nvCalleeBase.toNat = 0x20000 by decide] at hq'; omega
        · have hlow_nat : (nvRsp + 8 - BitVec.ofNat 64 120).toNat = 0x3ff98 := by decide
          have hs' := range_nat_bounds (by rw [hlow_nat]; omega) hw
          rw [hlow_nat] at hs'; rw [show nvCalleeBase.toNat = 0x20000 by decide] at hq'; omega
      · intro q hcode
        change (q - nvBase).toNat < 178 at hcode
        have hq' := range_nat_bounds (by rw [show nvBase.toNat = 0x10000 by decide]; omega) hcode
        intro hc2
        have hq2 := range_nat_bounds (by rw [show nvCalleeBase.toNat = 0x20000 by decide]; omega) hc2
        rw [show nvBase.toNat = 0x10000 by decide] at hq'
        rw [show nvCalleeBase.toNat = 0x20000 by decide] at hq2
        omega
    have hlow : stackLow nvE = 0x3ff98#64 := by decide
    refine ⟨⟨⟨.minimal, hc⟩, ?_, rfl⟩, hc, ?_⟩
    · have hlow_auth : nvRsp + 8 - BitVec.ofNat 64 120 = 0x3ff98#64 := by decide
      refine
        { valid := trivial
          loaded := ⟨nv_hload, nv_hcload⟩
          live := rfl
          pc := rfl
          memory := fun _ => rfl
          argCount := by decide
          argFit := by simp [argsList, GetActiveValidatorIndices.argsList, nvArgs]
          argValues := fun i hi => by
            simp only [argsList, GetActiveValidatorIndices.argsList, List.length_cons, List.length_nil] at hi
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
          direction := rfl
          aligned := by decide
          stackFits := by decide
          returnCanonical := by
            change canonical (nvMem0.readSize .q nvRsp) = true
            have hz : ({} : Mem).readSize .q nvRsp = 0#64 := rfl
            have hzero : ∀ j < 8, nvMem0.read (nvRsp + BitVec.ofNat 64 j) = ({} : Mem).read (nvRsp + BitVec.ofNat 64 j) := by
              intro j hj
              have hj_range : 0x40008 ≤ (nvRsp + BitVec.ofNat 64 j).toNat ∧
                  (nvRsp + BitVec.ofNat 64 j).toNat < 0x40010 := by
                rw [BitVec.toNat_add, show nvRsp.toNat = 0x40008 by decide,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              have hfitB : nvBase.toNat + (linkedBytes .minimal nvDisp).size ≤ 2 ^ 64 := by
                rw [linkedBytes_size]; decide
              have hfitC : nvCalleeBase.toNat + cBytes.size ≤ 2 ^ 64 := by
                rw [cBytes_size]; decide
              have hd_none : nvDataBytes.find? (fun kv => kv.1 == nvRsp + BitVec.ofNat 64 j) = none :=
                nvDataBytes_find?_none (by omega) (by omega)
              have hb_none : (mkCodeMem nvBase (linkedBytes .minimal nvDisp)).bytes.find?
                  (fun kv => kv.1 == nvRsp + BitVec.ofNat 64 j) = none := by
                apply find?_mkCodeMem_none hfitB
                rw [show nvBase.toNat = 0x10000 by decide, linkedBytes_size]; omega
              have hc_none : (mkCodeMem nvCalleeBase cBytes).bytes.find?
                  (fun kv => kv.1 == nvRsp + BitVec.ofNat 64 j) = none := by
                apply find?_mkCodeMem_none hfitC
                rw [show nvCalleeBase.toNat = 0x20000 by decide, cBytes_size]; omega
              simp only [Mem.read, nvMem0, List.append_assoc, List.find?_append, hd_none, hb_none, hc_none,
                Option.none_or, List.find?_nil]
            have hread0 : nvMem0.readSize .q nvRsp = ({} : Mem).readSize .q nvRsp := by
              have h8 := nv_readN_eq_of_agree nvMem0 {} nvRsp 8 0 (fun j hj => by simpa using hzero j hj)
              simpa [Mem.readSize, Size.bytes] using h8
            rw [hread0, hz]; decide
          stackApart := fun q hq => by
            have hq1 : (q - 0x3ff98#64).toNat < 120 := by
              change (q - stackLow nvE).toNat < nvE.bound at hq
              rw [hlow] at hq; exact hq
            have hq' := range_nat_bounds (by rw [show (0x3ff98#64 : Val).toNat = 0x3ff98 by decide]; omega) hq1
            rw [show (0x3ff98#64 : Val).toNat = 0x3ff98 by decide] at hq'
            refine ⟨?_, ?_, ?_⟩
            · intro hc1
              change (q - nvBase).toNat < 178 at hc1
              have hc' := range_nat_bounds (by rw [show nvBase.toNat = 0x10000 by decide]; omega) hc1
              rw [show nvBase.toNat = 0x10000 by decide] at hc'; omega
            · rintro (hr1 | hr2 | hr3 | hr4)
              · change 0x100000 ≤ q.toNat ∧ q.toNat < 0x100000 + beaconStateMinBytes .minimal at hr1
                omega
              · change Within (0x100000 + validatorsPartOffset (fun p => nvMem0.read p) nvArgs)
                  (128 * validatorsCount (fun p => nvMem0.read p) nvArgs) q at hr2
                unfold Within at hr2
                rw [hvc] at hr2
                omega
              · change 0x200000 ≤ q.toNat ∧ q.toNat < 0x200000 + 8 at hr3; omega
              · change 0x300000 ≤ q.toNat ∧ q.toNat < 0x300000 + 8 at hr4; omega
            · intro hw
              change Within 0x300000 (listSize (fun p => nvMem0.read p) nvArgs.out) q at hw
              rw [hls] at hw
              unfold Within at hw
              omega
          dataApart := fun q hw hc1 => by
            change Within 0x300000 (listSize (fun p => nvMem0.read p) nvArgs.out) q at hw
            rw [hls] at hw
            unfold Within at hw
            change (q - nvBase).toNat < 178 at hc1
            have hc' := range_nat_bounds (by rw [show nvBase.toNat = 0x10000 by decide]; omega) hc1
            rw [show nvBase.toNat = 0x10000 by decide] at hc'; omega
          codePerm := fun q hc1 => ⟨trivial, Or.inl hc1⟩
          stackPerm := fun q hq => by
            refine ⟨trivial, Or.inr ?_⟩
            have hq1 : (q - 0x3ff98#64).toNat < 120 := by
              change (q - stackLow nvE).toNat < nvE.bound at hq
              rw [hlow] at hq; exact hq
            change (q - (nvRsp + 8 - BitVec.ofNat 64 120)).toNat < 120
            rw [hlow_auth]
            exact hq1
          readPerm := fun _ _ => trivial
          writePerm := fun q hw => by
            change Within nvArgs.out (listSize (fun p => nvMem0.read p) nvArgs.out) q at hw
            rw [hls] at hw
            exact ⟨trivial, Or.inl hw⟩ }
    · intro p hp hs
      have hp' := range_nat_bounds (base := 0x3ff98#64) (n := 120) (by decide) (by
        change (p - stackLow nvE).toNat < 120 at hp
        rwa [hlow] at hp)
      rw [show (0x3ff98#64).toNat = 0x3ff98 by decide] at hp'
      unfold Within at hs
      rw [hExtent] at hs
      dsimp only [nvArgs] at hs
      omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_active_validator_indices

namespace Lantern.X86_64.lantern_get_active_validator_indices

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetActiveValidatorIndices.Args :=
  Lantern.Proofs.X86_64.lantern_get_active_validator_indices.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetActiveValidatorIndices.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_active_validator_indices.stepBound

theorem equal : Lantern.Reference.GetActiveValidatorIndices.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_active_validator_indices.equal

theorem publicTrace : Lantern.Reference.GetActiveValidatorIndices.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_active_validator_indices.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetActiveValidatorIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_active_validator_indices.nonVacuity

end Lantern.X86_64.lantern_get_active_validator_indices
